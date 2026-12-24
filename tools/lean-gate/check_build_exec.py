#!/usr/bin/env python3
"""check_build_exec.py: the grader of the QBP#836 build-time-execution gate.

Reads the JSON lines that `BuildExecParse.lean` printed and REFUSES (exit 1, one line per
offence, `file:line: reason`) any file that contains build-time execution, plus every way the
driver's output could be incomplete or forged:

  * a command whose syntax-node kinds (the command itself, every nested node, and every node
    inside a syntax quotation, so a macro's right-hand side is covered) meet `deny_kinds`;
  * an attribute in `deny_attrs` (`@[init]`, `@[implemented_by]`, `@[extern]`, elaborator and
    parser attributes, ...), in `@[...]` or `attribute [...]` form;
  * a `macro` / `macro_rules` right-hand side that is not a single syntax quotation with
    plain-identifier antiquotations (AC1b: pure syntax macros pass, anything computed fails);
  * fail closed: a `gate-refusal` line, a parse error, a scope/syntax elaboration error, a
    line with the wrong NONCE, a line that is not JSON, a requested FILE without exactly one
    `file-done`, a line for a file that was not requested, a missing `run-done`, and a file
    the driver marked clean (so later files could import it) that this grader refuses.

The driver decides which project modules may be imported; this grader is the verdict of record.

usage: check_build_exec.py --nonce NONCE [--config deny_kinds.json] [--verdicts] \
           [--input driver.jsonl] FILE...
Exit 0 = every FILE clean; 1 = at least one offence; 2 = usage error.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
DEFAULT_CONFIG = HERE / "deny_kinds.json"


def load_config(path: Path = DEFAULT_CONFIG) -> dict:
    """deny_kinds.json: every deny entry maps a name to how it was found."""
    cfg = json.loads(path.read_text(encoding="utf-8"))
    return {
        "deny_kinds": frozenset(cfg["deny_kinds"]),
        "deny_attrs": frozenset(cfg["deny_attrs"]),
        "trusted_import_roots": frozenset(cfg["trusted_import_roots"]),
    }


# ---- the individual checks (separate functions so the mutation tests can break each one) ----


def nonce_ok(rec: dict, nonce: str) -> bool:
    return rec.get("nonce") == nonce


def denied_in_command(rec: dict, cfg: dict) -> list[str]:
    """Denied kinds anywhere in the command, then denied attributes."""
    out = [
        f"denied syntax kind {k}"
        for k in rec.get("kinds", [])
        if k in cfg["deny_kinds"]
    ]
    out += [
        f"denied syntax kind {k} (nested command)"
        for k in rec.get("nested", [])
        if k in cfg["deny_kinds"] and k not in rec.get("kinds", [])
    ]
    out += [
        f"denied attribute {a}" for a in rec.get("attrs", []) if a in cfg["deny_attrs"]
    ]
    return out


def impure_macro(rec: dict) -> list[str]:
    return [
        f"macro right-hand side is not a pure syntax quotation (RHS kind {r.get('kind')})"
        for r in rec.get("macro_rhs", [])
        if r.get("pure") is not True
    ]


def command_errors(rec: dict) -> list[str]:
    out = []
    if rec.get("parse_error") is not False:
        out.append("parse error (fail closed)")
    if rec.get("scope_error") is not False:
        out.append(
            f"scope/syntax elaboration error (fail closed): {rec.get('scope_error_msg', '')}"
        )
    return out


def file_done_complete(
    done_counts: dict[str, int], files: list[str]
) -> list[tuple[str, str]]:
    out = []
    for f in files:
        n = done_counts.get(f, 0)
        if n != 1:
            out.append(
                (f, f"expected exactly one file-done line, got {n} (fail closed)")
            )
    return out


# ---- grading ----


def grade(
    lines: list[str], nonce: str, files: list[str], cfg: dict
) -> tuple[list[str], dict]:
    """Return (offences, per-file verdict). Each offence is `file:line: reason`."""
    offences: list[str] = []
    per_file: dict[str, list[str]] = {f: [] for f in files}
    done_counts: dict[str, int] = {}
    driver_clean: dict[str, bool] = {}
    run_done = False
    requested = set(files)

    def add(file: str, line: int, reason: str) -> None:
        offences.append(f"{file}:{line}: {reason}")
        per_file.setdefault(file, []).append(reason)

    for raw_no, raw in enumerate(lines, 1):
        raw = raw.strip()
        if not raw:
            continue
        try:
            rec = json.loads(raw)
        except json.JSONDecodeError:
            add("<driver-output>", raw_no, "line is not JSON (fail closed)")
            continue
        if not isinstance(rec, dict):
            add("<driver-output>", raw_no, "line is not a JSON object (fail closed)")
            continue
        if not nonce_ok(rec, nonce):
            add(
                rec.get("file", "<driver-output>"),
                raw_no,
                "wrong or missing NONCE (fail closed)",
            )
            continue
        kind = rec.get("kind")
        if kind == "run-done":
            run_done = True
            continue
        file = rec.get("file")
        if file not in requested:
            add(
                str(file),
                raw_no,
                "line for a file that was not requested (fail closed)",
            )
            continue
        line = rec.get("line", 1)
        if kind == "header":
            if rec.get("parse_error") is not False:
                add(file, 1, "header parse error (fail closed)")
        elif kind == "gate-refusal":
            add(file, 1, f"gate refusal: {rec.get('reason', '?')}")
        elif kind == "file-done":
            done_counts[file] = done_counts.get(file, 0) + 1
            driver_clean[file] = rec.get("clean") is True
        else:
            for r in (
                command_errors(rec) + denied_in_command(rec, cfg) + impure_macro(rec)
            ):
                add(file, line, f"{kind}: {r}")

    for f, why in file_done_complete(done_counts, files):
        add(f, 1, why)
    if not run_done:
        add(
            "<driver-output>",
            0,
            "no run-done line: driver output truncated (fail closed)",
        )
    for f in files:
        if driver_clean.get(f) and per_file.get(f):
            add(
                f,
                1,
                "driver marked this file clean (importable) but the grader refuses it",
            )
    verdict = {f: ("CLEAN" if not per_file.get(f) else "REFUSED") for f in files}
    return offences, verdict


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--nonce", required=True)
    ap.add_argument("--config", type=Path, default=DEFAULT_CONFIG)
    ap.add_argument("--input", type=Path, help="driver output (default: stdin)")
    ap.add_argument(
        "--verdicts", action="store_true", help="also print per-file verdicts"
    )
    ap.add_argument("files", nargs="+")
    a = ap.parse_args(argv)
    if not a.nonce:
        print("empty NONCE", file=sys.stderr)
        return 2
    text = a.input.read_text(encoding="utf-8") if a.input else sys.stdin.read()
    offences, verdict = grade(
        text.splitlines(), a.nonce, a.files, load_config(a.config)
    )
    for o in offences:
        print(o)
    if a.verdicts:
        for f, v in verdict.items():
            print(f"VERDICT {v} {f}")
    if offences:
        print(f"REFUSED: {len(offences)} offence(s) in {len(a.files)} file(s)")
        return 1
    print(f"OK: {len(a.files)} file(s), no build-time execution")
    return 0


if __name__ == "__main__":
    sys.exit(main())
