"""QBP#836: every build-time `#eval` removed from a default-target module is accounted for.

Checks, against the committed manifest `eval-removal-manifest.json` and the pinned base commit:
  1. the manifest lists every `#eval` command of the base (78) and its counts add up;
  2. each default-target file equals its base with ONLY the manifest lines replaced by a `--`
     comment (no theorem, def or statement byte moved), and each base line equals the manifest text;
  3. a redundant site names a theorem that still exists in the same file;
  4. no `#eval` / `run_cmd` / `initialize` ... command is left in a default-target module (a cheap
     textual second layer; the real gate is the Lean-parser one in check_build_exec.py);
  5. the demo library is declared WITHOUT @[default_target] and no default-target module imports it.
FAILS (never skips) if the base commit is not in this checkout (needs full history).
"""

import json
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
M = json.loads((Path(__file__).parent / "eval-removal-manifest.json").read_text())
BASE = M["base_sha"]
DEFAULT_DIRS = ["proofs/QBP", "proofs/Sprint12-Inherited"]
BANNED = re.compile(
    r"^\s*(#eval!?|run_cmd|run_elab|run_meta|initialize|builtin_initialize|elab|elab_rules|"
    r"simproc|builtin_simproc|simproc_decl|dsimproc)\b"
)


def base_text(path: str) -> str:
    r = subprocess.run(
        ["git", "-C", str(ROOT), "show", f"{BASE}:{path}"],
        capture_output=True,
        text=True,
    )
    assert r.returncode == 0, (
        f"base commit {BASE} not available in this checkout ({r.stderr.strip()}); "
        "this test needs full history (fetch-depth: 0)"
    )
    return r.stdout


def test_manifest_counts_add_up():
    sites = M["sites"]
    assert len(sites) == 78 == M["counts"]["commands (^\\s*#eval)"]
    assert sum(1 for s in sites if "FanoSnapshotGen" not in s["file"]) == 75
    o = M["outcomes"]
    assert (
        o["removed (redundant)"] + o["moved to QBPDemos"] + o["unchanged (non-default)"]
        == 78
    )
    assert (
        o["removed (redundant)"],
        o["moved to QBPDemos"],
        o["unchanged (non-default)"],
    ) == (69, 6, 3)


def test_manifest_lists_every_eval_command_of_the_base():
    seen = {}
    for f in sorted({s["file"] for s in M["sites"]}):
        seen[f] = [
            i
            for i, l in enumerate(base_text(f).split("\n"), 1)
            if re.match(r"^\s*#eval\b", l)
        ]
    for f, lines in seen.items():
        mine = sorted(s["base_line"] for s in M["sites"] if s["file"] == f)
        assert mine == lines, f
    # and no OTHER file of the base has an #eval command (the whole proofs/ tree)
    out = subprocess.run(
        ["git", "-C", str(ROOT), "grep", "-lE", r"^\s*#eval\b", BASE, "--", "proofs"],
        capture_output=True,
        text=True,
    ).stdout.split()
    assert sorted(p.split(":", 1)[1] for p in out) == sorted(seen), out


def test_each_file_differs_from_base_only_at_the_manifest_lines():
    files = sorted(
        {s["file"] for s in M["sites"] if "FanoSnapshotGen" not in s["file"]}
    )
    assert len(files) == 8
    for f in files:
        base = base_text(f).split("\n")
        cur = (ROOT / f).read_text(encoding="utf-8").split("\n")
        mine = {s["base_line"]: s for s in M["sites"] if s["file"] == f}
        if f.endswith("LeftMulDet.lean"):
            a = next(i for i, l in enumerate(base) if l.startswith("#eval demoRows"))
            b = next(
                i
                for i, l in enumerate(base)
                if l.startswith("/-! ## Completeness audit")
            )
            assert sorted(mine) == [
                i + 1 for i, l in enumerate(base[a:b], a) if re.match(r"^\s*#eval\b", l)
            ]
            ca = next(
                i for i, l in enumerate(cur) if l.startswith("-- (#836) The five")
            )
            cb = next(
                i
                for i, l in enumerate(cur)
                if l.startswith("/-! ## Completeness audit")
            )
            assert (
                base[:a] == cur[:ca] and base[b:] == cur[cb:]
            ), f"{f}: bytes outside the demo block changed"
            continue
        assert len(base) == len(cur), f"{f}: line count changed"
        for i, (bl, cl) in enumerate(zip(base, cur), 1):
            if i in mine:
                assert bl.strip() == mine[i]["text"], (f, i)
                assert cl.startswith("-- (#836:") and "`#eval" in cl, (f, i, cl)
            else:
                assert (
                    bl == cl
                ), f"{f}:{i} changed outside the manifest: {bl!r} -> {cl!r}"


def test_a_removed_site_names_a_theorem_that_still_exists():
    for s in M["sites"]:
        if not s["outcome"].startswith("removed"):
            continue
        text = (ROOT / s["file"]).read_text(encoding="utf-8")
        assert re.search(
            r"^theorem\s+" + re.escape(s["covered_by"]) + r"\b", text, re.M
        ), s


def test_no_build_time_execution_command_is_left_in_a_default_target_module():
    for d in DEFAULT_DIRS:
        for p in sorted((ROOT / d).rglob("*.lean")):
            for i, l in enumerate(p.read_text(encoding="utf-8").split("\n"), 1):
                assert not BANNED.match(l), f"{p.relative_to(ROOT)}:{i}: {l.strip()}"


def test_the_demo_library_is_non_default_and_not_imported_by_default_targets():
    lake = (ROOT / "proofs/lakefile.lean").read_text(encoding="utf-8")
    m = re.search(r"((?:@\[[^\]]*\]\s*)?)lean_lib\s+«QBPDemos»", lake)
    assert m and "default_target" not in m.group(1)
    for d in DEFAULT_DIRS + ["proofs"]:
        for p in sorted((ROOT / d).rglob("*.lean")):
            if "QBPDemos" in p.parts or ".lake" in p.parts:
                continue
            for l in p.read_text(encoding="utf-8").split("\n"):
                assert not re.match(
                    r"^\s*import\s+(QBPDemos|Sprint12Demos|LeftMulDetDemo)\b", l
                ), p
    for demo in ("Sprint12Demos", "LeftMulDetDemo"):
        assert (ROOT / "proofs/QBPDemos" / f"{demo}.lean").is_file()


def test_the_pinned_checker_changed_in_its_docstring_only_and_the_pin_follows():
    """AC4 rewrites the S1 limit in `check_lean_axiom_audit.py`'s docstring; that file is pinned by
    sha256 (tools/lean-toolcheck/auditor_pin.json), so the change must be docstring-only and the pin
    must equal the new bytes."""
    import ast
    import hashlib

    def body_dump(src: str) -> str:
        t = ast.parse(src)
        if (
            t.body
            and isinstance(t.body[0], ast.Expr)
            and isinstance(getattr(t.body[0], "value", None), ast.Constant)
        ):
            t.body = t.body[1:]
        return ast.dump(t)

    rel = "scripts/check_lean_axiom_audit.py"
    cur = (ROOT / rel).read_bytes()
    assert body_dump(base_text(rel)) == body_dump(
        cur.decode("utf-8")
    ), "code changed, not only the docstring"
    pin = json.loads((ROOT / "tools/lean-toolcheck/auditor_pin.json").read_text())
    assert pin["check_lean_axiom_audit.py"] == hashlib.sha256(cur).hexdigest()
    assert "closed by the build-execution gate" in cur.decode("utf-8").lower()
