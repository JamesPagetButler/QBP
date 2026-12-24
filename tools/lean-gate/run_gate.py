#!/usr/bin/env python3
"""run_gate.py: the orchestrator of the QBP#836 build-time-execution gate.

Runs the gate over every default-target file of `proofs/` BEFORE anything is built, and builds
each project module only after the grader has cleared it:

  1. The default-target file set and the import graph come from scripts/check_layer_imports.py
     (`lakefile_targets`, `build_visible_files`, `imports_of`).
  2. Files are grouped by their exact ordered import list. ONE driver process per group
     (`BuildExecParse.lean`, so a process never caches more than one environment), groups in
     dependency order: a group runs only when every project module it imports has a CLEAN verdict
     AND has been built to an `.olean` by this run.
  3. After a group's grader verdict, each CLEAN module is built with `lean -o` into this run's
     project-olean dir (QBP_GATE_PROJECT_PATH of the later groups), from a snapshot of the
     source bytes whose sha256 must equal the sha256 taken when the file was graded (a source
     changed between grading and building is refused, never built). `lake build` is never run.
  4. The approved set passed to the next driver process (QBP_GATE_APPROVED) is exactly the
     modules graded CLEAN and built from the graded bytes.

Fail closed:
  * A file whose project import has no CLEAN-and-built verdict is refused and never run or built.
  * A file whose driver header imports differ from the import list used to order it, and any
    pre-flight refusal (`.olean` with `[init]` entries, an olean outside the project dir, an
    unapproved module in the closure) of a file whose imports this run had all approved, is a
    DISAGREEMENT between the orchestrator and the driver: the run fails with exit 3.
  * Exit 0 only if every default-target file is CLEAN and built.

Every Lean process runs under the runner command: by default
`boxrun --wait --gpu --mem-mb 10000 --timeout <s> --label <l> --`. QBP_GATE_RUNNER=none runs
Lean directly, and is refused unless CI or QBP_GATE_ALLOW_BARE=1 is set (the caller is then
responsible for the memory bound; the tests use it from inside their own boxrun).

usage: run_gate.py [--proofs DIR] [--out DIR] [--packages DIR] [--keep-going-timeout S]
Exit: 0 all CLEAN; 1 a refusal; 3 a disagreement (refusals may also be present); 2 usage error.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import secrets
import shlex
import shutil
import subprocess
import sys
import tempfile
import time
from dataclasses import dataclass, field
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(REPO / "scripts"))

import check_build_exec as grader  # noqa: E402
import check_layer_imports as layers  # noqa: E402

DRIVER = HERE / "BuildExecParse.lean"
CONFIG = HERE / "deny_kinds.json"
DEFAULT_LEAN = Path.home() / ".elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"

# Pre-flight refusals: if one of these hits a file whose imports this run had approved, the
# driver and the orchestrator disagree about what is safe to import.
PREFLIGHT_MARKERS = (
    "[init] entries",
    "resolves outside",
    "import closure contains unapproved",
    "uses the module system",
    "imports unapproved project module",
)

# Test hooks (None in production): called after a group is graded, before any building.
HOOK_AFTER_GRADE = None


@dataclass
class SrcFile:
    path: Path  # real path of the source in proofs/
    rel: str  # path relative to proofs/
    module: str  # Lean module name
    root: Path  # source root (srcDir) the module name is relative to
    imports: list[str]
    project_imports: list[str] = field(default_factory=list)


@dataclass
class Result:
    verdict: str = "PENDING"  # CLEAN (graded and built) | REFUSED | DISAGREEMENT
    reasons: list[str] = field(default_factory=list)


def sha256(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def runner_prefix(label: str, timeout_s: int) -> list[str]:
    r = os.environ.get("QBP_GATE_RUNNER")
    if r == "none":
        if not (os.environ.get("CI") or os.environ.get("QBP_GATE_ALLOW_BARE") == "1"):
            raise SystemExit(
                "QBP_GATE_RUNNER=none is refused outside CI "
                "(set QBP_GATE_ALLOW_BARE=1 only inside an outer boxrun)"
            )
        return []
    if r:
        return shlex.split(r)
    return [
        "boxrun",
        "--wait",
        "--gpu",
        "--mem-mb",
        "10000",
        "--timeout",
        str(timeout_s),
        "--label",
        label,
        "--",
    ]


def collect(proofs: Path) -> list[SrcFile]:
    """Default-target files with module names and imports (check_layer_imports' graph)."""
    errors: list[str] = []
    targets = layers.lakefile_targets(proofs, errors)
    if errors:
        raise SystemExit("\n".join(errors))
    srcdirs = ["."] + [sd for sd, _, _ in targets if sd != "."]
    files = sorted(layers.build_visible_files(proofs, targets, srcdirs))
    roots = sorted(
        {(proofs / sd).resolve() for sd in srcdirs}, key=lambda p: -len(str(p))
    )
    out: list[SrcFile] = []
    for f in files:
        root = next(r for r in roots if str(f).startswith(str(r) + os.sep))
        module = ".".join(f.relative_to(root).with_suffix("").parts)
        imps = layers.imports_of(f)
        sf = SrcFile(f, str(f.relative_to(proofs.resolve())), module, root, imps)
        sf.project_imports = [
            m for m in imps if layers.resolve_module(m, proofs, srcdirs)
        ]
        out.append(sf)
    return out


def group_by_imports(files: list[SrcFile]) -> dict[tuple[str, ...], list[SrcFile]]:
    groups: dict[tuple[str, ...], list[SrcFile]] = {}
    for f in files:
        groups.setdefault(tuple(f.imports), []).append(f)
    return groups


def compile_module(
    lean: Path,
    f: SrcFile,
    snap: Path,
    snaproot: Path,
    oleans: Path,
    pinned: list[str],
    log: Path,
) -> tuple[bool, str]:
    """Build one cleared module from its snapshot. Separate function so tests can replace it."""
    target = oleans / Path(*f.module.split(".")).with_suffix(".olean")
    target.parent.mkdir(parents=True, exist_ok=True)
    env = {
        k: v for k, v in os.environ.items() if not k.startswith(("LEAN", "QBP_GATE"))
    }
    env["LEAN_PATH"] = ":".join(pinned + [str(oleans)])
    cmd = runner_prefix(f"lean-gate-build-{f.module}", 3600) + [
        str(lean),
        "-R",
        str(snaproot),
        "-o",
        str(target),
        str(snap),
    ]
    p = subprocess.run(cmd, capture_output=True, text=True, env=env)
    log.write_text(p.stdout + p.stderr, encoding="utf-8")
    if p.returncode != 0:
        tail = " | ".join((p.stdout + p.stderr).strip().splitlines()[-3:])
        return False, f"build failed (rc {p.returncode}): {tail}"
    return True, ""


def run_driver(
    lean: Path,
    files: list[SrcFile],
    proofs: Path,
    srcroots: list[Path],
    oleans: Path,
    approved_file: Path,
    pinned: list[str],
    label: str,
    timeout_s: int,
) -> tuple[str, subprocess.CompletedProcess, float, str]:
    nonce = secrets.token_hex(12)
    env = {
        k: v for k, v in os.environ.items() if not k.startswith(("LEAN", "QBP_GATE_"))
    }
    env.update(
        QBP_GATE_CONFIG=str(CONFIG),
        QBP_GATE_PINNED_PATH=":".join(pinned),
        QBP_GATE_PROJECT_PATH=str(oleans),
        QBP_GATE_SRC_ROOTS=":".join(str(r) for r in srcroots),
        QBP_GATE_APPROVED=str(approved_file),
    )
    for k in ("QBP_GATE_FILE_TIMEOUT_S", "QBP_GATE_MARKER"):
        if k in os.environ:
            env[k] = os.environ[k]
    rss_file = approved_file.parent / f"{label}.rss"
    timer = (
        ["/usr/bin/time", "-f", "%M", "-o", str(rss_file)]
        if Path("/usr/bin/time").exists()
        else []
    )
    cmd = (
        runner_prefix(label, timeout_s)
        + timer
        + [str(lean), "--run", str(DRIVER), nonce, *[str(f.path) for f in files]]
    )
    t0 = time.monotonic()
    p = subprocess.run(cmd, capture_output=True, text=True, env=env)
    wall = time.monotonic() - t0
    rss = rss_file.read_text().strip().splitlines()[-1] if rss_file.exists() else "?"
    return nonce, p, wall, rss


def run(
    proofs: Path,
    out: Path,
    pinned: list[str],
    lean: Path = DEFAULT_LEAN,
    timeout_s: int = 3600,
    echo=print,
) -> tuple[int, dict[str, Result], list[dict]]:
    proofs = proofs.resolve()
    files = collect(proofs)
    by_module = {f.module: f for f in files}
    results: dict[str, Result] = {f.module: Result() for f in files}
    groups = group_by_imports(files)
    oleans, snaps, logs = out / "oleans", out / "src", out / "logs"
    for d in (oleans, snaps, logs):
        d.mkdir(parents=True, exist_ok=True)
    approved_file = out / "approved.txt"
    approved: dict[str, str] = {}  # module -> sha256 of the bytes it was built from
    approved_file.write_text("", encoding="utf-8")
    srcroots = sorted({f.root for f in files})
    cfg = grader.load_config(CONFIG)
    summary: list[dict] = []
    pending = dict(groups)
    disagreement = False

    def refuse(f: SrcFile, why: str, kind: str = "REFUSED") -> None:
        r = results[f.module]
        if r.verdict != "DISAGREEMENT":
            r.verdict = kind
        r.reasons.append(why)

    gi = 0
    while pending:
        # groups whose every project import is approved (CLEAN and built)
        ready = [
            k
            for k, fs in pending.items()
            if all(m in approved for f in fs for m in f.project_imports)
        ]
        # groups with a project import that can no longer become approved: refuse, never run
        dead = [
            k
            for k, fs in pending.items()
            if k not in ready
            and any(
                results[m].verdict in ("REFUSED", "DISAGREEMENT")
                for f in fs
                for m in f.project_imports
                if m in results
            )
        ]
        if not ready and not dead:
            for k, fs in pending.items():  # a cycle or an import the graph cannot place
                for f in fs:
                    refuse(
                        f, "no dependency order: a project import never became CLEAN"
                    )
            break
        for k in dead:
            for f in pending.pop(k):
                bad = [
                    m
                    for m in f.project_imports
                    if results.get(m) and results[m].verdict != "CLEAN"
                ]
                refuse(
                    f,
                    f"imports {', '.join(bad)} which has no CLEAN verdict; never run, never built",
                )
        for k in ready:
            fs = pending.pop(k)
            gi += 1
            label = f"lean-gate-g{gi:03d}"
            graded_hash = {f.module: sha256(f.path) for f in fs}
            nonce, p, wall, rss = run_driver(
                lean,
                fs,
                proofs,
                srcroots,
                oleans,
                approved_file,
                pinned,
                label,
                timeout_s,
            )
            (logs / f"{label}.jsonl").write_text(p.stdout, encoding="utf-8")
            (logs / f"{label}.stderr").write_text(p.stderr, encoding="utf-8")
            paths = [str(f.path) for f in fs]
            offences, verdict = grader.grade(p.stdout.splitlines(), nonce, paths, cfg)
            # driver header imports must equal the import list this run ordered the file by
            headers = {}
            for line in p.stdout.splitlines():
                try:
                    rec = json.loads(line)
                except json.JSONDecodeError:
                    continue
                if rec.get("kind") == "header":
                    headers[rec.get("file")] = rec.get("imports")
            if p.returncode != 0 and not offences:
                offences.append(f"<driver>:0: driver exited {p.returncode}")
            for f in fs:
                mine = [o for o in offences if o.startswith(str(f.path) + ":")]
                if f.path.as_posix() in headers and headers[str(f.path)] != [
                    m for m in f.imports if m != "Init"
                ]:
                    refuse(
                        f,
                        f"DISAGREEMENT: driver header imports {headers[str(f.path)]} "
                        f"!= ordered imports {f.imports}",
                        "DISAGREEMENT",
                    )
                    disagreement = True
                for o in mine:
                    if any(mk in o for mk in PREFLIGHT_MARKERS):
                        refuse(
                            f,
                            f"DISAGREEMENT (every project import was approved by this run, "
                            f"the driver's pre-flight refused): {o}",
                            "DISAGREEMENT",
                        )
                        disagreement = True
                    else:
                        refuse(f, o)
                if verdict.get(str(f.path)) != "CLEAN" and not mine:
                    refuse(f, "not graded CLEAN (driver output incomplete)")
            for (
                o
            ) in (
                offences
            ):  # offences not tied to one file (truncated output, bad nonce)
                if not any(o.startswith(str(f.path) + ":") for f in fs):
                    for f in fs:
                        refuse(f, o)
            if HOOK_AFTER_GRADE:
                HOOK_AFTER_GRADE(fs)
            built = 0
            for f in fs:
                if results[f.module].verdict != "PENDING":
                    continue
                snap = snaps / f.rel
                snap.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(f.path, snap)
                h = sha256(snap)
                if h != graded_hash[f.module]:
                    refuse(
                        f,
                        f"source changed between grading and building "
                        f"(graded sha256 {graded_hash[f.module][:16]}, now {h[:16]}); not built",
                    )
                    continue
                snaproot = snaps / f.root.relative_to(proofs)
                ok, why = compile_module(
                    lean,
                    f,
                    snap,
                    snaproot,
                    oleans,
                    pinned,
                    logs / f"build-{f.module}.log",
                )
                if not ok:
                    refuse(f, why)
                    continue
                results[f.module].verdict = "CLEAN"
                approved[f.module] = h
                built += 1
            approved_file.write_text(
                "".join(f"{m}\n" for m in sorted(approved)), encoding="utf-8"
            )
            summary.append(
                {
                    "group": gi,
                    "files": len(fs),
                    "imports": list(k),
                    "wall_s": round(wall, 1),
                    "driver_rss_kb": rss,
                    "clean_built": built,
                }
            )
            echo(
                f"group {gi:3d}: {len(fs)} file(s), {built} clean+built, driver {wall:6.1f} s, "
                f"maxrss {rss} KB, imports {', '.join(k) or '(none)'}"
            )
    (out / "approved.json").write_text(
        json.dumps(approved, indent=1, sort_keys=True), encoding="utf-8"
    )
    for m, r in sorted(results.items()):
        if r.verdict != "CLEAN":
            for why in r.reasons:
                echo(f"{r.verdict} {by_module[m].rel}: {why}")
    n_clean = sum(r.verdict == "CLEAN" for r in results.values())
    total = sum(s["wall_s"] for s in summary)
    echo(
        f"SUMMARY: {n_clean}/{len(results)} default-target files CLEAN and built; "
        f"{len(summary)} driver process(es), driver wall total {total:.1f} s; out {out}"
    )
    code = 3 if disagreement else (0 if n_clean == len(results) else 1)
    return code, results, summary


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--proofs", type=Path, default=REPO / "proofs")
    ap.add_argument(
        "--out", type=Path, help="work dir (default: a new temp dir outside the repo)"
    )
    ap.add_argument(
        "--packages",
        type=Path,
        help="a .lake/packages dir with built oleans (default: <proofs>/.lake/packages)",
    )
    ap.add_argument(
        "--timeout", type=int, default=3600, help="per Lean process, seconds"
    )
    a = ap.parse_args(argv)
    packages = a.packages or a.proofs / ".lake/packages"
    pinned = sorted(str(p) for p in packages.glob("*/.lake/build/lib/lean"))
    if not pinned:
        print(f"no built package oleans under {packages}", file=sys.stderr)
        return 2
    lean = Path(os.environ.get("QBP_GATE_LEAN", str(DEFAULT_LEAN)))
    out = a.out or Path(tempfile.mkdtemp(prefix="lean-gate-"))
    if out.resolve().is_relative_to(REPO.resolve()):
        print("--out must be outside the repository", file=sys.stderr)
        return 2
    code, _, _ = run(a.proofs, out, pinned, lean, a.timeout)
    return code


if __name__ == "__main__":
    sys.exit(main())
