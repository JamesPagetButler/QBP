#!/usr/bin/env python3
"""QBP#836: the Sprint12 declaration signatures did not change.

Dumps, per module and one process per module (Graphene and Kitaev both define a root-level
`mulSign`, so they cannot share an environment), every declaration's name, kind, universe
parameters, type and axiom set with `SigDump.lean`, normalises compiler hygiene names, and compares
with the committed baseline `signatures/sprint12.tsv` (taken from the base commit, BEFORE the
`#eval` removals). Any added, removed or changed declaration, type or axiom set FAILS. A dump that
does not run is a FAILURE, never an empty diff (an earlier draft diffed two identical compile errors).

usage: check_signatures.py --lean-path <dir with the built .olean files> [--lean <binary>]
"""

import argparse
import difflib
import os
import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
MODULES = [
    "Bi2Se3",
    "Crystallisation",
    "Elements",
    "Graphene",
    "Kitaev",
    "Quaternion",
    "Sedenion",
    "SedenionHessianTraceSq",
]
HYG = re.compile(r"_@\.[^ )]*_hyg\.[0-9]+")


def normalise(text: str) -> str:
    return HYG.sub("_@HYG", text)


def dump(lean: str, lean_path: str, module: str) -> str:
    env = dict(os.environ, LEAN_PATH=lean_path)
    r = subprocess.run(
        [lean, "--run", str(HERE / "SigDump.lean"), module],
        capture_output=True,
        text=True,
        env=env,
    )
    if r.returncode != 0 or not r.stdout.strip():
        raise SystemExit(
            f"signature dump of {module} FAILED (rc {r.returncode}): "
            f"{(r.stderr or r.stdout)[:300]}"
        )
    return "".join(f"{module}\t{ln}\n" for ln in r.stdout.splitlines())


def compare(baseline: str, current: str) -> list:
    return list(
        difflib.unified_diff(
            baseline.splitlines(),
            current.splitlines(),
            "baseline",
            "current",
            lineterm="",
            n=0,
        )
    )


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--lean-path", required=True)
    ap.add_argument("--lean", default="lean")
    ap.add_argument("--baseline", default=str(HERE / "signatures" / "sprint12.tsv"))
    a = ap.parse_args()
    cur = normalise("".join(dump(a.lean, a.lean_path, m) for m in MODULES))
    base = Path(a.baseline).read_text(encoding="utf-8")
    diff = compare(base, cur)
    if diff:
        print("\n".join(diff[:80]))
        print(
            f"FAIL: {len(diff)} diff lines against the base signatures", file=sys.stderr
        )
        return 1
    print(f"OK: {len(cur.splitlines())} declarations, identical to the base signatures")
    return 0


if __name__ == "__main__":
    sys.exit(main())
