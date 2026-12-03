#!/usr/bin/env python3
"""Check that a `lake-manifest.json` pins Mathlib exactly once, at the expected rev (QBP#837 AC1).

    check_mathlib_manifest.py MANIFEST REV

Exit 0 when exactly one package named `mathlib` exists and its `rev` equals REV; exit 1 otherwise
(zero entries, two or more entries, or a different rev); exit 2 on unreadable input. The earlier
inline check took the first `mathlib` entry, so a second entry could carry a different rev unseen.
"""

from __future__ import annotations

import json
import sys


def check(manifest: object, rev: str) -> tuple[bool, str]:
    pkgs = manifest.get("packages") if isinstance(manifest, dict) else None
    if not isinstance(pkgs, list):
        return False, "manifest has no 'packages' list"
    entries = [p for p in pkgs if isinstance(p, dict) and p.get("name") == "mathlib"]
    if len(entries) != 1:
        return False, f"expected exactly one mathlib entry, found {len(entries)}"
    got = entries[0].get("rev")
    if not isinstance(rev, str) or not rev:
        return False, "expected rev is empty or not a string"
    if not isinstance(got, str) or not got:
        return False, "the mathlib entry has no usable rev"
    if got != rev:
        return False, f"manifest pins Mathlib to {got!r}, expected {rev!r}"
    return True, "ok"


def main(argv: list[str]) -> int:
    if len(argv) != 3:
        print("usage: check_mathlib_manifest.py MANIFEST REV", file=sys.stderr)
        return 2
    try:
        with open(argv[1], encoding="utf-8") as f:
            manifest = json.load(f)
    except (OSError, ValueError) as e:
        print(f"check_mathlib_manifest: cannot read {argv[1]!r}: {e}", file=sys.stderr)
        return 2
    ok, msg = check(manifest, argv[2])
    print(msg, file=sys.stderr if not ok else sys.stdout)
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
