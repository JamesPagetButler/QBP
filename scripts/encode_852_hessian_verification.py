#!/usr/bin/env python3
"""PROOF-hessian measured axiom closure, recorded as `notes` — QBP#852.

Confined-writer edit of the CTH ledger
`archive/cth-inventory/confluent-trust-inventory-v5_3.v0.3.json`.

`PROOF-hessian` (theorem `hessian_traceSq_1152_universal`, the one #582 `native_decide`
allowlist entry) had no recorded verification at the current toolchain. The record `cth lean-link`
proposed (`toolchain=v4.30.0 result=zero-sorry`) was REFUSED (qbp-oppenheimer, issue #852 ruling):
it paired the committed toolchain with library shas from a gitignored local manifest, a
combination that never built. The ruling's gates, and where each is met:

 1. clean v4.36.0 build at the lakefile pin fc4f59e: master CI run 48873022138 (schedule,
    92f8e18, `✔ Built SedenionHessianTraceSq`) and the local build in the capture file;
 2. `#print axioms`: `analysis/852-hessian-axioms.json` (verbatim output, resolved pins);
 3. kind: the closure carries the per-theorem `native_decide` axiom, so it is NOT
    language-clean and `provenance_kind` STAYS `internal-compute` (never relabelled to ungate,
    issue #656 Q4);
 4. record: ONE key, `notes`. NOT an inline `verification` block: the CTH v0.3 schema
    (`$defs/Anchor/allOf`, `provenance_kind` not in {proof, derivation} => no `verification`,
    `proof_state`, `proof_language` or `theorems`) forbids it on an internal-compute anchor, and
    the schema is right (qbp-oppenheimer, theory ruling on PR #879, seq 7567; Red Team seq 7568).
    The evidence lives in the capture file; the notes clause points at it and states the result.

#582 fingerprint kept: `lean_theorem`, `proof_file`, `sorry_count`, `description`,
`provenance_kind`, `pa_*` and every other existing field are byte-identical (the confined writer
proves only the declared key changed; asserted again below). `lean_axiom_allowlist.json` is not
touched.

version/changelog/last_updated are frozen (QBP#817): the change is recorded as ONE fragment under
archive/cth-inventory/changes.d/, written in a second step once the PR number is known.

Usage: python3 scripts/encode_852_hessian_verification.py [--dry-run]            # the ledger edit
       python3 scripts/encode_852_hessian_verification.py --fragment-only --pr N  # the fragment
"""

import argparse
import json
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from cth_ledger_edit import ledger_edit  # noqa: E402
from ledger_fragment import write_fragment  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
LEDGER = ROOT / "archive/cth-inventory/confluent-trust-inventory-v5_3.v0.3.json"
CAPTURE = ROOT / "analysis/852-hessian-axioms.json"
TOOLCHAIN_FILE = ROOT / "proofs/lean-toolchain"
LAKEFILE = ROOT / "proofs/lakefile.lean"
FRAGMENT_ISSUE = 852
FRAGMENT_SLUG = "hessian-axiom-closure-notes"

ANCHOR = "PROOF-hessian"
THEOREM = "hessian_traceSq_1152_universal"
KERNEL_CLEAN_SIBLING = "hessian_trace_128_universal"
STANDARD = ["propext", "Classical.choice", "Quot.sound"]
NATIVE_AXIOM = f"{THEOREM}._native.native_decide.ax_1_1"
RUN = "48873022138"


def _lean_list(items) -> str:
    """Lean's own `#print axioms` list style: `[a, b, c]`, unquoted."""
    return "[" + ", ".join(items) + "]"


def build_notes(cap: dict) -> str:
    """The `notes` clause, DERIVED from the capture (never hardcoded pins): a pin bump that
    is not re-captured fails `check_capture`, and a re-capture changes the text."""
    ver = cap["toolchain"].removeprefix("leanprover/lean4:")
    ml, bt = cap["libraries"]["mathlib"][:12], cap["libraries"]["batteries"][:12]
    return (
        f"QBP#852: measured at Lean {ver} ({cap['toolchain']}; mathlib {ml} is the lakefile "
        f"pin, batteries {bt} is manifest-resolved; analysis/852-hessian-axioms.json, "
        "`#print axioms` output verbatim; the same toolchain and pins build green on CI "
        f"master, run {RUN} at 92f8e18, while the local capture was taken at master "
        f"8717dbc). Result: zero-sorry, no sorryAx. `{THEOREM}` depends on axioms "
        f"{_lean_list(cap['theorems'][THEOREM]['axioms'])}: it is proved by `native_decide`, "
        "so it is compiler-trusted, NOT kernel-checked, and the anchor stays "
        "`internal-compute` (#582 allowlist entry). The sibling "
        f"`{KERNEL_CLEAN_SIBLING}` (a2 = 128) is kernel-clean, closure "
        f"{_lean_list(cap['theorems'][KERNEL_CLEAN_SIBLING]['axioms'])}. On Lean >= 4.29 "
        "`native_decide` adds a per-theorem axiom, not `Lean.ofReduceBool` as the "
        "description's wording (written on an older toolchain) says; both mean "
        "compiler-trusted. No inline `verification` block: the CTH schema forbids it on "
        "internal-compute anchors. `description` is left unchanged (#582 fingerprint)."
    )


NOTE = (
    "QBP#852: PROOF-hessian's measured axiom closure at Lean v4.36.0 is recorded in its `notes` "
    "(not as an inline `verification` block, which the CTH schema forbids on an internal-compute "
    "anchor), from a clean v4.36.0 build (mathlib fc4f59e = the lakefile pin, batteries "
    f"b4b25a3 = manifest-resolved; CI master run {RUN} + analysis/852-hessian-axioms.json). zero-sorry; closure = "
    "{propext, Classical.choice, Quot.sound, per-theorem native_decide axiom}, i.e. NOT "
    "kernel-clean, so provenance_kind stays internal-compute and the #582 fingerprint "
    "(lean_theorem, proof_file, sorry_count, description, pa_*) is untouched. Refused: the "
    "`cth lean-link` v4.30.0 proposal. Theory ruling: qbp-oppenheimer (issue #852; PR #879). "
    "Encoding: qbp-implementor writer lane."
)


def source_uses_native_decide(src: str) -> bool:
    """`native_decide` in CODE (block and line comments stripped), not in prose."""
    code = re.sub(r"/-.*?-/", "", src, flags=re.S)
    code = re.sub(r"--[^\n]*", "", code)
    return re.search(r"\bnative_decide\b", code) is not None


def check_capture(cap: dict, toolchain_text: str, lakefile_text: str) -> None:
    """Fail-closed: the capture is for THIS toolchain and THIS lakefile pin, and its closures
    are what the record will claim."""
    if cap["toolchain"] != toolchain_text.strip():
        raise SystemExit(
            f"capture toolchain {cap['toolchain']!r} != proofs/lean-toolchain "
            f"{toolchain_text.strip()!r}: re-capture"
        )
    m = re.search(r'mathlib4\.git"\s*@\s*"([0-9a-f]{40})"', lakefile_text)
    if not m or m.group(1) != cap["libraries"]["mathlib"]:
        raise SystemExit("capture mathlib rev != the lakefile pin: re-capture")
    bt = cap["libraries"].get("batteries", "")
    if not re.fullmatch(r"[0-9a-f]{40}", bt):
        raise SystemExit(f"capture batteries rev is not a 40-hex sha: {bt!r}")
    t = cap["theorems"][THEOREM]["axioms"]
    if t != STANDARD + [NATIVE_AXIOM]:
        raise SystemExit(f"unexpected closure for {THEOREM}: {t}")
    if cap["theorems"][KERNEL_CLEAN_SIBLING]["axioms"] != STANDARD:
        raise SystemExit(f"{KERNEL_CLEAN_SIBLING} closure is not the standard three")
    raw = "\n".join(cap["raw"])
    for name, row in cap["theorems"].items():
        ms = re.findall(
            rf"'{re.escape(name)}' depends on axioms: \[(.*?)\]", raw, flags=re.S
        )
        if len(ms) != 1:  # exactly one `#print axioms` line per theorem
            raise SystemExit(f"raw output has {len(ms)} lines for {name}, want 1")
        parsed = [x.strip() for x in ms[0].split(",")]
        if parsed != row["axioms"]:
            raise SystemExit(f"raw output for {name} != the recorded axioms: {parsed}")
    if "sorryAx" in raw:
        raise SystemExit("capture contains sorryAx")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--dry-run", action="store_true")
    ap.add_argument("--fragment-only", action="store_true")
    ap.add_argument("--pr", type=int)
    args = ap.parse_args()

    if args.fragment_only:
        if not args.pr:
            raise SystemExit("--fragment-only needs --pr N")
        path = write_fragment(
            issue=FRAGMENT_ISSUE,
            slug=FRAGMENT_SLUG,
            pr=args.pr,
            encoder="scripts/encode_852_hessian_verification.py",
            note=NOTE,
            touched_ids=[ANCHOR],
            dry_run=args.dry_run,
        )
        print(f"{'DRY ' if args.dry_run else ''}fragment: {path}")
        return

    cap = json.loads(CAPTURE.read_text())
    check_capture(cap, TOOLCHAIN_FILE.read_text(), LAKEFILE.read_text())
    src = (ROOT / "proofs/Sprint12-Inherited/SedenionHessianTraceSq.lean").read_text()
    if not source_uses_native_decide(src):
        raise SystemExit("proof file no longer uses native_decide: re-rule the kind")

    with ledger_edit(LEDGER, dry_run=args.dry_run) as ed:
        a = ed.record("anchors", ANCHOR)
        if a.get("provenance_kind") != "internal-compute":
            raise SystemExit(f"{ANCHOR}: provenance_kind is not internal-compute")
        if a.get("lean_theorem") != THEOREM or a.get("sorry_count") != 0:
            raise SystemExit(f"{ANCHOR}: lean_theorem / sorry_count changed")
        if any(
            k in a
            for k in ("verification", "proof_state", "proof_language", "theorems")
        ):
            raise SystemExit(
                f"{ANCHOR}: has a verification/proof_state key (the schema forbids it here)"
            )
        if "notes" in a:
            raise SystemExit(f"{ANCHOR}: already has notes (already applied?)")
        before = {k: json.dumps(v, sort_keys=True) for k, v in a.items()}
        a["notes"] = build_notes(cap)
        # #582 fingerprint: every pre-existing key is byte-identical
        for k, v in before.items():
            if json.dumps(a[k], sort_keys=True) != v:
                raise SystemExit(f"{ANCHOR}: pre-existing key {k!r} changed")
        if set(a) - set(before) != {"notes"}:
            raise SystemExit(f"{ANCHOR}: unexpected new keys {set(a) - set(before)}")

    print(f"{'DRY ' if args.dry_run else ''}#852: {ANCHOR} notes recorded")


if __name__ == "__main__":
    main()
