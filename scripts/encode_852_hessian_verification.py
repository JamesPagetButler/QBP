#!/usr/bin/env python3
"""PROOF-hessian verification record — QBP#852.

Confined-writer edit of the CTH ledger
`archive/cth-inventory/confluent-trust-inventory-v5_3.v0.3.json`.

`PROOF-hessian` (theorem `hessian_traceSq_1152_universal`, the one #582 `native_decide`
allowlist entry) had no verification record. The record `cth lean-link` proposed
(`toolchain=v4.30.0 result=zero-sorry`) was REFUSED (qbp-oppenheimer, issue #852 ruling): it
paired the committed toolchain with library shas from a gitignored local manifest, a
combination that never built. The ruling's gates, and where each is met:

 1. clean v4.36.0 build at the lakefile pin fc4f59e: master CI run 48873022138 (schedule,
    92f8e18, `✔ Built SedenionHessianTraceSq`) and the local build in the capture file;
 2. `#print axioms`: `analysis/852-hessian-axioms.json` (verbatim output, resolved pins);
 3. kind: the closure carries the per-theorem `native_decide` axiom, so it is NOT
    language-clean and `provenance_kind` STAYS `internal-compute` (never relabelled to ungate,
    issue #656 Q4);
 4. mint: ONE key, `verification`, from that capture, plus one `notes` clause.

#582 fingerprint kept: `lean_theorem`, `proof_file`, `sorry_count`, `description`,
`provenance_kind`, `pa_*` and every other existing field are byte-identical (the confined writer
proves only the declared keys changed; asserted again below). `lean_axiom_allowlist.json` is not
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
FRAGMENT_SLUG = "hessian-verification-record"

ANCHOR = "PROOF-hessian"
THEOREM = "hessian_traceSq_1152_universal"
KERNEL_CLEAN_SIBLING = "hessian_trace_128_universal"
STANDARD = ["propext", "Classical.choice", "Quot.sound"]
NATIVE_AXIOM = f"{THEOREM}._native.native_decide.ax_1_1"
VERIFIED_AT = "2026-12-12T00:00:00Z"
RUN = "48873022138"

VERIFIER = (
    "lake build SedenionHessianTraceSq + #print axioms, leanprover/lean4:v4.36.0 at the "
    "lakefile pins (mathlib fc4f59e, batteries b4b25a3), captured 2026-12-12 on master 8717dbc "
    "(analysis/852-hessian-axioms.json, output verbatim); the same build is green on CI master, "
    f"run {RUN} (92f8e18). No sorry. The closure is NOT kernel-clean: `{THEOREM}` is proved "
    "by `native_decide` (compiler-computed), so its closure carries the per-theorem axiom "
    f"`{NATIVE_AXIOM}` and the anchor stays `internal-compute` (#582 allowlist entry). The "
    f"sibling `{KERNEL_CLEAN_SIBLING}` (a2 = 128) is kernel-clean, closure "
    f"{STANDARD}. Wording of verified_at and verifier is the writer lane's (qbp-implementor), "
    "ruling: qbp-oppenheimer (issue #852, 2026-12-01 gates 1-4)."
)
NOTES_CLAUSE = (
    "QBP#852: verification recorded at v4.36.0. On Lean >= 4.29 `native_decide` adds a "
    "per-theorem axiom (`<theorem>._native.native_decide.ax_1_1`), not `Lean.ofReduceBool` as "
    "the description's wording (written on an older toolchain) says; both mean "
    "compiler-trusted, not kernel-checked. `description` is left unchanged (#582 fingerprint)."
)
NOTE = (
    "QBP#852: PROOF-hessian gets its missing verification record, minted from a clean v4.36.0 "
    "build at the lakefile pins (mathlib fc4f59e, batteries b4b25a3; CI master run "
    f"{RUN} + the capture in analysis/852-hessian-axioms.json) instead of the refused "
    "`cth lean-link` v4.30.0 proposal. result=zero-sorry; axiom_closure is the measured "
    "{propext, Classical.choice, Quot.sound, per-theorem native_decide axiom}, i.e. NOT "
    "kernel-clean, so provenance_kind stays internal-compute and the #582 fingerprint "
    "(lean_theorem, proof_file, sorry_count, description, pa_*) is untouched. One notes clause "
    "records that Lean >= 4.29 names the native_decide axiom per theorem. Theory ruling: "
    "qbp-oppenheimer (issue #852). Encoding: qbp-implementor writer lane."
)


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
    t = cap["theorems"][THEOREM]["axioms"]
    if t != STANDARD + [NATIVE_AXIOM]:
        raise SystemExit(f"unexpected closure for {THEOREM}: {t}")
    if cap["theorems"][KERNEL_CLEAN_SIBLING]["axioms"] != STANDARD:
        raise SystemExit(f"{KERNEL_CLEAN_SIBLING} closure is not the standard three")
    raw = "\n".join(cap["raw"])
    if "sorryAx" in raw:
        raise SystemExit("capture contains sorryAx")
    if NATIVE_AXIOM not in raw:
        raise SystemExit("raw output does not contain the native_decide axiom")


def build_record(cap: dict) -> dict:
    libs = cap["libraries"]
    return {
        "toolchain": cap["toolchain"],
        "libraries": {
            "mathlib": {"ref": libs["mathlib"], "sha": libs["mathlib"]},
            "batteries": {"ref": libs["batteries"], "sha": libs["batteries"]},
        },
        "verified_at": VERIFIED_AT,
        "verifier": VERIFIER,
        "result": "zero-sorry",
        "axiom_closure": list(cap["theorems"][THEOREM]["axioms"]),
    }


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
    if "native_decide" not in src:
        raise SystemExit("proof file no longer uses native_decide: re-rule the kind")

    with ledger_edit(LEDGER, dry_run=args.dry_run) as ed:
        a = ed.record("anchors", ANCHOR)
        if a.get("provenance_kind") != "internal-compute":
            raise SystemExit(f"{ANCHOR}: provenance_kind is not internal-compute")
        if a.get("lean_theorem") != THEOREM or a.get("sorry_count") != 0:
            raise SystemExit(f"{ANCHOR}: lean_theorem / sorry_count changed")
        if a.get("verification") or a.get("proof_state"):
            raise SystemExit(
                f"{ANCHOR}: already has a verification record / proof_state"
            )
        before = {k: json.dumps(v, sort_keys=True) for k, v in a.items()}
        a["verification"] = build_record(cap)
        a["notes"] = NOTES_CLAUSE
        # #582 fingerprint: every pre-existing key is byte-identical
        for k, v in before.items():
            if json.dumps(a[k], sort_keys=True) != v:
                raise SystemExit(f"{ANCHOR}: pre-existing key {k!r} changed")
        if set(a) - set(before) != {"verification", "notes"}:
            raise SystemExit(f"{ANCHOR}: unexpected new keys {set(a) - set(before)}")

    print(f"{'DRY ' if args.dry_run else ''}#852: {ANCHOR} verification recorded")


if __name__ == "__main__":
    main()
