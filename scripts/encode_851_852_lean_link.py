#!/usr/bin/env python3
"""lean-link housekeeping — QBP#851 (QBP#852 is held, see below).

Confined-writer edit of the CTH ledger
`archive/cth-inventory/confluent-trust-inventory-v5_3.v0.3.json`.

 * #851 — `INSIGHT-octonion-quaternion-branching` cited `gammaAut` (a `def`, the `CDAut 3`
   packaging of γ) as a verified theorem under `provenance_kind: proof`; `cth lean-link`
   gives no proof credit to a def (provenance-kind mismatch). Ruling (qbp-oppenheimer,
   issuecomment-7317348758 + live-test seq 6489): KEEP `provenance_kind: proof`; drop
   `gammaAut` from `lean_companion_theorems`, from `theorems[]` and from
   `verification.witnesses`; add one `notes` clause. `name` / `description` unchanged.
   `verification.axiom_closure` is left as is: it must equal the closure of every remaining
   witness in `analysis/755-gamma-axioms.json` (checked below, fail-closed).

 * #852 — NOT applied here (held): the record `cth lean-link`
   proposes for `PROOF-hessian` pairs toolchain v4.36.0 (from `proofs/lean-toolchain`) with the
   v4.30-era library shas of the stale `proofs/lake-manifest.json`; surfaced to the theory owner
   and cth before any write.

version/changelog/last_updated are frozen (QBP#817): the change is recorded as ONE fragment under
archive/cth-inventory/changes.d/, written in a second step once the PR number is known.

Usage: python3 scripts/encode_851_852_lean_link.py [--dry-run]            # the ledger edit
       python3 scripts/encode_851_852_lean_link.py --fragment-only --pr N  # the fragment
"""

import argparse
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from cth_ledger_edit import ledger_edit  # noqa: E402
from ledger_fragment import write_fragment  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
LEDGER = ROOT / "archive/cth-inventory/confluent-trust-inventory-v5_3.v0.3.json"
AXIOMS = ROOT / "analysis/755-gamma-axioms.json"
FRAGMENT_ISSUE = 851
FRAGMENT_SLUG = "gammaaut-def-not-a-witness"

ANCHOR = "INSIGHT-octonion-quaternion-branching"
NS = "QBP.Foundations.OctonionAutBranching."
DEF = "gammaAut"
NOTES_CLAUSE = "`gammaAut` (def) packages γ as `CDAut 3`; its bijectivity field is `gamma_bijective`."


NOTE = (
    "QBP#851: INSIGHT-octonion-quaternion-branching no longer cites `gammaAut` (a def, the "
    "CDAut 3 packaging of γ) as a verified theorem — dropped from lean_companion_theorems, "
    "theorems[] and verification.witnesses; provenance_kind stays `proof` (the claim is carried "
    "by gamma_mul, gamma_fixes_hosted, gamma_id_iff, gamma_bijective); one notes clause added; "
    "name/description and axiom_closure unchanged (the closure of the four remaining witnesses "
    "matches analysis/755-gamma-axioms.json). Theory ruling: qbp-oppenheimer "
    "(issuecomment-7317348758, live-test seq 6489). Found by the inter#325 slot-8 "
    "`cth lean-link` before-state baseline. Encoding: qbp-implementor writer lane."
)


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
            encoder="scripts/encode_851_852_lean_link.py",
            note=NOTE,
            touched_ids=[ANCHOR],
            dry_run=args.dry_run,
        )
        print(f"{'DRY ' if args.dry_run else ''}fragment: {path}")
        return

    axioms = json.loads(AXIOMS.read_text())

    with ledger_edit(LEDGER, dry_run=args.dry_run) as ed:
        a = ed.record("anchors", ANCHOR)
        if a.get("provenance_kind") != "proof":
            raise SystemExit(
                f"{ANCHOR}: provenance_kind is not proof (ruling keeps it)"
            )

        # lean_companion_theorems
        comp = a["lean_companion_theorems"]
        if NS + DEF not in comp:
            raise SystemExit(
                "gammaAut not in lean_companion_theorems (already applied?)"
            )
        a["lean_companion_theorems"] = [c for c in comp if c != NS + DEF]

        # theorems[]
        thms = a["theorems"]
        if DEF not in [t["name"] for t in thms]:
            raise SystemExit("gammaAut not in theorems[] (already applied?)")
        a["theorems"] = [t for t in thms if t["name"] != DEF]

        # verification.witnesses
        ver = a["verification"]
        wit = ver["witnesses"]
        if NS + DEF not in wit:
            raise SystemExit(
                "gammaAut not in verification.witnesses (already applied?)"
            )
        ver["witnesses"] = [w for w in wit if w != NS + DEF]

        # the remaining witnesses must still be exactly the four theorems, and their closure
        # (from the committed #755 capture) must equal the recorded axiom_closure.
        want = {
            NS + n
            for n in (
                "gamma_mul",
                "gamma_fixes_hosted",
                "gamma_id_iff",
                "gamma_bijective",
            )
        }
        if len(ver["witnesses"]) != len(want) or set(ver["witnesses"]) != want:
            raise SystemExit(f"unexpected remaining witnesses: {ver['witnesses']}")
        for w in ver["witnesses"]:
            row = next((v for v in axioms.values() if v["fq"] == w), None)
            if row is None or sorted(row["axioms"]) != sorted(ver["axiom_closure"]):
                raise SystemExit(f"axiom_closure does not match the capture for {w}")
        if sorted(t["name"] for t in a["theorems"]) != sorted(
            w.removeprefix(NS) for w in want
        ) or any(t["status"] != "verified" for t in a["theorems"]):
            raise SystemExit(f"unexpected theorems[] after the edit: {a['theorems']}")
        # companion list and witnesses agree on the theorems (lean_theorem + 3 companions)
        if {a["lean_theorem"], *a["lean_companion_theorems"]} != want:
            raise SystemExit(
                "lean_theorem + lean_companion_theorems != remaining witnesses"
            )

        # notes: one clause, appended once
        cur = a.get("notes", "")
        if NOTES_CLAUSE in cur:
            raise SystemExit("notes clause already present")
        a["notes"] = (cur.rstrip() + " " + NOTES_CLAUSE).strip()

    print(f"{'DRY ' if args.dry_run else ''}#851: {ANCHOR} edited")


if __name__ == "__main__":
    main()
