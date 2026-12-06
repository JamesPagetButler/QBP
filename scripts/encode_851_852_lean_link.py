#!/usr/bin/env python3
"""lean-link housekeeping — QBP#851 (QBP#852 is held, see below).

Confined-writer edit of the CTH ledger
`archive/cth-inventory/confluent-trust-inventory-v5_3.v0.3.json`.

 * #851 — `INSIGHT-octonion-quaternion-branching` cited `gammaAut` (a `def`, the `CDAut 3`
   packaging of γ) as a verified theorem under `provenance_kind: proof`; `cth lean-link`
   gives no proof credit to a def (provenance-kind mismatch). Ruling (qbp-oppenheimer,
   issuecomment-7317348758 + live-test seq 6489 + §I4 issuecomment-7324250772): KEEP
   `provenance_kind: proof`; drop `gammaAut` from `lean_companion_theorems`, from `theorems[]`
   and from `verification.witnesses`; BUT `gammaAut`'s body (OctonionAutBranching.lean l.683-689)
   also carries the ℝ-linearity `CDAut 3` needs (`gamma_add`, `gamma_smul`), which no kept
   witness covered, so those two ARE added as witnesses (the anchor's claim is "γ(a,b) ∈ Aut(𝕆)",
   not just "multiplicative and bijective"). `name` is re-worded to match (a `def` is not
   "kernel-proven"); `description` unchanged; one `notes` clause; one verifier clause.

   Axiom closures: the 4 originals are CAPTURED in `analysis/755-gamma-axioms.json`
   (toolchain v4.30.0, head 43ae30a). `gamma_add` / `gamma_smul` are NOT separately captured;
   their closure is DERIVED, stated as derived: each is referenced by `gammaAut`'s body, a
   constant's axiom closure contains the closure of every constant it references, so each
   closure is a subset of `gammaAut`'s captured closure, which is language-clean and equals the
   anchor's `axiom_closure`. The derivation preconditions are checked below, fail-closed
   (the body lines exist in the proof file; gammaAut's captured closure equals axiom_closure
   and is within the standard three). A direct capture is a possible follow-up.

 * #852 — NOT applied here (held): `PROOF-hessian` has no verification record to keep and
   the proposed one would attest a combination that never ran (qbp-oppenheimer seq 6511,
   cth-implementor seq 6508, confluent-trust#149).

version/changelog/last_updated are frozen (QBP#817): the change is recorded as ONE fragment under
archive/cth-inventory/changes.d/, written in a second step once the PR number is known.

Usage: python3 scripts/encode_851_852_lean_link.py [--dry-run]            # the ledger edit
       python3 scripts/encode_851_852_lean_link.py --fragment-only --pr N  # the fragment
"""

import argparse
import json
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from cth_ledger_edit import ledger_edit  # noqa: E402
from ledger_fragment import write_fragment  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
LEDGER = ROOT / "archive/cth-inventory/confluent-trust-inventory-v5_3.v0.3.json"
AXIOMS = ROOT / "analysis/755-gamma-axioms.json"
PROOF = ROOT / "proofs/QBP/Foundations/OctonionAutBranching.lean"
FRAGMENT_ISSUE = 851
FRAGMENT_SLUG = "gammaaut-def-not-a-witness"

ANCHOR = "INSIGHT-octonion-quaternion-branching"
NS = "QBP.Foundations.OctonionAutBranching."
DEF = "gammaAut"
CAPTURED = ("gamma_mul", "gamma_fixes_hosted", "gamma_id_iff", "gamma_bijective")
DERIVED = (
    "gamma_add",
    "gamma_smul",
)  # ℝ-linearity of CDAut 3, closure derived from gammaAut's
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
BODY_LINES = ("map_add := gamma_add a b", "map_smul := gamma_smul a b")
CAPTURE_COMMIT = "43ae30a"  # head the 755 axiom closures were captured at
PROOF_REL = "proofs/QBP/Foundations/OctonionAutBranching.lean"

NOTES_CLAUSE = (
    "`gammaAut` (def) packages γ as `CDAut 3`; its bijectivity field is `gamma_bijective`, "
    "its ℝ-linearity fields are `gamma_add` / `gamma_smul`."
)
NAME_OLD = (
    "(OctonionAutBranching: gamma_mul, gamma_fixes_hosted, gamma_id_iff, gamma_bijective, "
    "gammaAut)"
)
NAME_NEW = (
    "(OctonionAutBranching: gamma_mul, gamma_add, gamma_smul, gamma_fixes_hosted, "
    "gamma_id_iff, gamma_bijective; packaged as the def `gammaAut : CDAut 3`)"
)
VERIFIER_CLAUSE = (
    " QBP#851 update: the 5 constants captured at 43ae30a were gamma_mul, gamma_fixes_hosted, "
    "gamma_id_iff, gamma_bijective and the def gammaAut; the witnesses are now the 4 theorems "
    "plus gamma_add and gamma_smul (6). gamma_add / gamma_smul were NOT separately captured: "
    "their axiom closures are DERIVED as subsets of gammaAut's captured closure, because "
    "gammaAut's body (OctonionAutBranching.lean l.687-693 at 43ae30a, l.683-689 at master "
    "574d999; the block is byte-identical at both) references both. "
    "Theory ruling: qbp-oppenheimer."
)

NOTE = (
    "QBP#851: INSIGHT-octonion-quaternion-branching no longer cites `gammaAut` (a def, the "
    "CDAut 3 packaging of γ) as a verified theorem — dropped from lean_companion_theorems, "
    "theorems[] and verification.witnesses; provenance_kind stays `proof`. The ℝ-linearity that "
    "CDAut 3 membership needs, which only gammaAut's body carried, is now carried explicitly: "
    "gamma_add and gamma_smul are added to lean_companion_theorems, theorems[] and "
    "verification.witnesses (6 witnesses: gamma_mul, gamma_add, gamma_smul, gamma_fixes_hosted, "
    "gamma_id_iff, gamma_bijective). Their axiom closure is DERIVED (subset of gammaAut's "
    "captured closure; not separately captured) and stated as such in the verifier text; "
    "axiom_closure unchanged. `name` re-worded so the def is no longer listed as kernel-proven; "
    "one notes clause added; description unchanged. Theory ruling: qbp-oppenheimer "
    "(issuecomment-7317348758, live-test seq 6489, §I4 issuecomment-7324250772). Found by the "
    "inter#325 slot-8 `cth lean-link` before-state baseline. Encoding: qbp-implementor writer lane."
)


def gamma_aut_block(src: str) -> str:
    """The text of `def gammaAut ... ` up to its first blank line (the whole declaration)."""
    start = src.find("\ndef gammaAut ")
    if start < 0:
        raise SystemExit("no `def gammaAut` in the proof file")
    end = src.find("\n\n", start + 1)
    return src[start + 1 : end if end >= 0 else len(src)]


def _git_pinned_block() -> "str | None":
    """gammaAut's block at the capture commit, or None if that commit is unavailable."""
    try:
        out = subprocess.run(
            ["git", "-C", str(ROOT), "show", f"{CAPTURE_COMMIT}:{PROOF_REL}"],
            capture_output=True,
            text=True,
            check=True,
        ).stdout
    except (subprocess.CalledProcessError, OSError):
        return None
    return gamma_aut_block(out)


def _check_closures(
    ver: dict,
    axioms: dict,
    proof_src: str,
    pinned: "str | None",
    skip_pin: bool = False,
) -> None:
    """Fail-closed: 4 captured closures == axiom_closure; the 2 derived ones are sound."""
    closure = sorted(ver["axiom_closure"])
    if not set(closure) <= STANDARD:
        raise SystemExit(f"axiom_closure not language-clean: {closure}")
    for n in CAPTURED + (DEF,):
        row = next((v for v in axioms.values() if v["fq"] == NS + n), None)
        if row is None or sorted(row["axioms"]) != closure:
            raise SystemExit(f"axiom_closure does not match the capture for {n}")
    # derivation precondition: INSIDE the `def gammaAut` block (not anywhere in the file) the
    # body really references both derived constants, and that block is the one the closures
    # were captured against (Gemini r2: scope + pin to the capture commit)
    block = gamma_aut_block(proof_src)
    for line in BODY_LINES:
        if not any(ln.strip() == line for ln in block.splitlines()):
            raise SystemExit(f"gammaAut body no longer contains {line!r}")
    if skip_pin:
        return
    if pinned is None:
        raise SystemExit(
            f"capture commit {CAPTURE_COMMIT} unavailable: cannot pin gammaAut's block "
            "(fetch it, or re-run with --skip-pin and say so on the PR)"
        )
    if block != pinned:
        raise SystemExit(f"gammaAut's block differs from its {CAPTURE_COMMIT} version")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--dry-run", action="store_true")
    ap.add_argument("--fragment-only", action="store_true")
    ap.add_argument("--pr", type=int)
    ap.add_argument("--skip-pin", action="store_true")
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
    proof_src = PROOF.read_text(encoding="utf-8")
    want = {NS + n for n in CAPTURED + DERIVED}

    with ledger_edit(LEDGER, dry_run=args.dry_run) as ed:
        a = ed.record("anchors", ANCHOR)
        if a.get("provenance_kind") != "proof":
            raise SystemExit(
                f"{ANCHOR}: provenance_kind is not proof (ruling keeps it)"
            )
        ver = a["verification"]
        _check_closures(
            ver, axioms, proof_src, _git_pinned_block(), skip_pin=args.skip_pin
        )

        # lean_companion_theorems: drop the def, add the two linearity theorems
        comp = a["lean_companion_theorems"]
        if NS + DEF not in comp:
            raise SystemExit(
                "gammaAut not in lean_companion_theorems (already applied?)"
            )
        if any(NS + n in comp for n in DERIVED):
            raise SystemExit("gamma_add/gamma_smul already in lean_companion_theorems")
        a["lean_companion_theorems"] = [c for c in comp if c != NS + DEF] + [
            NS + n for n in DERIVED
        ]

        # theorems[]
        thms = a["theorems"]
        if DEF not in [t["name"] for t in thms]:
            raise SystemExit("gammaAut not in theorems[] (already applied?)")
        if any(t["name"] in DERIVED for t in thms):
            raise SystemExit("gamma_add/gamma_smul already in theorems[]")
        a["theorems"] = [t for t in thms if t["name"] != DEF] + [
            {"name": n, "status": "verified"} for n in DERIVED
        ]

        # verification.witnesses
        wit = ver["witnesses"]
        if NS + DEF not in wit:
            raise SystemExit(
                "gammaAut not in verification.witnesses (already applied?)"
            )
        if any(NS + n in wit for n in DERIVED):
            raise SystemExit("gamma_add/gamma_smul already in verification.witnesses")
        ver["witnesses"] = [w for w in wit if w != NS + DEF] + [NS + n for n in DERIVED]

        # post-conditions: exactly the six, no duplicates, all three lists agree
        if len(ver["witnesses"]) != len(want) or set(ver["witnesses"]) != want:
            raise SystemExit(f"unexpected witnesses: {ver['witnesses']}")
        if sorted(t["name"] for t in a["theorems"]) != sorted(
            w.removeprefix(NS) for w in want
        ) or any(t["status"] != "verified" for t in a["theorems"]):
            raise SystemExit(f"unexpected theorems[] after the edit: {a['theorems']}")
        if {a["lean_theorem"], *a["lean_companion_theorems"]} != want or (
            len(a["lean_companion_theorems"]) != len(want) - 1
        ):
            raise SystemExit("lean_theorem + lean_companion_theorems != witnesses")

        # name: the def is no longer listed as kernel-proven
        if a["name"].count(NAME_OLD) != 1:
            raise SystemExit("anchor name does not contain the expected old wording")
        a["name"] = a["name"].replace(NAME_OLD, NAME_NEW)

        # verifier: one clause, appended once
        if VERIFIER_CLAUSE in ver["verifier"]:
            raise SystemExit("verifier clause already present")
        ver["verifier"] = ver["verifier"].rstrip() + VERIFIER_CLAUSE

        # notes: one clause, appended once
        cur = a.get("notes", "")
        if NOTES_CLAUSE in cur:
            raise SystemExit("notes clause already present")
        a["notes"] = (cur.rstrip() + " " + NOTES_CLAUSE).strip()

    print(f"{'DRY ' if args.dry_run else ''}#851: {ANCHOR} edited")


if __name__ == "__main__":
    main()
