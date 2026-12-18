#!/usr/bin/env python3
"""INSIGHT-octonion-quaternion-branching: a direct v4.36.0 capture of all six witnesses — QBP#860.

Confined-writer edit of the CTH ledger
`archive/cth-inventory/confluent-trust-inventory-v5_3.v0.3.json`, one anchor.

Until now `gamma_add` / `gamma_smul` closures were only DERIVED (subsets of `gammaAut`'s), and the
other four came from a v4.30.0 capture at head 43ae30a (`analysis/755-gamma-axioms.json`). This PR
adds the two missing `#print axioms` lines to `OctonionAutBranching.lean` (print-only), so the
Lean Foundations Gate compile job on the PR's own head logs ALL of them at one clean v4.36.0 build;
`analysis/860-gamma-axioms-v436.json` holds those lines verbatim with the run, job, head and pins.

Edits, on `INSIGHT-octonion-quaternion-branching` only, through `ledger_edit`:
  * `verification.toolchain` / `libraries` / `verified_at`: what the CI build actually had;
  * `verification.verifier`: the "DERIVED" clause replaced by the capture (the historical v4.30.0
    sentence stays, marked superseded);
  * `description`: one clause naming the ℝ-linearity witnesses (QBP#860 AC4, qbp-oppenheimer's nit).
`axiom_closure` and `witnesses` are unchanged (the capture agrees with them; asserted below).
Fail-closed: the capture must be for THIS toolchain and THIS lakefile pin; every name present
exactly once with the standard closure (anything else refuses: report it, never weaken the
anchor); the proof file really carries the print lines.

version/changelog/last_updated are frozen (QBP#817): the change is recorded as ONE fragment under
archive/cth-inventory/changes.d/, written in a second step once the PR number is known.

Usage: python3 scripts/encode_860_gamma_capture.py [--dry-run]            # the ledger edit
       python3 scripts/encode_860_gamma_capture.py --fragment-only --pr N  # the fragment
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
CAPTURE = ROOT / "analysis/860-gamma-axioms-v436.json"
TOOLCHAIN_FILE = ROOT / "proofs/lean-toolchain"
LAKEFILE = ROOT / "proofs/lakefile.lean"
PROOF = ROOT / "proofs/QBP/Foundations/OctonionAutBranching.lean"
FRAGMENT_ISSUE = 860
FRAGMENT_SLUG = "gamma-v436-capture"

ANCHOR = "INSIGHT-octonion-quaternion-branching"
NS = "QBP.Foundations.OctonionAutBranching."
SIX = (
    "gamma_mul",
    "gamma_add",
    "gamma_smul",
    "gamma_fixes_hosted",
    "gamma_id_iff",
    "gamma_bijective",
)
DEF = "gammaAut"
STANDARD = ["propext", "Classical.choice", "Quot.sound"]
SUPERSEDED_FROM = " QBP#851 update:"  # start of the clause the capture replaces
DESC_OLD = "is bijective (`gamma_bijective`); packaged as"
DESC_NEW = (
    "is bijective (`gamma_bijective`); is ℝ-linear (`gamma_add`, `gamma_smul`: the "
    "linearity fields `CDAut 3` membership needs, carried as witnesses since QBP#851); packaged as"
)


def check_capture(
    cap: dict, toolchain_text: str, lakefile_text: str, proof_src: str
) -> None:
    """Fail-closed: this toolchain, this lakefile pin, the six names + the def exactly once
    each with a standard closure, raw lines consistent with the table, print lines in source.
    """
    if cap["toolchain"] != toolchain_text.strip():
        raise SystemExit(
            f"capture toolchain {cap['toolchain']!r} != proofs/lean-toolchain "
            f"{toolchain_text.strip()!r}: re-capture"
        )
    m = re.search(r'mathlib4\.git"\s*@\s*"([0-9a-f]{40})"', lakefile_text)
    if not m or m.group(1) != cap["libraries"]["mathlib"]:
        raise SystemExit("capture mathlib rev != the lakefile pin: re-capture")
    if not re.fullmatch(r"[0-9a-f]{40}", cap["libraries"].get("batteries", "")):
        raise SystemExit("capture batteries rev is not a 40-hex sha")
    if not re.fullmatch(r"[0-9a-f]{40}", cap["ci"]["head_sha"]):
        raise SystemExit("capture CI head sha is not a 40-hex sha")
    names = list(SIX) + [DEF]
    if sorted(cap["theorems"]) != sorted(names):
        raise SystemExit(
            f"capture covers {sorted(cap['theorems'])}, want {sorted(names)}"
        )
    raw = "\n".join(cap["raw"])
    for n in names:
        ms = re.findall(
            rf"'{re.escape(NS + n)}' depends on axioms: \[(.*?)\]", raw, flags=re.S
        )
        if len(ms) != 1:
            raise SystemExit(f"raw output has {len(ms)} lines for {n}, want 1")
        parsed = [x.strip() for x in ms[0].split(",")]
        if parsed != cap["theorems"][n]:
            raise SystemExit(f"raw output for {n} != the recorded closure: {parsed}")
        if sorted(cap["theorems"][n]) != sorted(STANDARD):
            raise SystemExit(
                f"{n}: closure {cap['theorems'][n]} is not exactly {STANDARD}: REPORT IT, do "
                "not weaken the anchor"
            )
        if not re.search(rf"^#print axioms {re.escape(n)}\s*$", proof_src, flags=re.M):
            raise SystemExit(f"proof file has no `#print axioms {n}` line")
    if "sorryAx" in raw:
        raise SystemExit("capture contains sorryAx")


def build_verifier_clause(cap: dict) -> str:
    ci, lib = cap["ci"], cap["libraries"]
    return (
        f" QBP#860 CAPTURE (replaces the v4.30.0 capture of 5 constants and the derived closures "
        f"for gamma_add / gamma_smul that earlier text of this record carried): `#print axioms` "
        f"of all six witnesses ({', '.join(SIX)}) and the def {DEF} were taken at ONE clean "
        f"v4.36.0 build, the Lean Foundations Gate compile job on the PR head (GitHub Actions run "
        f"{ci['run']}, job {ci['job']}, head {ci['head_sha'][:12]}, Lean "
        f"{cap['toolchain'].removeprefix('leanprover/lean4:')}, mathlib {lib['mathlib'][:12]}, "
        f"batteries {lib['batteries'][:12]}; analysis/860-gamma-axioms-v436.json, lines "
        f"verbatim). Every closure = {{{', '.join(STANDARD)}}}. The build includes 5598dd1 and "
        f"the gamma_id_iff proof-script edit. The four theorems and the def captured at "
        f"v4.30.0 / 43ae30a (analysis/755-gamma-axioms.json) have the same closure at v4.36.0; "
        f"gamma_add and gamma_smul had no direct capture before this one. The witness set "
        f"(the 4 theorems plus gamma_add and gamma_smul, 6) was ruled under QBP#851 by "
        f"qbp-oppenheimer."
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
            encoder="scripts/encode_860_gamma_capture.py",
            note=NOTE,
            touched_ids=[ANCHOR],
            dry_run=args.dry_run,
        )
        print(f"{'DRY ' if args.dry_run else ''}fragment: {path}")
        return

    cap = json.loads(CAPTURE.read_text())
    check_capture(
        cap,
        TOOLCHAIN_FILE.read_text(),
        LAKEFILE.read_text(),
        PROOF.read_text(encoding="utf-8"),
    )
    with ledger_edit(LEDGER, dry_run=args.dry_run) as ed:
        a = ed.record("anchors", ANCHOR)
        ver = a["verification"]
        if sorted(ver["axiom_closure"]) != sorted(STANDARD):
            raise SystemExit("anchor axiom_closure is not the standard three")
        if sorted(ver["witnesses"]) != sorted(NS + n for n in SIX):
            raise SystemExit("anchor witnesses are not the six")
        if ver["verifier"].count(SUPERSEDED_FROM) != 1:
            raise SystemExit(
                "verifier does not contain the QBP#851 clause exactly once"
            )
        if "QBP#860 CAPTURE" in ver["verifier"]:
            raise SystemExit(
                "verifier already carries the QBP#860 capture (already applied?)"
            )
        if a["description"].count(DESC_OLD) != 1:
            raise SystemExit("description does not contain the expected wording once")
        before_other = {
            k: json.dumps(v, sort_keys=True)
            for k, v in a.items()
            if k not in ("verification", "description")
        }
        i = ver["verifier"].index(SUPERSEDED_FROM)
        if not ver["verifier"].endswith("Theory ruling: qbp-oppenheimer."):
            raise SystemExit(
                "the QBP#851 clause is not the tail of the verifier: refusing to cut"
            )
        ver["verifier"] = ver["verifier"][:i].rstrip() + build_verifier_clause(cap)
        ver["toolchain"] = cap["toolchain"]
        ver["libraries"] = {
            "mathlib": {
                "ref": cap["libraries"]["mathlib"],
                "sha": cap["libraries"]["mathlib"],
            },
            "batteries": {
                "ref": cap["libraries"]["batteries"],
                "sha": cap["libraries"]["batteries"],
            },
        }
        ver["verified_at"] = cap["ci"]["started_at"]
        a["description"] = a["description"].replace(DESC_OLD, DESC_NEW)
        for k, v in before_other.items():
            if json.dumps(a[k], sort_keys=True) != v:
                raise SystemExit(
                    f"{ANCHOR}: key {k!r} changed (only verification/description may)"
                )
    print(f"{'DRY ' if args.dry_run else ''}#860: {ANCHOR} capture recorded")


NOTE = (
    "QBP#860: INSIGHT-octonion-quaternion-branching's verification now rests on a DIRECT v4.36.0 "
    "capture of all six witnesses (gamma_mul, gamma_add, gamma_smul, gamma_fixes_hosted, "
    "gamma_id_iff, gamma_bijective) from one clean CI build (Lean Foundations Gate run "
    "49042187534, mathlib fc4f59e, batteries b4b25a3): every closure within {propext, "
    "Classical.choice, Quot.sound}; the four theorems and the def captured at v4.30.0 have the same "
    "closure, and gamma_add / gamma_smul had no direct capture before. The 'derived' wording "
    "for gamma_add / gamma_smul is replaced by the capture; verification.toolchain / libraries / "
    "verified_at updated to the build's; description names the ℝ-linearity witnesses. Print-only "
    "edit to OctonionAutBranching.lean (two #print axioms lines). axiom_closure and witnesses "
    "unchanged. Encoding: qbp-implementor writer lane."
)

if __name__ == "__main__":
    main()
