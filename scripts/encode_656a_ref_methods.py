#!/usr/bin/env python3
"""QBP#656 section A: mint 11 `REF-method-*` anchors and re-point every `DERIV-<m>` citation.

Confined-writer edit of the CTH ledger
`archive/cth-inventory/confluent-trust-inventory-v5_3.v0.3.json` through `ledger_edit`
(appends declared via `ed.append`, edits via `ed.record`, for both `anchors` and `chains`):

  * 11 new anchors REF-method-{rge,slater,ie,screening,electronegativity,tpd,teff,lambda,
    xi,ionic-radii,tolerance}: provenance T (NOT E: E would make them terminal and silently
    ground the chains), provenance_kind theory-external, status coherent (untested for the three unpinned
    ones: tpd, teff, lambda), tier 3, no value/error fields, one external reference each in `measured_source` (tpd, teff, lambda:
    'unpinned (interpretation only; see citing text)').
  * 10 owner anchors: `DERIV-<m>` replaced by `REF-method-<m>` in `prediction_chain`, same
    position (MEAS-sin2tw, MEAS-alphas, MEAS-udd, MEAS-delta, MEAS-jd, MEAS-tolfac, FLAG-J,
    FLAG-xi, FLAG-postd-IE, PRED-willow-j).
  * 4 `chains[]` records: `weakest_link_id` re-pointed (CHAIN-alpha-to-udd,
    CHAIN-alpha-to-tolerance, CHAIN-udd-to-J, CHAIN-udd-to-Jd).

Register `docs/cth/root-audit-register.json`: the 11 `unresolved-id` entries DERIV-<m> are
removed; ONE `dangling-derived-chain` entry for PRED-willow-j is added (its chain now ends
in a non-terminal REF-method-tpd, which is unpinned and untested; the entry stays until
REF-method-tpd is pinned and no longer untested AND #857 makes REF terminal for such
records). Nothing else in
the file moves.

Fail closed: every owner/chain stored value must equal OLD, none of the 11 new ids may
exist, no other DERIV-<m> citation may remain anywhere after the edit, and every register
id to remove must be present, so a stale or already-edited tree is refused (a re-run is a
refusal).

version/changelog/last_updated are frozen (QBP#817): ONE fragment under changes.d/.

Usage: python3 scripts/encode_656a_ref_methods.py [--dry-run] [--pr N]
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
REGISTER = ROOT / "docs/cth/root-audit-register.json"
FRAGMENT_ISSUE = 656
FRAGMENT_SLUG = "ref-methods"
DEFAULT_PR = 867
ISSUE_URL = "https://github.com/JamesPagetButler/QBP/issues/656"

METHODS = (
    "rge",
    "slater",
    "ie",
    "screening",
    "electronegativity",
    "tpd",
    "teff",
    "lambda",
    "xi",
    "ionic-radii",
    "tolerance",
)
NEW_IDS = tuple(f"REF-method-{m}" for m in METHODS)

# owner anchor -> OLD prediction_chain (the NEW chain is OLD with DERIV-<m> -> REF-method-<m>)
OWNERS = {
    "MEAS-sin2tw": ["PROOF-eigenratios", "INST-f0", "DERIV-rge"],
    "MEAS-alphas": ["PROOF-eigenratios", "INST-f0", "DERIV-rge"],
    "MEAS-udd": ["MEAS-alpha", "DERIV-slater", "DERIV-ie", "DERIV-screening"],
    "MEAS-delta": ["MEAS-alpha", "DERIV-slater", "DERIV-ie", "DERIV-electronegativity"],
    "MEAS-jd": [
        "PROOF-cl6",
        "MEAS-udd",
        "MEAS-delta",
        "DERIV-tpd",
        "DERIV-teff",
        "DERIV-lambda",
        "DERIV-xi",
    ],
    "MEAS-tolfac": [
        "MEAS-alpha",
        "DERIV-slater",
        "DERIV-ionic-radii",
        "DERIV-tolerance",
    ],
    "FLAG-J": ["MEAS-udd", "MEAS-delta", "DERIV-tpd", "DERIV-teff"],
    "FLAG-xi": ["MEAS-delta", "DERIV-teff"],
    "FLAG-postd-IE": ["MEAS-alpha", "DERIV-slater"],
    "PRED-willow-j": ["MEAS-udd", "MEAS-delta", "DERIV-tpd"],
}
# chains[] id -> OLD weakest_link_id
CHAINS = {
    "CHAIN-alpha-to-udd": "DERIV-slater",
    "CHAIN-alpha-to-tolerance": "DERIV-ionic-radii",
    "CHAIN-udd-to-J": "DERIV-tpd",
    "CHAIN-udd-to-Jd": "DERIV-tpd",
}
OLD_TOKENS = tuple(f"DERIV-{m}" for m in METHODS)

REGISTER_REMOVE = OLD_TOKENS
REGISTER_ADD = {
    "id": "PRED-willow-j",
    "kind": "dangling-derived-chain",
    "issue": ISSUE_URL,
    "paths": ["PRED-willow-j -> REF-method-tpd (empty prediction_chain)"],
    "resolution": (
        "stays registered until REF-method-tpd is pinned (a reference named from the "
        "citing text) and its status is not untested, AND issue #857 makes REF terminal "
        "for such records; issue #857 alone never clears it (fail-closed rule: terminal "
        "only for pinned, non-untested records)"
    ),
    "added": "2026-12-02",
    "added_by": "qbp-implementor",
}

# The 11 anchors, verbatim from the verified stage-1 proposal (scratchpad
# proposal_records.json) with the 2026-12-02 corrections: notes state the reference was
# checked against Crossref metadata only; ie/screening/tpd/teff/lambda state the id was
# INTERPRETED from the citing anchors' text and quote it verbatim; of those, tpd/teff/lambda
# have measured_source 'unpinned (interpretation only; see citing text)' because the quoted
# text names nothing the candidate paper contains (qbp-oppenheimer, QBP#656 point 5);
# last_tested_at dropped.
NEW_ANCHORS = json.loads(r"""
[
    {
        "id": "REF-method-rge",
        "name": "Renormalization-group running of gauge couplings (external standard method)",
        "tier": 3,
        "provenance": "T",
        "provenance_kind": "theory-external",
        "status": "coherent",
        "description": "Renormalization-group (beta-function) running of the SM gauge couplings alpha_s and sin^2(theta_W) between the QBP matching scale and M_Z, with threshold corrections. Standard external method, cited by the QBP ledger for the gauge-coupling chains (MEAS-sin2tw, MEAS-alphas); it is NOT a QBP derivation and carries no value, error or degree of freedom.",
        "measured_source": "Machacek, M. E. & Vaughn, M. T., 'Two-loop renormalization group equations in a general quantum field theory: I. Wave function renormalization', Nucl. Phys. B 222, 83-103 (1983), doi:10.1016/0550-3213(83)90610-7",
        "prediction_chain": [],
        "notes": "Cited by MEAS-sin2tw and MEAS-alphas (description: 'from eigenvalue ratio and RGE running'). Cited for 1- and 2-loop running of gauge couplings; loop order not stated in the ledger text. Reference checked against Crossref metadata only (title, authors, journal, volume, pages, year); full text not read, so that a given formula appears in the paper is not checked."
    },
    {
        "id": "REF-method-slater",
        "name": "Slater's rules for effective nuclear charge (external standard method)",
        "tier": 3,
        "provenance": "T",
        "provenance_kind": "theory-external",
        "status": "coherent",
        "description": "Slater's semi-empirical shielding rules (fitted to atomic data) giving screening constants and Z_eff for atomic orbitals. Empirical (semi-empirical) standard method, cited by the QBP ledger for the Materia-era condensed-matter / atomic chains; it is NOT a QBP derivation and carries no value, error or degree of freedom.",
        "measured_source": "Slater, J. C., 'Atomic Shielding Constants', Phys. Rev. 36, 57-64 (1930), doi:10.1103/PhysRev.36.57",
        "prediction_chain": [],
        "notes": "Cited by MEAS-udd, MEAS-delta, MEAS-tolfac, FLAG-postd-IE. The ledger records a corrected sigma_3d = 1.30 (FLAG-postd-IE), i.e. a modification of the 1930 rules; the modification is QBP-side text, not part of this reference. Reference checked against Crossref metadata only (title, authors, journal, volume, pages, year); full text not read, so that a given formula appears in the paper is not checked."
    },
    {
        "id": "REF-method-ie",
        "name": "Ionisation energy from effective nuclear charge (external standard method)",
        "tier": 3,
        "provenance": "T",
        "provenance_kind": "theory-external",
        "status": "coherent",
        "description": "Hydrogen-like estimate of atomic ionisation energy from Z_eff and effective principal quantum number n*, as in the Slater scheme. Standard external method, cited by the QBP ledger for the Materia-era condensed-matter / atomic chains; it is NOT a QBP derivation and carries no value, error or degree of freedom.",
        "measured_source": "Slater, J. C., 'Atomic Shielding Constants', Phys. Rev. 36, 57-64 (1930), doi:10.1103/PhysRev.36.57 (energy formula with n*, same paper as REF-method-slater)",
        "prediction_chain": [],
        "notes": "The id was INTERPRETED from the citing anchors' text. Quoted: CHAIN-alpha-to-udd name 'alpha_em -> Slater screening -> Z_eff -> IE -> U_dd' (chains[]); MEAS-udd and MEAS-delta (prediction_chain) cite DERIV-ie directly after DERIV-slater. The quoted chain ties IE to Slater's Z_eff, so the Slater 1930 reference is kept (it gives the energy in terms of Z_eff and n*). Shares its reference with REF-method-slater; consider merging the two. Reference checked against Crossref metadata only (title, authors, journal, volume, pages, year); full text not read, so that a given formula appears in the paper is not checked."
    },
    {
        "id": "REF-method-screening",
        "name": "Local dielectric screening, Clausius-Mossotti (external standard method)",
        "tier": 3,
        "provenance": "T",
        "provenance_kind": "theory-external",
        "status": "coherent",
        "description": "Clausius-Mossotti local-field relation used to screen the on-site Coulomb repulsion by the surrounding polarisable oxygen ions. Standard external method, cited by the QBP ledger for the Materia-era condensed-matter / atomic chains; it is NOT a QBP derivation and carries no value, error or degree of freedom.",
        "measured_source": "Jackson, J. D., Classical Electrodynamics, 3rd ed. (Wiley, 1999), ISBN 9780471309321 (Clausius-Mossotti relation; chapter/section NOT verified)",
        "prediction_chain": [],
        "notes": "The id was INTERPRETED from the citing anchors' text. Quoted: MEAS-udd description 'U_dd from IE difference + local O screening (Clausius-Mossotti).' The text names Clausius-Mossotti, so the interpretation is dielectric (Clausius-Mossotti) screening, not Slater screening (that is REF-method-slater); the Jackson reference is kept for that relation. Reference checked at book title/publisher level only (Open Library, ISBN); the chapter/section is NOT verified."
    },
    {
        "id": "REF-method-electronegativity",
        "name": "Mulliken electronegativity (external standard method)",
        "tier": 3,
        "provenance": "T",
        "provenance_kind": "theory-external",
        "status": "coherent",
        "description": "Mulliken electronegativity scale, built from measured ionization potentials and electron affinities, chi = (IE + EA)/2, used for the charge-transfer gap estimate. Empirical (semi-empirical) standard method, cited by the QBP ledger for the Materia-era condensed-matter / atomic chains; it is NOT a QBP derivation and carries no value, error or degree of freedom.",
        "measured_source": "Mulliken, R. S., 'A New Electroaffinity Scale; Together with Data on Valence States and on Valence Ionization Potentials and Electron Affinities', J. Chem. Phys. 2, 782-793 (1934), doi:10.1063/1.1749394",
        "prediction_chain": [],
        "notes": "Cited by MEAS-delta ('Delta from Mulliken electronegativity / sqrt(z) for coordination'). The sqrt(z) coordination factor is QBP-side text, not in the reference. Reference checked against Crossref metadata only (title, authors, journal, volume, pages, year); full text not read, so that a given formula appears in the paper is not checked."
    },
    {
        "id": "REF-method-tpd",
        "name": "Hopping integral t_pd (external standard model parameter, reference unpinned)",
        "tier": 3,
        "provenance": "T",
        "provenance_kind": "theory-external",
        "status": "untested",
        "description": "The hopping amplitude t_pd named in the ledger chain U_dd + Delta + t_pd -> t_eff -> J. Standard external method, cited by the QBP ledger for the Materia-era condensed-matter / atomic chains; it is NOT a QBP derivation and carries no value, error or degree of freedom.",
        "measured_source": "unpinned (interpretation only; see citing text)",
        "prediction_chain": [],
        "notes": "The id was INTERPRETED from the citing anchors' text and is left unpinned. Quoted: CHAIN-udd-to-J name 'U_dd + Delta + t_pd -> t_eff -> J (superexchange)'; CHAIN-udd-to-J notes 'Either t_pd correction is wrong or perturbative formula breaks down.'; CHAIN-udd-to-Jd name 'U_dd + Delta + t_pd -> GL parameters -> Jd'. The text gives only the symbol t_pd, and names neither a model nor how it is computed, so no paper (e.g. Emery, Phys. Rev. Lett. 58, 2794, 1987, the three-band model) is pinned."
    },
    {
        "id": "REF-method-teff",
        "name": "Effective hopping t_eff for superexchange (external standard method, reference unpinned)",
        "tier": 3,
        "provenance": "T",
        "provenance_kind": "theory-external",
        "status": "untested",
        "description": "The effective hopping t_eff entering the superexchange J = 4 t_eff^2 / U, as named in FLAG-J. Standard external method, cited by the QBP ledger for the Materia-era condensed-matter / atomic chains; it is NOT a QBP derivation and carries no value, error or degree of freedom.",
        "measured_source": "unpinned (interpretation only; see citing text)",
        "prediction_chain": [],
        "notes": "The id was INTERPRETED from the citing anchors' text and is left unpinned. Quoted: FLAG-J description 'J from superexchange 4t_eff^2/U. 4th-order perturbation theory may be insufficient.'; FLAG-xi description 'xi from hbar*v_F/(pi*Delta). Uses t_eff which is off.'; CHAIN-udd-to-J name 'U_dd + Delta + t_pd -> t_eff -> J (superexchange)'. The text uses t_eff in a 4th-order superexchange formula and does not name the Zhang-Rice singlet reduction (Phys. Rev. B 37, 3759, 1988), so that paper is not pinned."
    },
    {
        "id": "REF-method-lambda",
        "name": "Penetration depth lambda in Ginzburg-Landau theory (external standard method, reference unpinned)",
        "tier": 3,
        "provenance": "T",
        "provenance_kind": "theory-external",
        "status": "untested",
        "description": "The superconducting penetration depth lambda used as an input to the Ginzburg-Landau depairing current, as named in MEAS-jd. Standard external method, cited by the QBP ledger for the Materia-era condensed-matter / atomic chains; it is NOT a QBP derivation and carries no value, error or degree of freedom.",
        "measured_source": "unpinned (interpretation only; see citing text)",
        "prediction_chain": [],
        "notes": "The id was INTERPRETED from the citing anchors' text and is left unpinned. Quoted: MEAS-jd description 'Jd from GL theory using Phi_0, lambda, xi. Error cancellation in GL formula.'; CHAIN-udd-to-Jd name 'U_dd + Delta + t_pd -> GL parameters -> Jd'. The text names GL theory and the symbol lambda only, not the London equations or how lambda was obtained, so London & London (Proc. R. Soc. A 149, 71, 1935) is not pinned."
    },
    {
        "id": "REF-method-xi",
        "name": "BCS coherence length (external standard method)",
        "tier": 3,
        "provenance": "T",
        "provenance_kind": "theory-external",
        "status": "coherent",
        "description": "BCS superconducting coherence length xi = hbar v_F / (pi Delta), an input to the Ginzburg-Landau depairing current and to Hc2. Standard external method, cited by the QBP ledger for the Materia-era condensed-matter / atomic chains; it is NOT a QBP derivation and carries no value, error or degree of freedom.",
        "measured_source": "Bardeen, J., Cooper, L. N. & Schrieffer, J. R., 'Theory of Superconductivity', Phys. Rev. 108, 1175-1204 (1957), doi:10.1103/PhysRev.108.1175",
        "prediction_chain": [],
        "notes": "Formula xi = hbar*v_F/(pi*Delta) quoted in FLAG-xi matches the BCS zero-temperature coherence length; used also by MEAS-jd. Reference checked against Crossref metadata only (title, authors, journal, volume, pages, year); full text not read, so that a given formula appears in the paper is not checked."
    },
    {
        "id": "REF-method-ionic-radii",
        "name": "Shannon effective ionic radii (external standard data set)",
        "tier": 3,
        "provenance": "T",
        "provenance_kind": "theory-external",
        "status": "coherent",
        "description": "Shannon's empirical compilation of effective ionic radii (from crystal structures) by oxidation state and coordination number, used as input to the tolerance factor. Empirical (semi-empirical) standard method, cited by the QBP ledger for the Materia-era condensed-matter / atomic chains; it is NOT a QBP derivation and carries no value, error or degree of freedom.",
        "measured_source": "Shannon, R. D., 'Revised effective ionic radii and systematic studies of interatomic distances in halides and chalcogenides', Acta Cryst. A32, 751-767 (1976), doi:10.1107/S0567739476001551",
        "prediction_chain": [],
        "notes": "Cited by MEAS-tolfac only. Ledger does not say the Shannon table specifically; it is the standard set. Reference checked against Crossref metadata only (title, authors, journal, volume, pages, year); full text not read, so that a given formula appears in the paper is not checked."
    },
    {
        "id": "REF-method-tolerance",
        "name": "Goldschmidt tolerance factor (external standard method)",
        "tier": 3,
        "provenance": "T",
        "provenance_kind": "theory-external",
        "status": "coherent",
        "description": "Goldschmidt tolerance factor, an empirical stability criterion, t = (r_A + r_O) / (sqrt(2)(r_B + r_O)) for perovskite-type structural stability. Empirical (semi-empirical) standard method, cited by the QBP ledger for the Materia-era condensed-matter / atomic chains; it is NOT a QBP derivation and carries no value, error or degree of freedom.",
        "measured_source": "Goldschmidt, V. M., 'Die Gesetze der Krystallochemie', Naturwissenschaften 14, 477-485 (1926), doi:10.1007/BF01507527",
        "prediction_chain": [],
        "notes": "MEAS-tolfac description: 'Goldschmidt tolerance factor + ionic radius window'. Reference checked against Crossref metadata only (title, authors, journal, volume, pages, year); full text not read, so that a given formula appears in the paper is not checked."
    }
]
""")


def _swap(chain):
    return [("REF-method-" + c[6:]) if c in OLD_TOKENS else c for c in chain]


NEW_CHAINS = {o: _swap(c) for o, c in OWNERS.items()}
NEW_CHAINS_STR = NEW_CHAINS
IDS = tuple(NEW_IDS) + tuple(OWNERS)  # anchors declared (chains[] counted separately)
TOUCHED = tuple(sorted(IDS + tuple(CHAINS)))


def _tokens_in(obj):
    """All DERIV-<m> tokens (exact string values) found anywhere under obj."""
    out = []
    if isinstance(obj, str):
        if obj in OLD_TOKENS:
            out.append(obj)
    elif isinstance(obj, list):
        for x in obj:
            out += _tokens_in(x)
    elif isinstance(obj, dict):
        for x in obj.values():
            out += _tokens_in(x)
    return out


def apply_ledger(ed) -> None:
    anchors = {a["id"]: a for a in ed.ledger["anchors"]}
    allids = {
        r["id"]
        for k, v in ed.ledger.items()
        if isinstance(v, list)
        for r in v
        if isinstance(r, dict) and "id" in r
    }
    present = [i for i in NEW_IDS if i in allids]
    if present:
        raise SystemExit(
            f"ledger is not in the pre-edit state (stale or already edited): "
            f"{present} already exist"
        )
    for oid, old in OWNERS.items():
        if oid not in anchors:
            raise SystemExit(f"{oid}: not in the ledger (stale)")
        if anchors[oid].get("prediction_chain") != old:
            raise SystemExit(
                f"{oid}: ledger is not in the pre-edit state (stale or already edited): "
                f"prediction_chain {anchors[oid].get('prediction_chain')!r}, expected {old!r}"
            )
    for cid, old_wl in CHAINS.items():
        c = ed.record("chains", cid)
        if c.get("weakest_link_id") != old_wl:
            raise SystemExit(
                f"{cid}: ledger is not in the pre-edit state (stale or already edited): "
                f"weakest_link_id {c.get('weakest_link_id')!r}, expected {old_wl!r}"
            )
        c["weakest_link_id"] = "REF-method-" + old_wl[6:]
    for oid in OWNERS:
        ed.record("anchors", oid)["prediction_chain"] = list(NEW_CHAINS[oid])
    for rec in NEW_ANCHORS:
        ed.append("anchors", json.loads(json.dumps(rec)))
    # no other citation of an old id may remain anywhere in the ledger
    left = _tokens_in({k: v for k, v in ed.ledger.items() if isinstance(v, list)})
    if left:
        raise SystemExit(
            f"unexpected remaining DERIV-<method> citations (not in the declared set): "
            f"{sorted(set(left))}"
        )


def edit_register(path: Path, dry_run: bool) -> int:
    """Remove the 11 unresolved-id entries and add the PRED-willow-j entry; nothing else."""
    raw = path.read_text(encoding="utf-8")
    reg = json.loads(raw)
    canon = json.dumps(reg, ensure_ascii=False, indent=2) + "\n"
    if canon != raw:
        raise SystemExit(f"{path} is not in canonical form (indent=2); refusing")
    have = [e["id"] for e in reg["chain_debt"]]
    absent = [i for i in REGISTER_REMOVE if i not in have]
    if absent:
        raise SystemExit(
            f"register is not in the pre-edit state (stale or already edited): "
            f"chain_debt lacks {absent}"
        )
    if REGISTER_ADD["id"] in have:
        raise SystemExit(
            "register is not in the pre-edit state (stale or already edited): "
            f"{REGISTER_ADD['id']} already present"
        )
    bad = [
        e["id"]
        for e in reg["chain_debt"]
        if e["id"] in REGISTER_REMOVE and e["kind"] != "unresolved-id"
    ]
    if bad:
        raise SystemExit(f"register: {bad} are not unresolved-id entries (stale)")
    kept = [e for e in reg["chain_debt"] if e["id"] not in set(REGISTER_REMOVE)]
    new = dict(reg)
    new["chain_debt"] = kept + [dict(REGISTER_ADD)]
    out = json.dumps(new, ensure_ascii=False, indent=2) + "\n"
    chk = json.loads(out)
    if {k: v for k, v in chk.items() if k != "chain_debt"} != {
        k: v for k, v in reg.items() if k != "chain_debt"
    } or list(chk) != list(reg):
        raise SystemExit("register confinement: a key other than chain_debt changed")
    if chk["chain_debt"][:-1] != kept or len(kept) != len(have) - len(REGISTER_REMOVE):
        raise SystemExit("register confinement: surviving entries changed")
    if not dry_run:
        path.write_text(out, encoding="utf-8")
    return len(chk["chain_debt"])


NOTE = (
    "QBP#656 section A (qbp-oppenheimer ruling: external methods become REF-method-* "
    "anchors). 11 new anchors REF-method-{rge,slater,ie,screening,electronegativity,tpd,"
    "teff,lambda,xi,ionic-radii,tolerance}: provenance T, provenance_kind theory-external, "
    "status coherent (untested for the unpinned tpd, teff, lambda), tier 3, no value/error fields, one external reference each (checked "
    "against Crossref metadata only; Jackson against Open Library at book level, chapter not "
    "verified). The ids ie, screening, tpd, teff, lambda were INTERPRETED from the citing "
    "anchors' text, which each record quotes; ie and screening keep their reference, tpd, "
    "teff and lambda are unpinned (measured_source 'unpinned (interpretation only; see "
    "citing text)') because the quoted text names nothing the candidate paper contains. 10 "
    "owner anchors re-pointed DERIV-<m> -> REF-method-<m> in prediction_chain (MEAS-sin2tw, "
    "MEAS-alphas, MEAS-udd, MEAS-delta, MEAS-jd, MEAS-tolfac, FLAG-J, FLAG-xi, "
    "FLAG-postd-IE, PRED-willow-j) and 4 chains[] weakest_link_id re-pointed "
    "(CHAIN-alpha-to-udd, CHAIN-alpha-to-tolerance, CHAIN-udd-to-J, CHAIN-udd-to-Jd). "
    "Register: 11 unresolved-id entries removed, 1 dangling-derived-chain entry added "
    "(PRED-willow-j; stays until REF-method-tpd is pinned and not untested AND #857 makes REF terminal for such records). Encoding: qbp-implementor writer "
    "lane."
)


def main(argv=None) -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--dry-run", action="store_true")
    ap.add_argument("--pr", type=int, default=DEFAULT_PR)
    ap.add_argument("--ledger", default=str(LEDGER))
    ap.add_argument("--register", default=str(REGISTER))
    args = ap.parse_args(argv)

    edit_register(Path(args.register), dry_run=True)  # stale register refuses first
    with ledger_edit(args.ledger, dry_run=args.dry_run) as ed:
        apply_ledger(ed)
    total = edit_register(Path(args.register), dry_run=args.dry_run)
    path = write_fragment(
        issue=FRAGMENT_ISSUE,
        slug=FRAGMENT_SLUG,
        pr=args.pr,
        encoder="scripts/encode_656a_ref_methods.py",
        note=NOTE,
        touched_ids=list(TOUCHED),
        changes_dir=Path(args.ledger).resolve().parent / "changes.d",
        dry_run=args.dry_run,
    )
    print(
        f"{'DRY ' if args.dry_run else ''}#656 A: {len(NEW_IDS)} anchors added, "
        f"{len(OWNERS)} owners + {len(CHAINS)} chains re-pointed, chain_debt -> {total}; "
        f"fragment {path}"
    )


if __name__ == "__main__":
    main()
