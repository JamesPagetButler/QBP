#!/usr/bin/env python3
"""QBP#656 section B, part 1 — populate / re-point the `prediction_chain` of 12 owner anchors
(and mint one REF anchor).

Confined-writer edit of the CTH ledger
`archive/cth-inventory/confluent-trust-inventory-v5_3.v0.3.json` (only `prediction_chain`
of the declared owners changes; anything else is a ConfinementError) plus the matching
shrink-only removals from `chain_debt` in `docs/cth/root-audit-register.json`.

Rows (qbp-oppenheimer's 2026-12-01 section B dispositions and 2026-12-02 answers,
QBP#656 issuecomment-7353162020): 1-2 PROOF-3gen (populate), 3-6 DERIV-born (populate),
7 PROOF-spectral-action-moment-scaling + the new REF-spectral-action-principle
(populate; the REF names the external model, oppenheimer Q2), 8 INSIGHT-locale-condensed-chain
(replace the CONJ, plus one notes line), 9-10 PROOF-fano -> PROOF-fano-genesis, 11-12
PROOF-fano -> PROOF-cd-algebra-finrank-2n (replace). TEXT_EDITS holds the #683 AC3 / AC7 /
AC10 string edits and the row-8 notes line; every old substring must occur exactly once.

Register: the 11 owners that now end on a terminator (row 7 stays: it is dangling at the
non-terminal REF until #857) plus the two cascade entries (PRED-tov-mass-at-bump-peak,
INSIGHT-eos-integration-shifts-tov-by-30pct), which the audit demands removed once the
sound-speed re-point lands. Everything else in the file stays byte-identical.

Fail closed: each owner's stored chain must equal OLD, every NEW id must exist in the
ledger (anchors or derived_principles), and every register id to remove must be present,
so a stale or already-edited tree is refused (a re-run is a refusal).

version/changelog/last_updated are frozen (QBP#817): ONE fragment under changes.d/.

Usage: python3 scripts/encode_656_chain_repoints.py [--dry-run] [--pr N]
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
FRAGMENT_SLUG = "chain-repoints"
DEFAULT_PR = 865

# row -> (owner anchor id, OLD prediction_chain, NEW prediction_chain)
ROWS = {
    1: ("PRED-conformal-sound-speed-1-over-3", [], ["PROOF-3gen"]),
    2: ("PRED-magnetar-energy-fraction-1-over-3", [], ["PROOF-3gen"]),
    3: ("DERIV-sterngerlach-qbp", [], ["DERIV-born"]),
    4: ("DERIV-angle-dependent-qbp", [], ["DERIV-born"]),
    5: ("DERIV-general3d-qbp", [], ["DERIV-born"]),
    6: ("DERIV-measurement-ansatz-basic", [], ["DERIV-born"]),
    7: (
        "DERIV-crystallisation-spectral-moments",
        [],
        ["PROOF-spectral-action-moment-scaling", "REF-spectral-action-principle"],
    ),
    8: (
        "INSIGHT-locale-condensed-chain",
        ["CONJ-condensed-math-for-transition-state"],
        ["PROOF-spatial-first-link-condensed-locale"],
    ),
    9: (
        "PRED-cosmic-birefringence",
        ["PROOF-g2", "PROOF-fano", "PROOF-3gen"],
        ["PROOF-g2", "PROOF-fano-genesis", "PROOF-3gen"],
    ),
    10: (
        "PRED-a0-saturating-Fmax-7",
        ["PRED-a0-redshift-linear", "DERIV-sedenion", "PROOF-fano"],
        ["PRED-a0-redshift-linear", "DERIV-sedenion", "PROOF-fano-genesis"],
    ),
    11: (
        "PROOF-iron-56-double-octet",
        ["PROOF-alpha-particle-quaternion", "PROOF-fano"],
        ["PROOF-alpha-particle-quaternion", "PROOF-cd-algebra-finrank-2n"],
    ),
    12: (
        "PROOF-silicon-28-fano-ladder",
        ["PROOF-alpha-particle-quaternion", "PROOF-fano"],
        ["PROOF-alpha-particle-quaternion", "PROOF-cd-algebra-finrank-2n"],
    ),
}
CASCADE = (
    "PRED-tov-mass-at-bump-peak",
    "INSIGHT-eos-integration-shifts-tov-by-30pct",
)

# --- text edits: (anchor id, field path, old substring, new substring) ----------------
_A3_OLD = "qbp-oppenheimer, 2026-09-24;"
_A3_NEW = "qbp-oppenheimer, build run 2026-09-24 (America/New_York); verified_at is the UTC date;"
AC3_IDS = (
    "PROOF-in-flight-first-order-data-constrains-at-most-one-direction",
    "PROOF-level-set-invariants-rule-blind",
    "PROOF-rule-gram-invariants-ode",
    "PROOF-rule-descent-straight-ray",
    "PROOF-ell-coefficient-monotone-along-rule",
    "PROOF-quench-endpoint-closed-form-conditional",
)
NOTES_TAIL = "AC1-hosting clause (c), #639.]"
NOTES_LINE = (
    "\n\nOpen dependency (not ground): CONJ-condensed-math-for-transition-state, "
    "the pointless/transition case."
)
TEXT_EDITS = [
    ("INSIGHT-locale-condensed-chain", ("notes",), NOTES_TAIL, NOTES_TAIL + NOTES_LINE),
    *[(i, ("verification", "verifier"), _A3_OLD, _A3_NEW) for i in AC3_IDS],
    (
        "PROOF-42zd",
        ("name",),
        "Exactly 42 basis-sum zero divisors in sedenions",
        "Exactly 42 zero-divisor pairs among the 1176 unordered pairs of cross-copy basis sums",
    ),
    (
        "PROOF-42zd",
        ("description",),
        "Exhaustive enumeration of all 14,400 basis-sum pairs. 42 have product norm = 0.",
        "Exhaustive enumeration of all 1176 unordered pairs (49 sums e_i+e_j, "
        "i\u22081..7, j\u22089..15). 42 of these have product norm = 0.",
    ),
    (
        "PROOF-42zd",
        ("description",),
        "folded here as companions rather than a separate anchor.",
        "folded here as companions rather than a separate anchor. Not a contradiction: "
        "the Breakdown.lean companion's \"42 planes\" and the #682 anchors' 84 signed "
        "basis-sum elements are other objects with the same count 42.",
    ),
    (
        "FLAG-rule-flow-open",
        ("description",),
        "No Lean statement of the flow exists (Hosting.lean states that `potential` is a "
        "function, not a gradient field), no normed structure is placed on CDAlg, and no "
        "omega-limit map is defined.",
        "Lean states results conditional on a given descent curve "
        "(PROOF-rule-descent-straight-ray, PROOF-rule-descent-avoids-zero-divisors), but "
        "not existence or uniqueness of the flow; no normed structure is placed on CDAlg, "
        "and no omega-limit map is defined.",
    ),
    (
        "FLAG-rule-flow-open",
        ("description",),
        "AXIOM-1's kill (question 1) fires only on such a proven flow whose omega-limit "
        "map is non-injective on positive measure; its own text records that first-order "
        "semiflows are injective at finite time.",
        "AXIOM-1's kill (question 1) fires on a proven flow (existence of the flow is "
        "unproven) under which the initial states whose omega-limit set meets the "
        "zero-divisor locus have positive measure for the working ensemble (horn 1: N's "
        "normalised surface measure on StateSphere), or on a verified anchor asserting "
        "information loss from a stated process; its discharge is full-measure "
        "avoidance of the locus. The earlier omega-injectivity criterion is retired (#668).",
    ),
]
EXISTS_IDS = (
    "PROOF-rule-descent-straight-ray",
    "PROOF-rule-descent-avoids-zero-divisors",
)
TEXT_IDS = tuple(dict.fromkeys(t[0] for t in TEXT_EDITS))
IDS = tuple(dict.fromkeys([o for o, _, _ in ROWS.values()] + list(TEXT_IDS)))
OWNERS = tuple(o for o, _, _ in ROWS.values())
# Row 7's owner stays registered: its chain now ends on a REF, which is not yet a terminator
# (issue #857), so the audit still reports it dangling.
REGISTER_KEEP = ("DERIV-crystallisation-spectral-moments",)
ROW7 = "DERIV-crystallisation-spectral-moments"
# existing entry that stays: (field -> (old value, new value)); old values are pre-checked
REGISTER_REWRITE = {
    ROW7: {
        "paths": (
            [f"{ROW7} (empty chain)"],
            [
                f"{ROW7} -> REF-spectral-action-principle (REF not terminal until issue #857)"
            ],
        ),
        "resolution": (
            "supply the derivation chain to {root | PROOF | MEAS | experimental anchor} or KILL the claim",
            "chain now grounds on PROOF-spectral-action-moment-scaling and the external model "
            "REF-spectral-action-principle; stays registered until issue #857 makes REF "
            "terminal for pinned records whose status is not untested",
        ),
        "added_by": (
            "#654 D6 first run",
            "#654 D6 first run; path text updated by the QBP#656 section-B PR",
        ),
    }
}
REGISTER_REMOVE = tuple(o for o in OWNERS if o not in REGISTER_KEEP) + CASCADE

# anchors minted by this encoder (appended via ed.append; same shape as the REF-method-*
# records of QBP#656 section A)
NEW_ANCHORS = [
    {
        "id": "REF-spectral-action-principle",
        "name": "The spectral action principle (Chamseddine-Connes, external model)",
        "tier": 3,
        "provenance": "T",
        "provenance_kind": "theory-external",
        "status": "coherent",
        "description": (
            "The spectral action principle: the bosonic action of a noncommutative-geometry "
            "model is Tr f(D/Lambda) for the Dirac operator D of the spectral triple. An "
            "external standard model of the action, chosen by QBP for the crystallisation "
            "moment law; it is NOT a QBP derivation and carries no value, error or degree "
            "of freedom."
        ),
        "measured_source": (
            "Chamseddine, A. H. & Connes, A., 'The Spectral Action Principle', "
            "Commun. Math. Phys. 186, 731-750 (1997), doi:10.1007/s002200050126"
        ),
        "prediction_chain": [],
        "notes": (
            "Cited by DERIV-crystallisation-spectral-moments, whose moment law is true GIVEN "
            "this model. Reference checked against Crossref metadata only (title, authors, "
            "journal, volume, pages, year; DOI 10.1007/s002200050126); full text not read, "
            "so that a given statement appears in the paper is not checked."
        ),
    }
]

NOTE = (
    "QBP#656 section B part 1 + QBP#683 AC3/AC7/AC10 (qbp-oppenheimer rulings 2026-12-01 "
    "and 2026-12-02, QBP#656 issuecomment-7353162020). prediction_chain: 12 owners "
    "populated (PROOF-3gen x2, DERIV-born x4; DERIV-crystallisation-spectral-moments -> "
    "PROOF-spectral-action-moment-scaling + the new external-model record "
    "REF-spectral-action-principle, Chamseddine-Connes CMP 186, 731-750, DOI "
    "10.1007/s002200050126, checked against Crossref metadata only) or "
    "re-pointed (INSIGHT-locale-condensed-chain: CONJ replaced by "
    "PROOF-spatial-first-link-condensed-locale, plus one notes line recording the CONJ as an "
    "open dependency; PROOF-fano -> PROOF-fano-genesis x2, PROOF-cd-algebra-finrank-2n x2). "
    "13 chain_debt register entries removed (11 owners plus the cascade "
    "PRED-tov-mass-at-bump-peak and INSIGHT-eos-integration-shifts-tov-by-30pct); the row-7 "
    "owner stays registered, dangling at the REF until issue #857 makes REF terminal, and its "
    "paths / resolution / added_by text is refreshed to say so. Text "
    "edits: AC3 verifier date wording on 6 anchors (build run 2026-09-24 America/New_York; "
    "verified_at is the UTC date); AC7 PROOF-42zd name and description now state what "
    "countZeroDivisors counts (42 of 1176 unordered pairs); AC10 two stale sentences of "
    "FLAG-rule-flow-open. Encoding: qbp-implementor writer lane; rulings by qbp-oppenheimer."
)

NEW_IDS = tuple(a["id"] for a in NEW_ANCHORS)


def apply_ledger(ed) -> None:
    for rec in NEW_ANCHORS:
        if any(a["id"] == rec["id"] for a in ed.ledger["anchors"]):
            raise SystemExit(
                f"{rec['id']}: ledger is not in the pre-edit state (already minted)"
            )
        ed.append("anchors", json.loads(json.dumps(rec)))
    known = {
        rec["id"]
        for k in ("anchors", "derived_principles")
        for rec in ed.ledger.get(k, [])
    }
    for _row, (rid, old, new) in sorted(ROWS.items()):
        a = ed.record("anchors", rid)
        if a.get("prediction_chain") != old:
            raise SystemExit(
                f"{rid}: ledger is not in the pre-edit state (stale or already "
                f"edited): prediction_chain {a.get('prediction_chain')!r}, expected {old!r}"
            )
        missing = [t for t in new if t not in known]
        if missing:
            raise SystemExit(f"{rid}: new chain targets not in the ledger: {missing}")
        a["prediction_chain"] = list(new)
    for tid in EXISTS_IDS:
        if tid not in known:
            raise SystemExit(f"{tid}: cited in a text edit but not in the ledger")
    for rid, path, old_s, new_s in TEXT_EDITS:
        a = ed.record("anchors", rid)
        parent = a
        for k in path[:-1]:
            parent = parent[k]
        text = parent[path[-1]]
        if text.count(old_s) != 1:
            raise SystemExit(
                f"{rid}.{'.'.join(path)}: ledger is not in the pre-edit state (stale or "
                f"already edited): expected substring occurs {text.count(old_s)} times"
            )
        if path == ("notes",) and not text.endswith(old_s):
            raise SystemExit(f"{rid}.notes: tail not at the end (stale)")
        parent[path[-1]] = text.replace(old_s, new_s)


def edit_register(path: Path, dry_run: bool) -> int:
    """Remove exactly REGISTER_REMOVE from chain_debt; refuse if anything else would move."""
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
    kept = [e for e in reg["chain_debt"] if e["id"] not in set(REGISTER_REMOVE)]
    if len(kept) != len(have) - len(REGISTER_REMOVE):
        raise SystemExit("register confinement: unexpected removal count")
    for e in kept:
        for field, (old_v, new_v) in REGISTER_REWRITE.get(e["id"], {}).items():
            if e.get(field) != old_v:
                raise SystemExit(
                    f"register {e['id']}.{field}: not in the pre-edit state (stale or "
                    f"already edited): {e.get(field)!r}"
                )
    missing_rw = [i for i in REGISTER_REWRITE if i not in {e["id"] for e in kept}]
    if missing_rw:
        raise SystemExit(f"register is not in the pre-edit state: lacks {missing_rw}")
    kept = [
        {**e, **{f: v[1] for f, v in REGISTER_REWRITE.get(e["id"], {}).items()}}
        for e in kept
    ]
    new = dict(reg)
    new["chain_debt"] = kept
    out = json.dumps(new, ensure_ascii=False, indent=2) + "\n"
    # confinement: only chain_debt differs, and only by removals plus REGISTER_REWRITE (order preserved)
    chk = json.loads(out)
    if {k: v for k, v in chk.items() if k != "chain_debt"} != {
        k: v for k, v in reg.items() if k != "chain_debt"
    } or list(chk) != list(reg):
        raise SystemExit("register confinement: a key other than chain_debt changed")
    orig = [e for e in reg["chain_debt"] if e["id"] not in set(REGISTER_REMOVE)]
    if [e["id"] for e in orig] != [e["id"] for e in kept] or any(
        o != k for o, k in zip(orig, kept) if o["id"] not in REGISTER_REWRITE
    ):
        raise SystemExit("register confinement: surviving entries changed")
    if not dry_run:
        path.write_text(out, encoding="utf-8")
    return len(kept)


def main(argv=None) -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--dry-run", action="store_true")
    ap.add_argument("--pr", type=int, default=DEFAULT_PR)
    ap.add_argument("--ledger", default=str(LEDGER))
    ap.add_argument("--register", default=str(REGISTER))
    args = ap.parse_args(argv)

    # register pre-check first so a stale register refuses before any write
    edit_register(Path(args.register), dry_run=True)
    with ledger_edit(args.ledger, dry_run=args.dry_run) as ed:
        apply_ledger(ed)
    left = edit_register(Path(args.register), dry_run=args.dry_run)
    path = write_fragment(
        issue=FRAGMENT_ISSUE,
        slug=FRAGMENT_SLUG,
        pr=args.pr,
        encoder="scripts/encode_656_chain_repoints.py",
        note=NOTE,
        touched_ids=sorted(IDS + NEW_IDS),
        changes_dir=Path(args.ledger).resolve().parent / "changes.d",
        dry_run=args.dry_run,
    )
    print(
        f"{'DRY ' if args.dry_run else ''}#656 part 1: {len(IDS)} edited + {len(NEW_IDS)} minted anchors, "
        f"chain_debt -> {left}; fragment {path}"
    )


if __name__ == "__main__":
    main()
