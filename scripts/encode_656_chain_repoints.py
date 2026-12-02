#!/usr/bin/env python3
"""QBP#656 section B, part 1 — populate / re-point the `prediction_chain` of 10 owner anchors.

Confined-writer edit of the CTH ledger
`archive/cth-inventory/confluent-trust-inventory-v5_3.v0.3.json` (only `prediction_chain`
of the declared owners changes; anything else is a ConfinementError) plus the matching
shrink-only removals from `chain_debt` in `docs/cth/root-audit-register.json`.

Rows (qbp-oppenheimer's 2026-12-01 section B dispositions, verified mapping in the
stage-1 proposal): 1-2 PROOF-3gen (populate), 3-6 DERIV-born (populate), 9-10
PROOF-fano -> PROOF-fano-genesis, 11-12 PROOF-fano -> PROOF-cd-algebra-finrank-2n
(replace). Rows 7 and 8 and the #683 text edits are NOT here yet: ROWS is a table, so
adding them later is a data change.

Register: the 10 owners plus the two cascade entries (PRED-tov-mass-at-bump-peak,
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
FRAGMENT_SLUG = "chain-repoints-part1"
DEFAULT_PR = 863  # placeholder, corrected by the caller

# row -> (owner anchor id, OLD prediction_chain, NEW prediction_chain)
ROWS = {
    1: ("PRED-conformal-sound-speed-1-over-3", [], ["PROOF-3gen"]),
    2: ("PRED-magnetar-energy-fraction-1-over-3", [], ["PROOF-3gen"]),
    3: ("DERIV-sterngerlach-qbp", [], ["DERIV-born"]),
    4: ("DERIV-angle-dependent-qbp", [], ["DERIV-born"]),
    5: ("DERIV-general3d-qbp", [], ["DERIV-born"]),
    6: ("DERIV-measurement-ansatz-basic", [], ["DERIV-born"]),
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
IDS = tuple(o for o, _, _ in ROWS.values())
REGISTER_REMOVE = IDS + CASCADE

NOTE = (
    "QBP#656 section B part 1 (qbp-oppenheimer rulings 2026-12-01): prediction_chain of "
    "10 owner anchors populated (PROOF-3gen x2, DERIV-born x4) or re-pointed off the "
    "superseded PROOF-fano (-> PROOF-fano-genesis x2, PROOF-cd-algebra-finrank-2n x2). "
    "12 chain_debt register entries removed (the 10 owners plus the cascade "
    "PRED-tov-mass-at-bump-peak and INSIGHT-eos-integration-shifts-tov-by-30pct). "
    "Rows for DERIV-crystallisation-spectral-moments and INSIGHT-locale-condensed-chain "
    "are deferred. Encoding: qbp-implementor writer lane; mapping/theory by qbp-oppenheimer."
)


def apply_ledger(ed) -> None:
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
    new = dict(reg)
    new["chain_debt"] = kept
    out = json.dumps(new, ensure_ascii=False, indent=2) + "\n"
    # confinement: only chain_debt differs, and only by removals (order preserved)
    chk = json.loads(out)
    if {k: v for k, v in chk.items() if k != "chain_debt"} != {
        k: v for k, v in reg.items() if k != "chain_debt"
    } or list(chk) != list(reg):
        raise SystemExit("register confinement: a key other than chain_debt changed")
    if [e for e in reg["chain_debt"] if e["id"] not in set(REGISTER_REMOVE)] != kept:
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
        touched_ids=sorted(IDS),
        changes_dir=Path(args.ledger).resolve().parent / "changes.d",
        dry_run=args.dry_run,
    )
    print(
        f"{'DRY ' if args.dry_run else ''}#656 part 1: {len(IDS)} anchors, "
        f"chain_debt -> {left}; fragment {path}"
    )


if __name__ == "__main__":
    main()
