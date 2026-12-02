#!/usr/bin/env python3
"""QBP#479 AC1 + AC3 — write the ruled FORCED/SELECTED/UNDECIDED `alignment` tags.

The judgement is already done and merged. PR #769 (`c06d7c5`) holds the per-anchor
own tags in `analysis/479-forced-selected-tagging-proposal.md` Appendix A (ledger
6.19.0), and cth-implementor ruled the schema shape (PR #769 issuecomment-6390858103,
Q1-Q9; doc v0.3 §6). This script is the ledger write only. It decides nothing.

What it writes, on each target anchor, is exactly the §6 object:

    "alignment": {
      "tag":             own tag (Q4: the record's OWN basis; never an inherited tag)
      "basis_kind":      required companion of tag (Q9)
      "free_parameters": the record's OWN free parameters; [] when FORCED. Where
                         the lister reads none for a SELECTED record, the imposed
                         targets the record itself names (OWN_PARAMS_FROM_TEXT)
      "convention":      the Q9 model/scheme caveat only, a verbatim quote of the
                         record (CONVENTION_CAVEATS); null otherwise. The citation
                         is NOT copied: it stays single-sourced in measured_source
      "basis":           "<rule>: <reason>", the rule and record field the tag rests on
      "ruled_by":        null (no UNDECIDED row has been ruled off UNDECIDED)
    }

Not written (Q4/Q6): the effective tag and the free-choice count. Both are derived
by `scripts/list_numeric_anchors.py --effective` / `--summary`, never stored.

AC3 ("G₂-trivial: zero independent evidential weight." on every SELECTED anchor):
per Q5 the sentence lives in the schema `description` of the SELECTED enum value
(`docs/cth/inventory.schema.v0.3.json`, `$defs/Alignment`, schema 0.3.9), not in 28
records. This script checks that the sentence is there and refuses otherwise.

Where the values come from, and the three-way check. Every value is computed by
`list_numeric_anchors.classify_all` on the CURRENT ledger, and must agree with the
proposal's Appendix A row (own tag, basis, rule) for that anchor. Any disagreement
refuses with nothing written. The targets are Appendix A's anchors minus HELD (the
anchors whose record or tag inputs changed since ledger 6.19.0; none today), plus
ADDITIONS: numeric anchors that are not in Appendix A, each tagged only on a
recorded ruling and only if the lister still gives exactly the ruled classification.

One ruled tag change (RULED_RETAGS, PR #863 issuecomment-7356630321): REF-efimov-
pollack-2009 FORCED -> SELECTED / candidate-scan, with `ruled_by` set to that
ruling and `basis` quoting the record text it rests on. It is the only difference
from Appendix A the cross-check allows, and only while the lister and Appendix A
still read what the ruling read.

One string mapping (ruling R3, qbp-oppenheimer, PR #863 issuecomment-7354433395):
the lister's R-THM basis "algebra-identity (mapping unruled)" is written as
`basis_kind: unruled`. Nobody has ruled that the identity grounds the physical
mapping, so `algebra-identity` would record a ruling nobody made. The lister's
full text stays in the `basis` string.

Ledger bookkeeping (QBP#817): `version`/`changelog`/`last_updated` are frozen, so a
run that changes the ledger writes exactly one fragment under
`archive/cth-inventory/changes.d/` (`scripts/ledger_fragment.write_fragment`).

Re-run: refuses. If every target already carries exactly the computed `alignment`
it exits "already applied" with no write. If any target carries a different
`alignment`, it refuses to overwrite it.

Usage: python3 scripts/encode_479_forced_selected.py --pr <N> [--dry-run]
"""

import argparse
import hashlib
import json
import re
import sys
from collections import Counter
from pathlib import Path
from typing import Any, Dict

sys.path.insert(0, str(Path(__file__).resolve().parent))
import list_numeric_anchors as lna  # noqa: E402
from cth_ledger_edit import ledger_edit  # noqa: E402
from ledger_fragment import write_fragment  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
LEDGER = ROOT / "archive/cth-inventory/confluent-trust-inventory-v5_3.v0.3.json"
PROPOSAL = ROOT / "analysis/479-forced-selected-tagging-proposal.md"
SCHEMA = ROOT / "docs/cth/inventory.schema.v0.3.json"

FRAGMENT_ISSUE = 479
FRAGMENT_SLUG = "ac1-alignment-own-tags"
ENCODER = "scripts/encode_479_forced_selected.py"

# The proposal as merged in PR #769 (c06d7c5), unchanged on master since. A change
# to it is a change to the ruling's record: refuse rather than read a new table.
PROPOSAL_SHA256 = "84ffc41ad89d95e25532b88e14ff3c94085076b881005b426a0c463f7f6c56a1"
APPENDIX_ROWS = 97

AC3_NOTE = "G₂-trivial: zero independent evidential weight."
assert AC3_NOTE == lna.G2_TRIVIAL_NOTE

BASIS_KINDS = (
    "algebra-theorem",
    "algebra-identity",
    "external-theorem",
    "external-datum",
    "measurement-only",
    "fitted-input",
    "calibrated-input",
    "candidate-scan",
    "unruled",
)
# R3 (PR #863 issuecomment-7354433395): see the module docstring.
BASIS_KIND_MAP = {"algebra-identity (mapping unruled)": "unruled"}

# Gemini t3 r1 F3/F6 + cth-implementor schema-axis ruling (PR #863
# issuecomment-7354766738, item 4): `convention` holds only a Q9 model- or
# scheme-dependence caveat, never a copy of `measured_source` (a stored copy
# drifts). Filled only where the record's OWN text states the dependence; the
# encoder refuses if the quote has left that field (the lister's OVERRIDES
# pattern). {anchor id: (field, verbatim quote, convention)}; convention None =
# the quote itself.
CONVENTION_CAVEATS = {
    "EXT-omega-dm": ("name", "Planck CMB 6-parameter fit assuming ΛCDM", None),
    "OBS-alpha-invsqrt3": (
        "measured_source",
        "Bistritzer-MacDonald continuum model",
        None,
    ),
    "OBS-cmb-potential-depth": (
        "notes",
        "Modified gravity changes the Boltzmann equation predictions, so the '5×' "
        "number could shift",
        None,
    ),
    # qbp-oppenheimer ruling on PR #863 (doubtful rows): a renormalisation scheme
    # is a Q9 "scheme" caveat whatever field states it. MEAS-alpha stays null:
    # its predicted_unit names no scheme.
    "MEAS-sin2tw": (
        "predicted_unit",
        "sin^2(theta_W) MS-bar at M_Z",
        "MS-bar scheme at M_Z (quoted from predicted_unit)",
    ),
    "MEAS-alphas": (
        "predicted_unit",
        "alpha_s MS-bar at M_Z",
        "MS-bar scheme at M_Z (quoted from predicted_unit)",
    ),
    # qbp-oppenheimer per-record rulings on the Red Team's item 1 (PR #863
    # issuecomment-7356630321): a dependence inside the external analysis stays
    # FORCED, and the dependence goes in `convention` (Q9).
    "Q27-TOV-limit-from-Fano": (
        "measured_source",
        "Range: 2.0-2.4 M☉ depending on EOS.",
        None,
    ),
    "MEAS-hubble-tension": (
        "description",
        "The tension is 4-6σ depending on methodology",
        None,
    ),
    "REF-efimov-pollack-2009": (
        "notes",
        "the same group reanalysed exactly these positions with finite-range "
        "corrections",
        None,
    ),
}

RULING_7356630321 = (
    "https://github.com/JamesPagetButler/QBP/pull/863#issuecomment-7356630321"
)

# Per-record tag rulings that move an Appendix A own tag (the ONE documented
# difference the Appendix A cross-check allows). Each entry pins the lister's and
# Appendix A's reading at ruling time (refuses if either moved) and a verbatim
# quote of the record that the ruling rests on (refuses if it left its field).
RULED_RETAGS: Dict[str, Dict[str, Any]] = {
    # qbp-oppenheimer, PR #863 issuecomment-7356630321: the record stores one of
    # two independent measured ratios, and that choice was the encoder's; it
    # changes fit_sigma a lot (22.5 -> 0.09σ, 21.1 -> 1.4σ from 22.694). A choice
    # that can tilt a fit is what SELECTED shows, even though the prediction is
    # universal theory, not QBP's.
    "REF-efimov-pollack-2009": {
        "was": ("FORCED", "external-theorem", "R-OVR"),
        "tag": "SELECTED",
        "basis_kind": "candidate-scan",
        "free_parameters": ["first of two reported ratios (22.5 vs 21.1)"],
        "field": "notes",
        "quote": "measured_error is the statistical error of the first",
        "ruled_by": RULING_7356630321,
    },
}

# Gemini t3 r1 F1 + cth-implementor item 1 (same comment): SELECTED needs at
# least one entry in free_parameters. R-FIT reads no parameter name, so for this
# record the entries are the imposed targets its own text names; the quote must
# still be in that field, and the lister must still read no own params.
# {anchor id: (field, verbatim quote, [free_parameters])}.
OWN_PARAMS_FROM_TEXT = {
    "FIT-zeta-modulated-profile": (
        "description",
        "Imposing f2/f0=3 and f4=0 uniquely isolates A=-7, B=-5/2",
        ["imposed target f2/f0=3", "imposed target f4=0"],
    ),
}

# Numeric anchors outside Appendix A, tagged on a recorded ruling. Each entry pins
# the lister's (own tag, basis, rule) at ruling time; any other reading refuses.
ADDITIONS = {
    # R5 (qbp-oppenheimer, PR #863 issuecomment-7354433395): PR #821 (issue #791
    # AC3) gave this anchor a numeric `evidence_ref[]`, so it meets the §1
    # inclusion rule after Appendix A was generated (ledger 6.19.0). In scope.
    # Its own fields show no fit, scan or calibration: own UNDECIDED / unruled
    # (the lister's default). Its effective SELECTED (z_t, via
    # PRED-lambda-as-cross-term) is derived, never stored.
    "PRED-w-not-minus-1": ("UNDECIDED", "unruled", "default"),
}

# Drift check (ledger 6.19.0 -> this branch's base): anchors whose record or tag
# inputs changed since Appendix A was generated. Not tagged; listed for ruling.
HELD: dict = (
    {}
)  # drift check 2026-12-02: 97 of 97 unchanged in every non-computed field

# Expected own-tag counts over the targets, from the drift check. A run that
# would write any other split refuses.
EXPECTED_COUNTS = {"FORCED": 21, "SELECTED": 16, "UNDECIDED": 61}


class RefuseError(SystemExit):
    pass


def parse_appendix_a(text: str) -> dict:
    """{anchor id: {"own", "basis", "rule"}} from Appendix A's table rows."""
    body = text.split("## Appendix A", 1)[1]
    rows = {}
    for line in body.splitlines():
        m = re.match(r"^\| (\d+) \| `([^`]+)` \|", line)
        if not m:
            continue
        cells = [c.strip() for c in re.split(r"(?<!\\)\|", line)[1:-1]]
        rows[m.group(2)] = {
            "own": cells[6].strip("*"),
            "basis": cells[7],
            "rule": cells[8],
        }
    return rows


def schema_carries_ac3(schema: dict) -> bool:
    tag = schema.get("$defs", {}).get("Alignment", {}).get("properties", {}).get("tag")
    for branch in (tag or {}).get("oneOf", []):
        if branch.get("const") == "SELECTED":
            return AC3_NOTE in branch.get("description", "")
    return False


def convention_of(aid: str):
    """The `convention` a CONVENTION_CAVEATS entry writes: its caveat, or the quote."""
    _field, quote, caveat = CONVENTION_CAVEATS[aid]
    return quote if caveat is None else caveat


def alignment_for(row: dict, anchor: dict) -> dict:
    basis_kind = BASIS_KIND_MAP.get(row["basis"], row["basis"])
    if basis_kind not in BASIS_KINDS:
        raise RefuseError(f"{row['id']}: basis {row['basis']!r} is not a §6 basis_kind")
    params = [] if row["tag"] == "FORCED" else list(row["free_params_own"])
    if row["id"] in OWN_PARAMS_FROM_TEXT:
        field, quote, from_text = OWN_PARAMS_FROM_TEXT[row["id"]]
        if quote not in str(anchor.get(field) or ""):
            raise RefuseError(f"{row['id']}: imposed-target quote left `{field}`")
        if params:
            raise RefuseError(f"{row['id']}: lister now reads own params {params}")
        params = list(from_text)
    convention = None
    if row["id"] in CONVENTION_CAVEATS:
        field, quote, _caveat = CONVENTION_CAVEATS[row["id"]]
        if quote not in str(anchor.get(field) or ""):
            raise RefuseError(f"{row['id']}: convention caveat quote left `{field}`")
        convention = convention_of(row["id"])
    out = {
        "tag": row["tag"],
        "basis_kind": basis_kind,
        "free_parameters": params,
        "convention": convention,
        "basis": f"{row['rule']}: {row['reason']}",
        "ruled_by": None,
    }
    if row["id"] in RULED_RETAGS:
        r = RULED_RETAGS[row["id"]]
        if r["quote"] not in str(anchor.get(r["field"]) or ""):
            raise RefuseError(f"{row['id']}: ruled-retag quote left `{r['field']}`")
        out.update(
            tag=r["tag"],
            basis_kind=r["basis_kind"],
            free_parameters=list(r["free_parameters"]),
            basis=f"RULED: record `{r['field']}`: “{r['quote']}”",
            ruled_by=r["ruled_by"],
        )
    return out


def plan(ledger: dict, proposal_text: str, schema: dict) -> dict:
    """{anchor id: alignment} for every target, or RefuseError. Pure; writes nothing."""
    digest = hashlib.sha256(proposal_text.encode("utf-8")).hexdigest()
    if digest != PROPOSAL_SHA256:
        raise RefuseError(
            f"{PROPOSAL.name} sha256 {digest} != the merged PR #769 text "
            f"{PROPOSAL_SHA256}: the ruled table changed; refusing"
        )
    if not schema_carries_ac3(schema):
        raise RefuseError(
            "schema $defs/Alignment SELECTED description does not carry the AC3 "
            "sentence (Q5); refusing to write records the schema cannot describe"
        )
    app = parse_appendix_a(proposal_text)
    if len(app) != APPENDIX_ROWS:
        raise RefuseError(
            f"Appendix A parsed {len(app)} rows, expected {APPENDIX_ROWS}"
        )
    unknown_held = sorted(set(HELD) - set(app))
    if unknown_held:
        raise RefuseError(f"HELD ids not in Appendix A: {unknown_held}")
    rows = {r["id"]: r for r in lna.classify_all(ledger)}
    by_id = {a["id"]: a for a in ledger["anchors"]}
    out = {}
    for aid, exp in app.items():
        if aid in HELD:
            continue
        row = rows.get(aid)
        if row is None:
            raise RefuseError(f"{aid}: in Appendix A but not a numeric anchor now")
        got = (row["tag"], row["basis"], row["rule"])
        want = (exp["own"], exp["basis"], exp["rule"])
        if got != want:
            raise RefuseError(f"{aid}: lister gives {got}, Appendix A says {want}")
        # The one documented difference from Appendix A: a RULED_RETAGS entry
        # (PR #863 issuecomment-7356630321) moves the own tag. It applies only
        # while the lister and Appendix A still read what the ruling read.
        if aid in RULED_RETAGS and RULED_RETAGS[aid]["was"] != got:
            raise RefuseError(f"{aid}: reading {got} is not what the ruling read")
        out[aid] = alignment_for(row, by_id[aid])
    for aid, want in ADDITIONS.items():
        if aid in app:
            raise RefuseError(f"{aid}: an ADDITION must not be an Appendix A row")
        row = rows.get(aid)
        if row is None:
            raise RefuseError(f"{aid}: ADDITION is not a numeric anchor now")
        got = (row["tag"], row["basis"], row["rule"])
        if got != want:
            raise RefuseError(f"{aid}: lister gives {got}, the ruling says {want}")
        out[aid] = alignment_for(row, by_id[aid])
    unused = sorted(
        (set(CONVENTION_CAVEATS) | set(OWN_PARAMS_FROM_TEXT) | set(RULED_RETAGS))
        - set(out)
    )
    if unused:
        raise RefuseError(f"table entries for ids that are not targets: {unused}")
    counts = dict(Counter(a["tag"] for a in out.values()))
    if counts != EXPECTED_COUNTS:
        raise RefuseError(f"own-tag counts {counts} != expected {EXPECTED_COUNTS}")
    return out


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    ap.add_argument("--dry-run", action="store_true")
    ap.add_argument("--ledger", default=str(LEDGER))
    ap.add_argument("--proposal", default=str(PROPOSAL))
    ap.add_argument("--schema", default=str(SCHEMA))
    ap.add_argument(
        "--pr",
        type=int,
        help="the PR this run's fragment belongs to (QBP#817; required unless --dry-run)",
    )
    args = ap.parse_args(argv)

    proposal_text = Path(args.proposal).read_text(encoding="utf-8")
    schema = json.loads(Path(args.schema).read_text(encoding="utf-8"))
    if not args.dry_run and not args.pr:
        raise RefuseError("this run changes the ledger: --pr <number> is required")

    with ledger_edit(args.ledger, dry_run=args.dry_run) as ed:
        targets = plan(ed.ledger, proposal_text, schema)
        current = {a["id"]: a.get("alignment") for a in ed.ledger["anchors"]}
        present = {aid for aid in targets if current.get(aid) is not None}
        if present:
            same = all(current[aid] == targets[aid] for aid in present)
            if same and present == set(targets):
                raise RefuseError("already applied: no change needed")
            raise RefuseError(
                "refusing to overwrite an existing alignment on: "
                + ", ".join(sorted(present))
            )
        for aid, alignment in targets.items():
            ed.record("anchors", aid)["alignment"] = alignment

    counts = Counter(a["tag"] for a in targets.values())
    note = (
        f"QBP#479 AC1: `alignment` (schema 0.3.9, $defs/Alignment; shape ruled by "
        f"cth-implementor on PR #769, issuecomment-6390858103 Q1-Q9) written on "
        f"{len(targets)} numeric anchors: the merged proposal's Appendix A "
        f"(PR #769, c06d7c5) plus {', '.join(sorted(ADDITIONS)) or 'none'} "
        f"(ruling R5, PR #863 issuecomment-7354433395): own tags FORCED "
        f"{counts['FORCED']} / SELECTED {counts['SELECTED']} / UNDECIDED "
        f"{counts['UNDECIDED']}. Own basis only (Q4); the R-THM row is "
        f"basis_kind unruled (ruling R3). The effective tag and the free-choice "
        f"count are derived by scripts/list_numeric_anchors.py, never stored (Q6). "
        f"AC3: the G₂-trivial sentence is in the SELECTED enum description (Q5), "
        f"not in the records. REF-efimov-pollack-2009 is re-tagged SELECTED / "
        f"candidate-scan by ruling (PR #863 issuecomment-7356630321). "
        f"not in the records. Held for ruling (changed since ledger 6.19.0): "
        f"{', '.join(sorted(HELD)) or 'none'}."
    )
    if not args.dry_run:
        changes_dir = Path(args.ledger).resolve().parent / "changes.d"
        write_fragment(
            issue=FRAGMENT_ISSUE,
            slug=FRAGMENT_SLUG,
            pr=args.pr,
            encoder=ENCODER,
            note=note,
            touched_ids=sorted(targets),
            changes_dir=changes_dir,
        )
    print(
        f"{'DRY-RUN ' if args.dry_run else ''}tagged {len(targets)} anchors: "
        + ", ".join(f"{t} {counts[t]}" for t in ("FORCED", "SELECTED", "UNDECIDED"))
        + f"; held {len(HELD)}"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
