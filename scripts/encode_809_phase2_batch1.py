#!/usr/bin/env python3
"""QBP#809 phase 2 (AC2), batch 1 — pin measured values/errors/sources against primary text.

The single reproducible path for the whole batch: ONE confined `ledger_edit` session and ONE
fragment (written by this script, never hand-edited). Replaying this script on the master
ledger reproduces the PR's ledger byte-for-byte (pass the same --date).

Confined-writer edit of the CTH ledger
`archive/cth-inventory/confluent-trust-inventory-v5_3.v0.3.json`: 11 anchors, declared
through `ledger_edit` (anything else that changes is a ConfinementError).

 * 6 VALUE changes (measured_value + error + measured_source), each quoted from the
   primary text by the confined writer (2026-12-02). Two of them move from the symmetric
   `measured_error` to the asymmetric `measured_error_plus` / `measured_error_minus` pair
   (the schema allows either). `discrepancy_pct` ((predicted - measured)/measured*100, 3
   significant figures) is recomputed where the row carries it.
 * 5 SOURCE-ONLY changes: value and error stay as stored (they match the source); only
   `measured_source` becomes a specific, pinned citation.
 * fit_sigma / fit_history recomputed by scripts/compute_fit_sigma.py's own `evaluate` (new
   fit_history entries cite this batch's pin, ledger_version = this fragment's id), and the
   one-way status cap applied to exactly the 4 rows qbp-oppenheimer ruled on PR #862 (CAPS).
   Every other row's status is untouched, even where its would-be cap is non-null.

Fail closed: every anchor's stored value / error / source (and, for the cap rows, status and
discrepancy_pct) must equal the pre-edit state the pins were verified against, so a stale or
already-edited ledger is refused (re-run is a refusal, not a silent no-op). An existing
fragment is refused BEFORE the ledger is written.

NOT edited (no edit, with the reason; recorded in docs/cth/809-phase2-batch1-diff.md):
MEAS-koide, OBS-cbt-koide (values computed by a lookup agent, not quoted); MEAS-G-bbn
(stored 0.05 looks like the 2-sigma half-width); MEAS-G-cmb (CL not stated, authorship
differs); MEAS-jwst-alpha-constraint (CL of the combined value not stated in the abstract);
EXT-omega-dm, INSIGHT-branch-A-hypergraph-boundary (derived errors); OBS-cmb-314 (not
Minami-Komatsu's numbers); every cannot_pin / no_measurement row.

version/changelog/last_updated are frozen (QBP#817): the change is recorded as ONE fragment
under archive/cth-inventory/changes.d/.

Usage: python3 scripts/encode_809_phase2_batch1.py [--dry-run] [--pr N] [--date ISO8601]
"""

import argparse
import sys
from datetime import datetime, timezone
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import compute_fit_sigma as cfs  # noqa: E402
from cth_ledger_edit import ledger_edit  # noqa: E402
from ledger_fragment import fragment_path, write_fragment  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
LEDGER = ROOT / "archive/cth-inventory/confluent-trust-inventory-v5_3.v0.3.json"
FRAGMENT_ISSUE = 809
FRAGMENT_SLUG = "phase2-batch1-pins"
DEFAULT_PR = 862
FRAGMENT_ID = f"{FRAGMENT_ISSUE}-{FRAGMENT_SLUG}"  # fit_history ledger_version (F8)
HISTORY_SOURCE = (
    "QBP#809 phase-2 batch-1 pin (AC2): measured value/error re-pinned to primary text by "
    "scripts/encode_809_phase2_batch1.py; prediction unchanged"
)
# qbp-oppenheimer's ruling on PR #862: the one-way cap, on the 4 pinned rows only.
CAPS = {  # id -> (status before, status after)
    "MEAS-alpha": ("coherent", "incoherent"),
    "MEAS-sin2tw": ("coherent", "incoherent"),
    "MEAS-alphas": ("coherent", "marginal"),
    "REF-efimov-ulmanis-2016": ("coherent", "marginal"),
}
# discrepancy_pct as stored before the pins (rows that carry the field and change value)
OLD_DISCREPANCY = {
    "MEAS-alpha": 0.08,
    "MEAS-sin2tw": 1.5,
    "MEAS-alphas": -3.3,
    "OBS-desi-4thirds": 1,
}

PDG = "PDG 2024 (Phys. Rev. D 110, 030001)"

# id -> (old (value, error-fields, source), new (value, error-fields, source)).
# error-fields is a dict over the three error keys; a missing key means "absent".
VALUE_CHANGES = {
    "MEAS-alpha": (
        (127.95, {"measured_error": 0.02}, "PDG 2024"),
        (
            127.930,
            {"measured_error": 0.008},
            f"{PDG}, Electroweak model review, alpha-hat^(5)(M_Z)^-1 (MS-bar) = 127.930 ± 0.008",
        ),
    ),
    "MEAS-sin2tw": (
        (0.23122, {"measured_error": 0.0002}, "PDG 2024"),
        (
            0.23129,
            {"measured_error": 0.00004},
            f"{PDG}, Electroweak model review, MS-bar sin^2 theta_W(M_Z), global fit = 0.23129 ± 0.00004",
        ),
    ),
    "MEAS-alphas": (
        (0.1179, {"measured_error": 0.0009}, "PDG 2024"),
        (
            0.1180,
            {"measured_error": 0.0009},
            f"{PDG}, QCD review, Eq. 9.25 (PDG 2023 average, unchanged in 2024), alpha_s(m_Z^2) = 0.1180 ± 0.0009",
        ),
    ),
    "OBS-desi-4thirds": (
        (-0.55, {"measured_error": 0.21}, "DESI BAO 2024 (w₀w_a CDM fit)"),
        (
            -0.55,
            {"measured_error_plus": 0.39, "measured_error_minus": 0.21},
            "DESI 2024 VI, arXiv:2404.03002, Eq. 5.4, w0 = -0.55 +0.39/-0.21 (DESI BAO alone, w0waCDM; lower side is prior-truncated in the source: a posterior width, not a Gaussian 1-sigma)",
        ),
    ),
    "PRED-wolfenstein-A-sqrt-Q": (
        (0.814, {"measured_error": 0.008}, "PDG 2024 CKM global fit"),
        (
            0.826,
            {"measured_error_plus": 0.016, "measured_error_minus": 0.015},
            f"{PDG}, CKM review, Eq. 12.26, A = 0.826 +0.016/-0.015",
        ),
    ),
    "PRED-ckm-cp-phase-arctan-sqrt7": (
        (
            68,
            {"measured_error": 2},
            "PDG 2024 global CKM fit; direct γ measurement 65.7±3.4° (Belle+LHCb)",
        ),
        (
            65.72,
            {"measured_error": 1.49},
            f"{PDG}, CKM review, Eq. 12.28, delta = 1.147 ± 0.026 rad (SM-unitarity global fit: the prediction is for the phase delta, so not the direct gamma = 65.7 ± 3.0, Eq. 12.25), converted to degrees (x 180/pi: 65.72 ± 1.49)",
        ),
    ),
}

# id -> (old source, new source); value and error must stay exactly as stored.
SOURCE_ONLY = {
    "MEAS-alpha-bbn": (
        "Martins et al. 2025 (arXiv:2604.04870); PRyMordial BBN code",
        "Dreyer & Martins, arXiv:2604.04870, Delta alpha/alpha = 2 ± 51 ppm (68%, mass-variation scenario) (abstract)",
    ),
    "PRED-cosmic-birefringence": (
        "Minami & Komatsu 2020 PRL 125, 221301 (β=0.35°±0.14°, 99.2% CL); Diego-Palazuelos+ 2022 PRL 128, 091302 (β=0.30°±0.11°, Planck DR4); Eskilt & Komatsu 2022 PRD 106, 063503 (β=0.33°±0.10°, Planck+WMAP+ACT)",
        "Minami & Komatsu, PRL 125, 221301, arXiv:2011.11254, beta = 0.35 ± 0.14 deg (68% CL)",
    ),
    "PRED-lambda-as-cross-term": (
        "Planck 2018: Ω_Λ = 0.685 ± 0.007",
        "Planck 2018 VI, arXiv:1807.06209, Table 2, Omega_Lambda = 0.6847 ± 0.0073 (TT,TE,EE+lowE+lensing); stored 0.685 ± 0.007 is that value rounded",
    ),
    "REF-efimov-huang-2014": (
        "Huang, B., Sidorenkov, L. A., Grimm, R., Hutson, J. M., Phys. Rev. Lett. 112, 190401 (2014). doi:10.1103/PhysRevLett.112.190401",
        "Huang et al., PRL 112, 190401, arXiv:1402.6161, scaling factor 21.0 ± 1.3",
    ),
    "REF-efimov-ulmanis-2016": (
        "Ulmanis, J., Häfner, S., Pires, R., Kuhnle, E. D., Wang, Y., Greene, C. H., Weidemüller, M., Phys. Rev. Lett. 117, 153201 (2016). doi:10.1103/PhysRevLett.117.153201",
        "Ulmanis et al., PRL 117, 153201, arXiv:1608.01477, scaling factor 4.0(3)",
    ),
}
# value/error stored for the source-only rows (must be unchanged by the edit)
SOURCE_ONLY_STORED = {
    "MEAS-alpha-bbn": (2, 51),
    "PRED-cosmic-birefringence": (0.35, 0.14),
    "PRED-lambda-as-cross-term": (0.685, 0.007),
    "REF-efimov-huang-2014": (21.0, 1.3),
    "REF-efimov-ulmanis-2016": (4.0, 0.3),
}

ERR_KEYS = ("measured_error", "measured_error_plus", "measured_error_minus")
IDS = tuple(VALUE_CHANGES) + tuple(SOURCE_ONLY)

# fit_sigma the recompute must land on (asserted, fail closed): changed rows only
EXPECTED_FIT_SIGMA = {
    "MEAS-alpha": 15.0,
    "MEAS-sin2tw": 85.25,
    "MEAS-alphas": 4.444444444,
    "PRED-wolfenstein-A-sqrt-Q": 0.633333333,
    "PRED-ckm-cp-phase-arctan-sqrt7": 2.402684564,
}

NOTE = (
    "QBP#809 phase 2 (AC2), batch 1: measured_value / measured_error / measured_source "
    "pinned against primary text for 11 anchors, by the confined writer. 6 value changes "
    "(MEAS-alpha 127.95±0.02 -> 127.930±0.008; MEAS-sin2tw 0.23122±0.0002 -> 0.23129±0.00004; "
    "MEAS-alphas 0.1179 -> 0.1180 ±0.0009; OBS-desi-4thirds -> asymmetric +0.39/-0.21; "
    "PRED-wolfenstein-A-sqrt-Q 0.814±0.008 -> 0.826 +0.016/-0.015; PRED-ckm-cp-phase-arctan-sqrt7 "
    "68±2 -> 65.72±1.49 deg) and 5 source-string-only changes (value and error already matched "
    "the source); discrepancy_pct recomputed on the value rows that carry it. fit_sigma/fit_history "
    "recomputed by compute_fit_sigma.evaluate in the same session (MEAS-alpha 15.0, MEAS-sin2tw "
    "85.25, MEAS-alphas 4.444, PRED-wolfenstein-A-sqrt-Q 0.633, PRED-ckm-cp-phase-arctan-sqrt7 "
    "2.403). One-way status cap applied to the 4 pinned rows only, per qbp-oppenheimer's ruling on "
    "PR #862: MEAS-alpha and MEAS-sin2tw coherent -> incoherent, MEAS-alphas and "
    "REF-efimov-ulmanis-2016 coherent -> marginal; CONSTRAINT-ynu, "
    "PRED-holographic-boundary-gravity and REF-efimov-kraemer-2006 stay uncapped until batch 2. "
    "Not edited: MEAS-koide, OBS-cbt-koide, MEAS-G-bbn, MEAS-G-cmb, MEAS-jwst-alpha-constraint, "
    "EXT-omega-dm, INSIGHT-branch-A-hypergraph-boundary, OBS-cmb-314 and every cannot_pin / "
    "no_measurement row (reasons in docs/cth/809-phase2-batch1-diff.md). Encoding: "
    "qbp-implementor writer lane; theory review of AC2/AC5 by qbp-oppenheimer."
)


def sig3(x: float) -> float:
    """3 significant figures (the ledger rounds discrepancy_pct to varying precision)."""
    return float(f"{x:.3g}")


def discrepancy_pct(predicted: float, measured: float) -> float:
    """The ledger's convention: (predicted - measured) / measured * 100."""
    return sig3((predicted - measured) / measured * 100)


def _errs(a: dict) -> dict:
    return {k: a[k] for k in ERR_KEYS if k in a}


def check_stale(a: dict) -> None:
    """Fail closed: the anchor must still be in the exact pre-edit state."""
    rid = a["id"]
    if rid in VALUE_CHANGES:
        val, errs, src = VALUE_CHANGES[rid][0]
        got = (a.get("measured_value"), _errs(a), a.get("measured_source"))
        if got != (val, errs, src):
            raise SystemExit(
                f"{rid}: ledger is not in the pre-edit state (stale or already "
                f"edited): found {got!r}, expected {(val, errs, src)!r}"
            )
    else:
        old_src, _ = SOURCE_ONLY[rid]
        val, err = SOURCE_ONLY_STORED[rid]
        got = (
            a.get("measured_value"),
            a.get("measured_error"),
            a.get("measured_source"),
        )
        if got != (val, err, old_src):
            raise SystemExit(
                f"{rid}: ledger is not in the pre-edit state (stale or already "
                f"edited): found {got!r}, expected {(val, err, old_src)!r}"
            )
    if rid in CAPS and a.get("status") != CAPS[rid][0]:
        raise SystemExit(
            f"{rid}: status is {a.get('status')!r}, expected pre-cap {CAPS[rid][0]!r}"
        )
    if rid in OLD_DISCREPANCY and a.get("discrepancy_pct") != OLD_DISCREPANCY[rid]:
        raise SystemExit(
            f"{rid}: discrepancy_pct {a.get('discrepancy_pct')!r} is not the "
            f"pre-edit {OLD_DISCREPANCY[rid]!r}"
        )
    if any(h.get("ledger_version") == FRAGMENT_ID for h in a.get("fit_history", [])):
        raise SystemExit(f"{rid}: fit_history already carries {FRAGMENT_ID}")


def apply_edit(ed, date: str) -> None:
    status_changed, sigma_changed = {}, {}
    for rid in IDS:
        a = ed.record("anchors", rid)
        check_stale(a)
        if rid in VALUE_CHANGES:
            _, (val, errs, src) = VALUE_CHANGES[rid]
            a["measured_value"] = val
            for k in ERR_KEYS:
                a.pop(k, None)
            a.update(errs)
            a["measured_source"] = src
            if rid in OLD_DISCREPANCY:
                a["discrepancy_pct"] = discrepancy_pct(a["predicted_value"], val)
        else:
            a["measured_source"] = SOURCE_ONLY[rid][1]

        # fit_sigma / fit_history / (ruled) status, through compute_fit_sigma's own logic
        upd = cfs.evaluate(a, FRAGMENT_ID, date, rid in CAPS, source=HISTORY_SOURCE)
        if rid in CAPS and upd["status"] != CAPS[rid][1]:
            raise SystemExit(
                f"{rid}: cap gives {upd['status']!r}, ruling says {CAPS[rid][1]!r}"
            )
        if upd["fit_sigma"] != a.get("fit_sigma"):
            sigma_changed[rid] = upd["fit_sigma"]
        a["fit_sigma"] = upd["fit_sigma"]
        if upd["fit_sigma_reason"] is not None:
            a["fit_sigma_reason"] = upd["fit_sigma_reason"]
        else:
            a.pop("fit_sigma_reason", None)
        if upd["status"] != a["status"]:
            status_changed[rid] = upd["status"]
        a["status"] = upd["status"]
        a["fit_history"] = upd["fit_history"]
        # PR #863's byte-replay invariant (test_encode_479_forced_selected.py::
        # test_committed_ledger_is_exactly_the_encoder_output): `alignment` is the LAST
        # key of every anchor that carries it. Any key this edit appended after it
        # (measured_error*, fit_sigma, fit_history, ...) must sit before it.
        if "alignment" in a:
            a["alignment"] = a.pop("alignment")
    if sigma_changed != EXPECTED_FIT_SIGMA:
        raise SystemExit(f"unexpected fit_sigma changes: {sigma_changed!r}")
    if status_changed != {k: v[1] for k, v in CAPS.items()}:
        raise SystemExit(f"unexpected status changes: {status_changed!r}")


def main(argv=None) -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--dry-run", action="store_true")
    ap.add_argument("--pr", type=int, default=DEFAULT_PR)
    ap.add_argument("--ledger", default=str(LEDGER))
    ap.add_argument(
        "--date",
        default=None,
        help="fit_history timestamp (default: now, UTC); pass it to replay byte-for-byte",
    )
    args = ap.parse_args(argv)
    date = args.date or datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    changes_dir = Path(args.ledger).resolve().parent / "changes.d"

    # an existing fragment is refused BEFORE the ledger is written (no orphan ledger change)
    if (
        not args.dry_run
        and fragment_path(FRAGMENT_ISSUE, FRAGMENT_SLUG, changes_dir).exists()
    ):
        raise SystemExit(f"fragment {FRAGMENT_ID} already exists — refusing")

    with ledger_edit(args.ledger, dry_run=args.dry_run) as ed:
        apply_edit(ed, date)

    # fragment only after the confined edit verified and wrote (no orphan fragment)
    path = write_fragment(
        issue=FRAGMENT_ISSUE,
        slug=FRAGMENT_SLUG,
        pr=args.pr,
        encoder="scripts/encode_809_phase2_batch1.py",
        note=NOTE,
        touched_ids=sorted(IDS),
        changes_dir=changes_dir,
        dry_run=args.dry_run,
    )
    print(
        f"{'DRY ' if args.dry_run else ''}#809 batch 1: {len(IDS)} anchors; fragment {path}"
    )


if __name__ == "__main__":
    main()
