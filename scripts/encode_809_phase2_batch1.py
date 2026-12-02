#!/usr/bin/env python3
"""QBP#809 phase 2 (AC2), batch 1 — pin measured values/errors/sources against primary text.

Confined-writer edit of the CTH ledger
`archive/cth-inventory/confluent-trust-inventory-v5_3.v0.3.json`: 12 anchors, declared
through `ledger_edit` (anything else that changes is a ConfinementError).

 * 6 VALUE changes (measured_value + error + measured_source), each quoted from the
   primary text by the confined writer (2026-12-02). Two of them move from the symmetric
   `measured_error` to the asymmetric `measured_error_plus` / `measured_error_minus` pair
   (the schema allows either the symmetric field or the pair).
 * 6 SOURCE-ONLY changes: value and error stay as stored (they match the source); only
   `measured_source` becomes a specific, pinned citation.

Fail closed: every anchor's stored value / error / source must equal the pre-edit state the
pins were verified against, so a stale or already-edited ledger is refused (re-run is a
refusal, not a silent no-op).

NOT edited (no edit, with the reason; recorded in docs/cth/809-phase2-batch1-diff.md):
MEAS-koide, OBS-cbt-koide (values computed by a lookup agent, not quoted); MEAS-G-bbn
(stored 0.05 looks like the 2-sigma half-width); MEAS-G-cmb (CL not stated, authorship
differs); EXT-omega-dm, INSIGHT-branch-A-hypergraph-boundary (derived errors); OBS-cmb-314
(not Minami-Komatsu's numbers); every cannot_pin / no_measurement row.

version/changelog/last_updated are frozen (QBP#817): the change is recorded as ONE fragment
under archive/cth-inventory/changes.d/ (written after the ledger edit succeeds).
fit_sigma / fit_history are NOT touched here: scripts/compute_fit_sigma.py does that next.

Usage: python3 scripts/encode_809_phase2_batch1.py [--dry-run] [--pr N]
"""

import argparse
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from cth_ledger_edit import ledger_edit  # noqa: E402
from ledger_fragment import write_fragment  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
LEDGER = ROOT / "archive/cth-inventory/confluent-trust-inventory-v5_3.v0.3.json"
FRAGMENT_ISSUE = 809
FRAGMENT_SLUG = "phase2-batch1-pins"
DEFAULT_PR = 862  # placeholder, corrected by the caller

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
            f"{PDG}, QCD review, alpha_s(m_Z^2) = 0.1180 ± 0.0009",
        ),
    ),
    "OBS-desi-4thirds": (
        (-0.55, {"measured_error": 0.21}, "DESI BAO 2024 (w₀w_a CDM fit)"),
        (
            -0.55,
            {"measured_error_plus": 0.39, "measured_error_minus": 0.21},
            "DESI 2024 VI, arXiv:2404.03002, Eq. 5.4, w0 = -0.55 +0.39/-0.21 (DESI BAO alone, w0waCDM)",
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
            f"{PDG}, CKM review, Eq. 12.28, delta = 1.147 ± 0.026 rad, converted to degrees (x 180/pi: 65.72 ± 1.49)",
        ),
    ),
}

# id -> (old source, new source); value and error must stay exactly as stored.
SOURCE_ONLY = {
    "MEAS-jwst-alpha-constraint": (
        "Jiang et al. 2025, ApJ 980, 93",
        "Jiang et al., arXiv:2405.08977, Delta alpha/alpha = (0.2 ± 0.7)e-4 (abstract)",
    ),
    "MEAS-alpha-bbn": (
        "Martins et al. 2025 (arXiv:2604.04870); PRyMordial BBN code",
        "Martins, arXiv:2604.04870, Delta alpha/alpha = 2 ± 51 ppm (68%, mass-variation scenario) (abstract)",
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
    "MEAS-jwst-alpha-constraint": (2e-05, 7e-05),
    "MEAS-alpha-bbn": (2, 51),
    "PRED-cosmic-birefringence": (0.35, 0.14),
    "PRED-lambda-as-cross-term": (0.685, 0.007),
    "REF-efimov-huang-2014": (21.0, 1.3),
    "REF-efimov-ulmanis-2016": (4.0, 0.3),
}

ERR_KEYS = ("measured_error", "measured_error_plus", "measured_error_minus")
IDS = tuple(VALUE_CHANGES) + tuple(SOURCE_ONLY)

NOTE = (
    "QBP#809 phase 2 (AC2), batch 1: measured_value / measured_error / measured_source "
    "pinned against primary text for 12 anchors, by the confined writer. 6 value changes "
    "(MEAS-alpha 127.95±0.02 -> 127.930±0.008; MEAS-sin2tw 0.23122±0.0002 -> 0.23129±0.00004; "
    "MEAS-alphas 0.1179 -> 0.1180 ±0.0009; OBS-desi-4thirds -> asymmetric +0.39/-0.21; "
    "PRED-wolfenstein-A-sqrt-Q 0.814±0.008 -> 0.826 +0.016/-0.015; PRED-ckm-cp-phase-arctan-sqrt7 "
    "68±2 -> 65.72±1.49 deg) and 6 source-string-only changes (value and error already matched "
    "the source). Not edited: MEAS-koide, OBS-cbt-koide, MEAS-G-bbn, MEAS-G-cmb, EXT-omega-dm, "
    "INSIGHT-branch-A-hypergraph-boundary, OBS-cmb-314 and every cannot_pin / no_measurement "
    "row (reasons in docs/cth/809-phase2-batch1-diff.md). fit_sigma/fit_history are recomputed "
    "by scripts/compute_fit_sigma.py in a separate step. Encoding: qbp-implementor writer lane; "
    "theory review of AC2/AC5 by qbp-oppenheimer."
)


def _errs(a: dict) -> dict:
    return {k: a[k] for k in ERR_KEYS if k in a}


def check_stale(a: dict) -> None:
    """Fail closed: the anchor must still be in the exact pre-edit state."""
    rid = a["id"]
    if rid in VALUE_CHANGES:
        (val, errs, src), _ = VALUE_CHANGES[rid]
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


def apply_edit(ed) -> None:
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
        else:
            a["measured_source"] = SOURCE_ONLY[rid][1]


def main(argv=None) -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--dry-run", action="store_true")
    ap.add_argument("--pr", type=int, default=DEFAULT_PR)
    ap.add_argument("--ledger", default=str(LEDGER))
    args = ap.parse_args(argv)

    with ledger_edit(args.ledger, dry_run=args.dry_run) as ed:
        apply_edit(ed)

    # fragment only after the confined edit verified and wrote (no orphan fragment)
    path = write_fragment(
        issue=FRAGMENT_ISSUE,
        slug=FRAGMENT_SLUG,
        pr=args.pr,
        encoder="scripts/encode_809_phase2_batch1.py",
        note=NOTE,
        touched_ids=sorted(IDS),
        changes_dir=Path(args.ledger).resolve().parent / "changes.d",
        dry_run=args.dry_run,
    )
    print(
        f"{'DRY ' if args.dry_run else ''}#809 batch 1: {len(IDS)} anchors; fragment {path}"
    )


if __name__ == "__main__":
    main()
