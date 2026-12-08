# QBP#809 phase 2, batch 1: measured-value pin diff

All 11 changes below come from ONE run of `scripts/encode_809_phase2_batch1.py` (one confined `ledger_edit` session,
one fragment, `809-phase2-batch1-pins`). Replaying it on the master ledger reproduces the ledger and the fragment
byte-for-byte (same `--date`). Every changed anchor:

| id | measured_value (old -> new) | error (old -> new) | measured_source (old -> new) | fit_sigma (old -> new) | status (old -> new) | discrepancy_pct (old -> new) |
|---|---|---|---|---|---|---|
| MEAS-alpha | 127.95 -> 127.93 | ±0.02 -> ±0.008 | PDG 2024 -> PDG 2024 (Phys. Rev. D 110, 030001), Electroweak model review, alpha-hat^(5)(M_Z)^-1 (MS-bar) = 127.930 ± 0.008 | 5.0 -> 15.0 | coherent -> incoherent | 0.08 -> 0.0938 |
| MEAS-sin2tw | 0.23122 -> 0.23129 | ±0.0002 -> ±4e-05 | PDG 2024 -> PDG 2024 (Phys. Rev. D 110, 030001), Electroweak model review, MS-bar sin^2 theta_W(M_Z), global fit = 0.23129 ± 0.00004 | 17.4 -> 85.25 | coherent -> incoherent | 1.5 -> 1.47 |
| MEAS-alphas | 0.1179 -> 0.118 | ±0.0009 -> ±0.0009 | PDG 2024 -> PDG 2024 (Phys. Rev. D 110, 030001), QCD review, Eq. 9.25 (PDG 2023 average, unchanged in 2024), alpha_s(m_Z^2) = 0.1180 ± 0.0009 | 4.333333333 -> 4.444444444 | coherent -> marginal | -3.3 -> -3.39 |
| OBS-desi-4thirds | -0.55 -> -0.55 | ±0.21 -> +0.39/-0.21 | DESI BAO 2024 (w₀w_a CDM fit) -> DESI 2024 VI, arXiv:2404.03002, Eq. 5.4, w0 = -0.55 +0.39/-0.21 (DESI BAO alone, w0waCDM; lower side is prior-truncated in the source: a posterior width, not a Gaussian 1-sigma) | 0.028571429 -> 0.028571429 | marginal -> marginal | 1 -> 1.09 |
| PRED-wolfenstein-A-sqrt-Q | 0.814 -> 0.826 | ±0.008 -> +0.016/-0.015 | PDG 2024 CKM global fit -> PDG 2024 (Phys. Rev. D 110, 030001), CKM review, Eq. 12.26, A = 0.826 +0.016/-0.015 | 0.3125 -> 0.633333333 | marginal -> marginal | - -> - |
| PRED-ckm-cp-phase-arctan-sqrt7 | 68 -> 65.72 | ±2 -> ±1.49 | PDG 2024 global CKM fit; direct γ measurement 65.7±3.4° (Belle+LHCb) -> PDG 2024 (Phys. Rev. D 110, 030001), CKM review, Eq. 12.28, delta = 1.147 ± 0.026 rad (SM-unitarity global fit: the prediction is for the phase delta, so not the direct gamma = 65.7 ± 3.0, Eq. 12.25), converted to degrees (x 180/pi: 65.72 ± 1.49) | 0.65 -> 2.402684564 | marginal -> marginal | - -> - |
| MEAS-alpha-bbn | 2 -> 2 | ±51 -> ±51 | Martins et al. 2025 (arXiv:2604.04870); PRyMordial BBN code -> Dreyer & Martins, arXiv:2604.04870, Delta alpha/alpha = 2 ± 51 ppm (68%, mass-variation scenario) (abstract) | 0.039215686 -> 0.039215686 | coherent -> coherent | 0 -> 0 |
| PRED-cosmic-birefringence | 0.35 -> 0.35 | ±0.14 -> ±0.14 | Minami & Komatsu 2020 PRL 125, 221301 (β=0.35°±0.14°, 99.2% CL); Diego-Palazuelos+ 2022 PRL 128, 091302 (β=0.30°±0.11°, Planck DR4); Eskilt & Komatsu 2022 PRD 106, 063503 (β=0.33°±0.10°, Planck+WMAP+ACT) -> Minami & Komatsu, PRL 125, 221301, arXiv:2011.11254, beta = 0.35 ± 0.14 deg (68% CL) | 0.0 -> 0.0 | marginal -> marginal | - -> - |
| PRED-lambda-as-cross-term | 0.685 -> 0.685 | ±0.007 -> ±0.007 | Planck 2018: Ω_Λ = 0.685 ± 0.007 -> Planck 2018 VI, arXiv:1807.06209, Table 2, Omega_Lambda = 0.6847 ± 0.0073 (TT,TE,EE+lowE+lensing); stored 0.685 ± 0.007 is that value rounded | 0.714285714 -> 0.714285714 | marginal -> marginal | - -> - |
| REF-efimov-huang-2014 | 21.0 -> 21.0 | ±1.3 -> ±1.3 | Huang, B., Sidorenkov, L. A., Grimm, R., Hutson, J. M., Phys. Rev. Lett. 112, 190401 (2014). doi:10.1103/PhysRevLett.112.190401 -> Huang et al., PRL 112, 190401, arXiv:1402.6161, scaling factor 21.0 ± 1.3 | 1.303076923 -> 1.303076923 | coherent -> coherent | - -> - |
| REF-efimov-ulmanis-2016 | 4.0 -> 4.0 | ±0.3 -> ±0.3 | Ulmanis, J., Häfner, S., Pires, R., Kuhnle, E. D., Wang, Y., Greene, C. H., Weidemüller, M., Phys. Rev. Lett. 117, 153201 (2016). doi:10.1103/PhysRevLett.117.153201 -> Ulmanis et al., PRL 117, 153201, arXiv:1608.01477, scaling factor 4.0(3) | 3.0 -> 3.0 | coherent -> marginal | - -> - |

- Status moves only for the 4 caps ruled by qbp-oppenheimer on PR #862: MEAS-alpha and MEAS-sin2tw -> incoherent,
  MEAS-alphas and REF-efimov-ulmanis-2016 -> marginal. Each follows the row's own fit_sigma (15.0, 85.25 > 5; 4.44, 3.0 > 2).
- The last 5 rows are source-only (value and error as stored). OBS-desi-4thirds changes the error form (symmetric 0.21 ->
  asymmetric +0.39/-0.21); the prediction (-0.556) is below the measurement, so the minus side faces it and fit_sigma stays 0.0286.
  Its lower side is prior-truncated in the source (a posterior width, not a Gaussian 1-sigma).
- `discrepancy_pct` follows the ledger's convention (predicted - measured)/measured*100 (verified on untouched rows), 3
  significant figures, recomputed on the 4 value rows that carry the field. The two value rows PRED-wolfenstein-A-sqrt-Q
  and PRED-ckm-cp-phase-arctan-sqrt7 carry none. (Pre-existing, not in this batch: MEAS-alpha-bbn stores 0 for a measured value of 2.)
- fit_history: new entries (MEAS-alpha, MEAS-sin2tw, MEAS-alphas, PRED-wolfenstein-A-sqrt-Q, PRED-ckm-cp-phase-arctan-sqrt7) cite
  "QBP#809 phase-2 batch-1 pin" with ledger_version = the fragment id. The cap changed no fit_sigma.
- PRED-ckm-cp-phase-arctan-sqrt7 is now 2.40 sigma but already `marginal`, so the cap does not move it.

## Would-be caps held until batch 2 (unpinned errors; not applied)

| id | status now | would become | fit_sigma |
|---|---|---|---|
| CONSTRAINT-ynu | marginal | incoherent | 21.33 |
| PRED-holographic-boundary-gravity | untested | incoherent | 6.0 |
| REF-efimov-kraemer-2006 | coherent | marginal | 3.22 |

## Not edited, with the reason

| id | reason |
|---|---|
| MEAS-koide, OBS-cbt-koide | stored values were computed by a lookup agent, not quoted from a source |
| MEAS-G-bbn | stored 0.05 looks like the 2-sigma half-width; the 1-sigma would be a halving by us |
| MEAS-G-cmb | confidence level not stated; authorship differs from the cited source |
| MEAS-jwst-alpha-constraint | CL of the combined value not stated in the abstract (held, like MEAS-G-cmb); value, error and source stay as stored |
| EXT-omega-dm, INSIGHT-branch-A-hypergraph-boundary | errors are derived, not measured |
| OBS-cmb-314 | not Minami-Komatsu's numbers |
| every cannot_pin / no_measurement row | no pinnable measurement |

## Guards

`compute_fit_sigma.py` now treats a negative error, a negative pair side, or the symmetric error together with the pair as
unusable (fit_sigma null + reason), and refuses an existing fragment slug before any ledger write. The schema guards
(`minimum: 0` on the three error fields, `dependentRequired` both ways for the pair, `not: required
[measured_error, measured_error_plus]`) landed upstream as schema 0.3.8 (confluent-trust#150, `13bfd94`, authored by cth-implementor, §I4 by qbp-architecture) and are vendored
into `docs/cth/inventory.schema.v0.3.json` by this PR; the script keeps its own refusals so a malformed error never yields a silent fit_sigma.
