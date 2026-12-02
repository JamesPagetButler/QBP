# QBP#809 phase 2, batch 1: measured-value pin diff

Ledger edit by `scripts/encode_809_phase2_batch1.py` (confined writer, fragment `809-phase2-batch1-pins`), then
`scripts/compute_fit_sigma.py` in REPORT MODE. Every changed anchor:

| id | measured_value (old -> new) | error (old -> new) | measured_source (old -> new) | fit_sigma (old -> new) | status (before -> after) | fit_history len |
|---|---|---|---|---|---|---|
| MEAS-alpha | 127.95 -> 127.93 | ±0.02 -> ±0.008 | PDG 2024 -> PDG 2024 (Phys. Rev. D 110, 030001), Electroweak model review, alpha-hat^(5)(M_Z)^-1 (MS-bar) = 127.930 ± 0.008 | 5.0 -> 15.0 | coherent -> coherent | 1 -> 2 |
| MEAS-sin2tw | 0.23122 -> 0.23129 | ±0.0002 -> ±4e-05 | PDG 2024 -> PDG 2024 (Phys. Rev. D 110, 030001), Electroweak model review, MS-bar sin^2 theta_W(M_Z), global fit = 0.23129 ± 0.00004 | 17.4 -> 85.25 | coherent -> coherent | 1 -> 2 |
| MEAS-alphas | 0.1179 -> 0.118 | ±0.0009 -> ±0.0009 | PDG 2024 -> PDG 2024 (Phys. Rev. D 110, 030001), QCD review, alpha_s(m_Z^2) = 0.1180 ± 0.0009 | 4.333333333 -> 4.444444444 | coherent -> coherent | 1 -> 2 |
| OBS-desi-4thirds | -0.55 -> -0.55 | ±0.21 -> +0.39/-0.21 | DESI BAO 2024 (w₀w_a CDM fit) -> DESI 2024 VI, arXiv:2404.03002, Eq. 5.4, w0 = -0.55 +0.39/-0.21 (DESI BAO alone, w0waCDM) | 0.028571429 -> 0.028571429 | marginal -> marginal | 1 -> 1 |
| PRED-wolfenstein-A-sqrt-Q | 0.814 -> 0.826 | ±0.008 -> +0.016/-0.015 | PDG 2024 CKM global fit -> PDG 2024 (Phys. Rev. D 110, 030001), CKM review, Eq. 12.26, A = 0.826 +0.016/-0.015 | 0.3125 -> 0.633333333 | marginal -> marginal | 1 -> 2 |
| PRED-ckm-cp-phase-arctan-sqrt7 | 68 -> 65.72 | ±2 -> ±1.49 | PDG 2024 global CKM fit; direct γ measurement 65.7±3.4° (Belle+LHCb) -> PDG 2024 (Phys. Rev. D 110, 030001), CKM review, Eq. 12.28, delta = 1.147 ± 0.026 rad, converted to degrees (x 180/pi: 65.72 ± 1.49) | 0.65 -> 2.402684564 | marginal -> marginal | 1 -> 2 |
| MEAS-jwst-alpha-constraint | 2e-05 -> 2e-05 | ±7e-05 -> ±7e-05 | Jiang et al. 2025, ApJ 980, 93 -> Jiang et al., arXiv:2405.08977, Delta alpha/alpha = (0.2 ± 0.7)e-4 (abstract) | 0.285714286 -> 0.285714286 | coherent -> coherent | 1 -> 1 |
| MEAS-alpha-bbn | 2 -> 2 | ±51 -> ±51 | Martins et al. 2025 (arXiv:2604.04870); PRyMordial BBN code -> Martins, arXiv:2604.04870, Delta alpha/alpha = 2 ± 51 ppm (68%, mass-variation scenario) (abstract) | 0.039215686 -> 0.039215686 | coherent -> coherent | 1 -> 1 |
| PRED-cosmic-birefringence | 0.35 -> 0.35 | ±0.14 -> ±0.14 | Minami & Komatsu 2020 PRL 125, 221301 (β=0.35°±0.14°, 99.2% CL); Diego-Palazuelos+ 2022 PR… -> Minami & Komatsu, PRL 125, 221301, arXiv:2011.11254, beta = 0.35 ± 0.14 deg (68% CL) | 0.0 -> 0.0 | marginal -> marginal | 1 -> 1 |
| PRED-lambda-as-cross-term | 0.685 -> 0.685 | ±0.007 -> ±0.007 | Planck 2018: Ω_Λ = 0.685 ± 0.007 -> Planck 2018 VI, arXiv:1807.06209, Table 2, Omega_Lambda = 0.6847 ± 0.0073 (TT,TE,EE+lowE+lensing); stored 0.685 ± 0.007 is that value rounded | 0.714285714 -> 0.714285714 | marginal -> marginal | 1 -> 1 |
| REF-efimov-huang-2014 | 21.0 -> 21.0 | ±1.3 -> ±1.3 | Huang, B., Sidorenkov, L. A., Grimm, R., Hutson, J. M., Phys. Rev. Lett. 112, 190401 (2014… -> Huang et al., PRL 112, 190401, arXiv:1402.6161, scaling factor 21.0 ± 1.3 | 1.303076923 -> 1.303076923 | coherent -> coherent | 1 -> 1 |
| REF-efimov-ulmanis-2016 | 4.0 -> 4.0 | ±0.3 -> ±0.3 | Ulmanis, J., Häfner, S., Pires, R., Kuhnle, E. D., Wang, Y., Greene, C. H., Weidemüller, M… -> Ulmanis et al., PRL 117, 153201, arXiv:1608.01477, scaling factor 4.0(3) | 3.0 -> 3.0 | coherent -> coherent | 1 -> 1 |

Status after the cap step (qbp-oppenheimer ruling on PR #862, applied to the 4 pinned rows only): MEAS-alpha coherent -> incoherent, MEAS-sin2tw coherent -> incoherent, MEAS-alphas coherent -> marginal, REF-efimov-ulmanis-2016 coherent -> marginal. The other 8 are unchanged. The status column below shows the state before that step; the cap step changed no fit_sigma or fit_history.
Source-only rows (last 6) keep value and error exactly as stored, so their fit_sigma is unchanged and no
fit_history entry is appended (idempotent evaluation). OBS-desi-4thirds changes the error form (symmetric
0.21 -> asymmetric +0.39/-0.21); the prediction (-0.556) sits below the measurement, so the minus side (0.21)
faces it and fit_sigma is unchanged (0.0286).

## Caps: 4 applied, 3 held

Applied: the first, second, third and last rows below marked 'yes'/'batch 1'. CONSTRAINT-ynu, PRED-holographic-boundary-gravity and REF-efimov-kraemer-2006 stay uncapped until batch 2.

| id | status now | would become | fit_sigma | from this batch? |
|---|---|---|---|---|
| MEAS-alpha | coherent | incoherent | 15.0 | yes (was 5.0, at the line) |
| MEAS-sin2tw | coherent | incoherent | 85.25 | yes |
| MEAS-alphas | coherent | marginal | 4.4444 | yes (was 4.33; the 5-sigma line is not crossed) |
| CONSTRAINT-ynu | marginal | incoherent | 21.33 | no (batch 2) |
| PRED-holographic-boundary-gravity | untested | incoherent | 6.0 | no (not on the issue's AC5 list; batch 2) |
| REF-efimov-kraemer-2006 | coherent | marginal | 3.22 | no (batch 2) |
| REF-efimov-ulmanis-2016 | coherent | marginal | 3.0 | batch 1 source-only; value/error unchanged |

PRED-ckm-cp-phase-arctan-sqrt7 is now 2.40 sigma (was 0.65) but is already `marginal`, so the cap does not move it.
PRED-wolfenstein-A-sqrt-Q is 0.63 sigma. OBS-desi-4thirds 0.03 sigma.

## Not edited, with the reason

| id | reason |
|---|---|
| MEAS-koide, OBS-cbt-koide | stored values were computed by a lookup agent, not quoted from a source |
| MEAS-G-bbn | stored 0.05 looks like the 2-sigma half-width; the 1-sigma would be a halving by us |
| MEAS-G-cmb | confidence level not stated; authorship differs from the cited source |
| EXT-omega-dm, INSIGHT-branch-A-hypergraph-boundary | errors are derived, not measured |
| OBS-cmb-314 | not Minami-Komatsu's numbers |
| every cannot_pin / no_measurement row | no pinnable measurement |
