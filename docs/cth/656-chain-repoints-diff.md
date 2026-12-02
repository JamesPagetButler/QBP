# QBP#656 section B part 1: chain re-points diff

Ledger `archive/cth-inventory/confluent-trust-inventory-v5_3.v0.3.json`; only `anchors[id].prediction_chain` changes. Encoder: `scripts/encode_656_chain_repoints.py`.

| Row | Anchor | Old `prediction_chain` | New `prediction_chain` | Kind |
|---|---|---|---|---|
| 1 | PRED-conformal-sound-speed-1-over-3 | `[]` | `["PROOF-3gen"]` | populate |
| 2 | PRED-magnetar-energy-fraction-1-over-3 | `[]` | `["PROOF-3gen"]` | populate |
| 3 | DERIV-sterngerlach-qbp | `[]` | `["DERIV-born"]` | populate |
| 4 | DERIV-angle-dependent-qbp | `[]` | `["DERIV-born"]` | populate |
| 5 | DERIV-general3d-qbp | `[]` | `["DERIV-born"]` | populate |
| 6 | DERIV-measurement-ansatz-basic | `[]` | `["DERIV-born"]` | populate |
| 9 | PRED-cosmic-birefringence | `["PROOF-g2", "PROOF-fano", "PROOF-3gen"]` | `["PROOF-g2", "PROOF-fano-genesis", "PROOF-3gen"]` | replace |
| 10 | PRED-a0-saturating-Fmax-7 | `["PRED-a0-redshift-linear", "DERIV-sedenion", "PROOF-fano"]` | `["PRED-a0-redshift-linear", "DERIV-sedenion", "PROOF-fano-genesis"]` | replace |
| 11 | PROOF-iron-56-double-octet | `["PROOF-alpha-particle-quaternion", "PROOF-fano"]` | `["PROOF-alpha-particle-quaternion", "PROOF-cd-algebra-finrank-2n"]` | replace |
| 12 | PROOF-silicon-28-fano-ladder | `["PROOF-alpha-particle-quaternion", "PROOF-fano"]` | `["PROOF-alpha-particle-quaternion", "PROOF-cd-algebra-finrank-2n"]` | replace |

Rows 7 (DERIV-crystallisation-spectral-moments) and 8 (INSIGHT-locale-condensed-chain) and the #683 text edits are deferred to a later commit.

## Register entries removed (`docs/cth/root-audit-register.json` `chain_debt`, 46 -> 34)

| # | Id | Why |
|---|---|---|
| 1 | PRED-conformal-sound-speed-1-over-3 | owner re-pointed above |
| 2 | PRED-magnetar-energy-fraction-1-over-3 | owner re-pointed above |
| 3 | DERIV-sterngerlach-qbp | owner re-pointed above |
| 4 | DERIV-angle-dependent-qbp | owner re-pointed above |
| 5 | DERIV-general3d-qbp | owner re-pointed above |
| 6 | DERIV-measurement-ansatz-basic | owner re-pointed above |
| 7 | PRED-cosmic-birefringence | owner re-pointed above |
| 8 | PRED-a0-saturating-Fmax-7 | owner re-pointed above |
| 9 | PROOF-iron-56-double-octet | owner re-pointed above |
| 10 | PROOF-silicon-28-fano-ladder | owner re-pointed above |
| 11 | PRED-tov-mass-at-bump-peak | cascade (clears on the sound-speed re-point) |
| 12 | INSIGHT-eos-integration-shifts-tov-by-30pct | cascade (clears on the sound-speed re-point) |

## `root_audit.py` before / after

| State | unresolved ids | dangling gated | reported-only dangling | registered chain_debt | result |
|---|---|---|---|---|---|
| master | 13 | 33 | 66 | 46 | PASS |
| this change | 13 | 21 | 65 | 34 | PASS (rc 0, warnings 0) |
