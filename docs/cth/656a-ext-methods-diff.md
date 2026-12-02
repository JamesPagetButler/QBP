# QBP#656 section A: ledger and register diff

Encoder `scripts/encode_656a_ext_methods.py` (qbp-implementor writer lane); rulings: qbp-oppenheimer, QBP#656 issuecomment-7353398240. Ledger `archive/cth-inventory/confluent-trust-inventory-v5_3.v0.3.json`: 11 anchors added, 10 owner anchors and 4 `chains[]` records re-pointed.

## The 11 methods

| id | reference | owners re-pointed | INTERPRETED | reference_status |
|---|---|---|---|---|
| `EXT-method-rge` | Machacek, M. E. & Vaughn, M. T., 'Two-loop renormalization group equations in a general quantum field theory: I. Wave function renormalization', Nucl. Phys. B 222, 83-103 (1983), doi:10.1016/0550-3213(83)90610-7 | MEAS-sin2tw, MEAS-alphas | no | verified-metadata |
| `EXT-method-slater` | Slater, J. C., 'Atomic Shielding Constants', Phys. Rev. 36, 57-64 (1930), doi:10.1103/PhysRev.36.57 | MEAS-udd, MEAS-delta, MEAS-tolfac, FLAG-postd-IE ; chains[]: CHAIN-alpha-to-udd | no | verified-metadata |
| `EXT-method-ie` | Slater, J. C., 'Atomic Shielding Constants', Phys. Rev. 36, 57-64 (1930), doi:10.1103/PhysRev.36.57 (energy formula with n*, same paper as EXT-method-slater) | MEAS-udd, MEAS-delta | yes | interpreted-kept |
| `EXT-method-screening` | Jackson, J. D., Classical Electrodynamics, 3rd ed. (Wiley, 1999), ISBN 9780471309321 (Clausius-Mossotti relation; chapter/section NOT verified) | MEAS-udd | yes | interpreted-kept |
| `EXT-method-electronegativity` | Mulliken, R. S., 'A New Electroaffinity Scale; Together with Data on Valence States and on Valence Ionization Potentials and Electron Affinities', J. Chem. Phys. 2, 782-793 (1934), doi:10.1063/1.1749394 | MEAS-delta | no | verified-metadata |
| `EXT-method-tpd` | unpinned (interpretation only; see citing text) | MEAS-jd, FLAG-J, PRED-willow-j ; chains[]: CHAIN-udd-to-J, CHAIN-udd-to-Jd | yes | unpinned |
| `EXT-method-teff` | unpinned (interpretation only; see citing text) | MEAS-jd, FLAG-J, FLAG-xi | yes | unpinned |
| `EXT-method-lambda` | unpinned (interpretation only; see citing text) | MEAS-jd | yes | unpinned |
| `EXT-method-xi` | Bardeen, J., Cooper, L. N. & Schrieffer, J. R., 'Theory of Superconductivity', Phys. Rev. 108, 1175-1204 (1957), doi:10.1103/PhysRev.108.1175 | MEAS-jd | no | verified-metadata |
| `EXT-method-ionic-radii` | Shannon, R. D., 'Revised effective ionic radii and systematic studies of interatomic distances in halides and chalcogenides', Acta Cryst. A32, 751-767 (1976), doi:10.1107/S0567739476001551 | MEAS-tolfac ; chains[]: CHAIN-alpha-to-tolerance | no | verified-metadata |
| `EXT-method-tolerance` | Goldschmidt, V. M., 'Die Gesetze der Krystallochemie', Naturwissenschaften 14, 477-485 (1926), doi:10.1007/BF01507527 | MEAS-tolfac | no | verified-metadata |

Reference checks: Crossref metadata only (title, authors, journal, volume, pages, year); full texts were not read. Jackson (screening) was checked at book title/publisher level via Open Library; chapter/section NOT verified.

## Point 5: interpreted ids (kept vs unpinned)

Each interpreted record's `notes` quotes the citing text verbatim, with the anchor id.

| id | decision | why |
|---|---|---|
| ie | kept (Slater 1930) | CHAIN-alpha-to-udd name 'alpha_em -> Slater screening -> Z_eff -> IE -> U_dd' ties IE to Slater's Z_eff; the paper gives the energy via Z_eff and n*. Shares its reference with `EXT-method-slater`. |
| screening | kept (Jackson, section NOT verified) | MEAS-udd: 'local O screening (Clausius-Mossotti)' names the Clausius-Mossotti relation, which the textbook contains. |
| tpd | unpinned | Text gives only the symbol t_pd (CHAIN-udd-to-J name and notes, CHAIN-udd-to-Jd name): no model or method named, so Emery 1987 is not pinned. |
| teff | unpinned | FLAG-J: 'J from superexchange 4t_eff^2/U. 4th-order perturbation theory...'; nothing names the Zhang-Rice reduction, so Zhang-Rice 1988 is not pinned. |
| lambda | unpinned | MEAS-jd: 'Jd from GL theory using Phi_0, lambda, xi.' names GL theory and the symbol only, not the London equations, so London & London 1935 is not pinned. |

`measured_source` for the three unpinned: `unpinned (interpretation only; see citing text)`. Their names and descriptions were made neutral accordingly (still "standard method").

## Record shape (all 11)

`provenance: T` (E would be terminal and silently ground every chain; qbp-oppenheimer confirmed), `provenance_kind: theory-external`, `status: coherent`, `tier: 3`, `prediction_chain: []`, no value/error fields, no `last_tested_at` (as `REF-vaidya-accreting-horizon`). Appended at the end of `anchors[]`. Descriptions: "standard method, NOT a QBP derivation".

## prediction_chain edits (`DERIV-<m>` -> `EXT-method-<m>`, same position)

| owner | old | new |
|---|---|---|
| MEAS-sin2tw | `["PROOF-eigenratios", "INST-f0", "DERIV-rge"]` | `["PROOF-eigenratios", "INST-f0", "EXT-method-rge"]` |
| MEAS-alphas | `["PROOF-eigenratios", "INST-f0", "DERIV-rge"]` | `["PROOF-eigenratios", "INST-f0", "EXT-method-rge"]` |
| MEAS-udd | `["MEAS-alpha", "DERIV-slater", "DERIV-ie", "DERIV-screening"]` | `["MEAS-alpha", "EXT-method-slater", "EXT-method-ie", "EXT-method-screening"]` |
| MEAS-delta | `["MEAS-alpha", "DERIV-slater", "DERIV-ie", "DERIV-electronegativity"]` | `["MEAS-alpha", "EXT-method-slater", "EXT-method-ie", "EXT-method-electronegativity"]` |
| MEAS-jd | `["PROOF-cl6", "MEAS-udd", "MEAS-delta", "DERIV-tpd", "DERIV-teff", "DERIV-lambda", "DERIV-xi"]` | `["PROOF-cl6", "MEAS-udd", "MEAS-delta", "EXT-method-tpd", "EXT-method-teff", "EXT-method-lambda", "EXT-method-xi"]` |
| MEAS-tolfac | `["MEAS-alpha", "DERIV-slater", "DERIV-ionic-radii", "DERIV-tolerance"]` | `["MEAS-alpha", "EXT-method-slater", "EXT-method-ionic-radii", "EXT-method-tolerance"]` |
| FLAG-J | `["MEAS-udd", "MEAS-delta", "DERIV-tpd", "DERIV-teff"]` | `["MEAS-udd", "MEAS-delta", "EXT-method-tpd", "EXT-method-teff"]` |
| FLAG-xi | `["MEAS-delta", "DERIV-teff"]` | `["MEAS-delta", "EXT-method-teff"]` |
| FLAG-postd-IE | `["MEAS-alpha", "DERIV-slater"]` | `["MEAS-alpha", "EXT-method-slater"]` |
| PRED-willow-j | `["MEAS-udd", "MEAS-delta", "DERIV-tpd"]` | `["MEAS-udd", "MEAS-delta", "EXT-method-tpd"]` |

## chains[] weakest_link_id

| chain | old | new |
|---|---|---|
| CHAIN-alpha-to-udd | `DERIV-slater` | `EXT-method-slater` |
| CHAIN-alpha-to-tolerance | `DERIV-ionic-radii` | `EXT-method-ionic-radii` |
| CHAIN-udd-to-J | `DERIV-tpd` | `EXT-method-tpd` |
| CHAIN-udd-to-Jd | `DERIV-tpd` | `EXT-method-tpd` |

## Register `docs/cth/root-audit-register.json`

Removed (11, kind `unresolved-id`): DERIV-rge, DERIV-slater, DERIV-ie, DERIV-screening, DERIV-electronegativity, DERIV-tpd, DERIV-teff, DERIV-lambda, DERIV-xi, DERIV-ionic-radii, DERIV-tolerance. Added (1, appended last): `PRED-willow-j`, kind `dangling-derived-chain`, paths `["PRED-willow-j -> EXT-method-tpd (empty prediction_chain)"]`, added 2026-12-02 by qbp-implementor; it goes STALE (and must be removed) when issue #857 makes EXT-* terminal. No other key or entry moves.

## Policy `docs/conventions/anchor-prefix-policy.md` (one row)

`EXT-` row widened with qbp-oppenheimer's wording: a number **or a standard method**; `EXT-method-*` records are non-numeric (no value or error fields) and name one standard reference. Count 4 -> 15, pairs-with adds theory-external (11), example `EXT-method-slater`. The row also says a record names one standard reference **or says `unpinned`** where the citing text does not decide one (added after Gemini round 1: three records are unpinned). cth-implementor co-signs on the PR.

## Audit numbers (master base)

| metric | before | after |
|---|---|---|
| unresolved ids | 13 | 2 |
| dangling gated | 33 | 34 |
| reported-only dangling | 66 | 86 |
| register chain_debt | 46 | 36 |
| `check_cth_invariants.py --strict-provenance` (ledger v5_3.v0.3) | 7 violations | 7 (output byte-identical) |
| numeric anchors | 98 | 98 |

`root_audit.py`: PASS, rc 0, warnings=0.
