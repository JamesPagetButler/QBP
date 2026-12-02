# QBP#656 section B + QBP#683 AC3/AC7/AC10: ledger diff

Ledger `archive/cth-inventory/confluent-trust-inventory-v5_3.v0.3.json`; encoder `scripts/encode_656_chain_repoints.py`; rulings: QBP#656 issuecomment-7353162020 and the 2026-12-01 dispositions. 20 anchors change.

## prediction_chain (12 owners)

| Row | Anchor | Old | New | Kind |
|---|---|---|---|---|
| 1 | PRED-conformal-sound-speed-1-over-3 | `[]` | `["PROOF-3gen"]` | populate |
| 2 | PRED-magnetar-energy-fraction-1-over-3 | `[]` | `["PROOF-3gen"]` | populate |
| 3 | DERIV-sterngerlach-qbp | `[]` | `["DERIV-born"]` | populate |
| 4 | DERIV-angle-dependent-qbp | `[]` | `["DERIV-born"]` | populate |
| 5 | DERIV-general3d-qbp | `[]` | `["DERIV-born"]` | populate |
| 6 | DERIV-measurement-ansatz-basic | `[]` | `["DERIV-born"]` | populate |
| 7 | DERIV-crystallisation-spectral-moments | `[]` | `["PROOF-spectral-action-moment-scaling"]` | populate |
| 8 | INSIGHT-locale-condensed-chain | `["CONJ-condensed-math-for-transition-state"]` | `["PROOF-spatial-first-link-condensed-locale"]` | replace |
| 9 | PRED-cosmic-birefringence | `["PROOF-g2", "PROOF-fano", "PROOF-3gen"]` | `["PROOF-g2", "PROOF-fano-genesis", "PROOF-3gen"]` | replace |
| 10 | PRED-a0-saturating-Fmax-7 | `["PRED-a0-redshift-linear", "DERIV-sedenion", "PROOF-fano"]` | `["PRED-a0-redshift-linear", "DERIV-sedenion", "PROOF-fano-genesis"]` | replace |
| 11 | PROOF-iron-56-double-octet | `["PROOF-alpha-particle-quaternion", "PROOF-fano"]` | `["PROOF-alpha-particle-quaternion", "PROOF-cd-algebra-finrank-2n"]` | replace |
| 12 | PROOF-silicon-28-fano-ladder | `["PROOF-alpha-particle-quaternion", "PROOF-fano"]` | `["PROOF-alpha-particle-quaternion", "PROOF-cd-algebra-finrank-2n"]` | replace |

Row 8 also gets one appended line in `notes` (below).

## Text edits (old and new substring, verbatim; all else in the field byte-identical)

### INSIGHT-locale-condensed-chain `notes`

Old:
```text
AC1-hosting clause (c), #639.]
```
New:
```text
AC1-hosting clause (c), #639.]

Open dependency (not ground): CONJ-condensed-math-for-transition-state, the pointless/transition case.
```

### PROOF-in-flight-first-order-data-constrains-at-most-one-direction `verification.verifier`

Old:
```text
qbp-oppenheimer, 2026-09-24;
```
New:
```text
qbp-oppenheimer, build run 2026-09-24 (America/New_York); verified_at is the UTC date;
```

### PROOF-level-set-invariants-rule-blind `verification.verifier`

Old:
```text
qbp-oppenheimer, 2026-09-24;
```
New:
```text
qbp-oppenheimer, build run 2026-09-24 (America/New_York); verified_at is the UTC date;
```

### PROOF-rule-gram-invariants-ode `verification.verifier`

Old:
```text
qbp-oppenheimer, 2026-09-24;
```
New:
```text
qbp-oppenheimer, build run 2026-09-24 (America/New_York); verified_at is the UTC date;
```

### PROOF-rule-descent-straight-ray `verification.verifier`

Old:
```text
qbp-oppenheimer, 2026-09-24;
```
New:
```text
qbp-oppenheimer, build run 2026-09-24 (America/New_York); verified_at is the UTC date;
```

### PROOF-ell-coefficient-monotone-along-rule `verification.verifier`

Old:
```text
qbp-oppenheimer, 2026-09-24;
```
New:
```text
qbp-oppenheimer, build run 2026-09-24 (America/New_York); verified_at is the UTC date;
```

### PROOF-quench-endpoint-closed-form-conditional `verification.verifier`

Old:
```text
qbp-oppenheimer, 2026-09-24;
```
New:
```text
qbp-oppenheimer, build run 2026-09-24 (America/New_York); verified_at is the UTC date;
```

### PROOF-42zd `name`

Old:
```text
Exactly 42 basis-sum zero divisors in sedenions
```
New:
```text
Exactly 42 zero-divisor pairs among the 1176 unordered pairs of cross-copy basis sums
```

### PROOF-42zd `description`

Old:
```text
Exhaustive enumeration of all 14,400 basis-sum pairs. 42 have product norm = 0.
```
New:
```text
Exhaustive enumeration of all 1176 unordered pairs (49 sums e_i+e_j, i∈1..7, j∈9..15). 42 of these have product norm = 0.
```

### PROOF-42zd `description`

Old:
```text
folded here as companions rather than a separate anchor.
```
New:
```text
folded here as companions rather than a separate anchor. Not a contradiction: the Breakdown.lean companion's "42 planes" and the #682 anchors' 84 signed basis-sum elements are other objects with the same count 42.
```

### FLAG-rule-flow-open `description`

Old:
```text
No Lean statement of the flow exists (Hosting.lean states that `potential` is a function, not a gradient field), no normed structure is placed on CDAlg, and no omega-limit map is defined.
```
New:
```text
Lean states results conditional on a given descent curve (PROOF-rule-descent-straight-ray, PROOF-rule-descent-avoids-zero-divisors), but not existence or uniqueness of the flow; no normed structure is placed on CDAlg, and no omega-limit map is defined.
```

### FLAG-rule-flow-open `description`

Old:
```text
AXIOM-1's kill (question 1) fires only on such a proven flow whose omega-limit map is non-injective on positive measure; its own text records that first-order semiflows are injective at finite time.
```
New:
```text
AXIOM-1's kill (question 1) fires on a proven flow (existence of the flow is unproven) under which the initial states whose omega-limit set meets the zero-divisor locus have positive measure for the working ensemble (horn 1: N's normalised surface measure on StateSphere), or on a verified anchor asserting information loss from a stated process; its discharge is full-measure avoidance of the locus. The earlier omega-injectivity criterion is retired (#668).
```

## Register entries removed (`chain_debt`, 46 -> 32)

| # | Id | Why |
|---|---|---|
| 1 | PRED-conformal-sound-speed-1-over-3 | owner re-pointed above |
| 2 | PRED-magnetar-energy-fraction-1-over-3 | owner re-pointed above |
| 3 | DERIV-sterngerlach-qbp | owner re-pointed above |
| 4 | DERIV-angle-dependent-qbp | owner re-pointed above |
| 5 | DERIV-general3d-qbp | owner re-pointed above |
| 6 | DERIV-measurement-ansatz-basic | owner re-pointed above |
| 7 | DERIV-crystallisation-spectral-moments | owner re-pointed above |
| 8 | INSIGHT-locale-condensed-chain | owner re-pointed above |
| 9 | PRED-cosmic-birefringence | owner re-pointed above |
| 10 | PRED-a0-saturating-Fmax-7 | owner re-pointed above |
| 11 | PROOF-iron-56-double-octet | owner re-pointed above |
| 12 | PROOF-silicon-28-fano-ladder | owner re-pointed above |
| 13 | PRED-tov-mass-at-bump-peak | cascade (clears on the sound-speed re-point) |
| 14 | INSIGHT-eos-integration-shifts-tov-by-30pct | cascade (clears on the sound-speed re-point) |

## `root_audit.py` before / after

| State | unresolved ids | dangling gated | reported-only dangling | registered chain_debt | result |
|---|---|---|---|---|---|
| master | 13 | 33 | 66 | 46 | PASS |
| this change | 13 | 19 | 65 | 32 | PASS (rc 0, warnings 0) |
