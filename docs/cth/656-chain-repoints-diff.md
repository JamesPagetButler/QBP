# QBP#656 section B + QBP#683 AC3/AC7/AC10: ledger diff

Ledger `archive/cth-inventory/confluent-trust-inventory-v5_3.v0.3.json`; encoder `scripts/encode_656_chain_repoints.py`; rulings: QBP#656 issuecomment-7353162020, issuecomment-7354388010 and the 2026-12-01 dispositions. 20 anchors are edited and 1 anchor is minted (21 touched).

## What these chains now end on (algebra-only grounding)

`root_audit.is_terminal` (scripts/root_audit.py, l.365-382) accepts any live `PROOF-*` as a chain end. It does not grade whether the PROOF proves the physical claim, and it does not check `proof_state` (issue #857). So `chain_debt` 46 -> 33 counts grounding to **any `is_terminal` target** (a live PROOF, a root such as AXIOM-1, or a provenance-E anchor), which is algebra or root grounding of a mathematical statement, plus experimental (provenance-E) anchors on row 10; it does not grade whether the physical identification holds. The physical identification, model premise or interpretation stays ungrounded text in each owner's own description. Nothing here says a prediction survives; two owners (PRED-a0-saturating-Fmax-7, PRED-magnetar-energy-fraction-1-over-3) carry physics flags recorded by the theory owner.

Terminals below are computed from `root_audit`'s own logic (`collect`, `is_terminal`, a full walk of each owner's `prediction_chain` on the branch ledger, stopping at each terminal), not read off the chain by eye. "Terminals reached" is every terminal the walk touches, with its kind. "Other ends" are walk ends that are not terminals.

| Rows | Owner | Terminals reached (kind) | Other ends | First non-algebra link, and what stays ungrounded |
|---|---|---|---|---|
| 1 | PRED-conformal-sound-speed-1-over-3 | PROOF-3gen (PROOF) | none | the claim itself: PROOF-3gen proves dim Im(H) = 3; the identification with a conformal sound speed of 1/3 is an interpretation |
| 2 | PRED-magnetar-energy-fraction-1-over-3 | PROOF-3gen (PROOF) | none | the claim itself: the owner records an observed fraction of 10^-6 to 10^-2, not 1/3 |
| 3-6 | DERIV-sterngerlach-qbp, DERIV-angle-dependent-qbp, DERIV-general3d-qbp, DERIV-measurement-ansatz-basic | AXIOM-1 (root) only; **no PROOF** | none | the chain is the derived principle DERIV-born, which derives from AXIOM-1. DERIV-born's text still reads "the unique multiplicative positive-definite norm on H (Hurwitz)". PR #591 retired the Hurwitz axiom on the Lean side (2026-08-23, d03a602); issue #589 is still open on whether the paper's argument uses uniqueness at all. These four re-points are re-checked when issue #589 closes |
| 7 | DERIV-crystallisation-spectral-moments | PROOF-spectral-action-moment-scaling (PROOF) | REF-spectral-action-principle (empty chain; REF is not a terminal, so this owner stays registered) | the spectral action model, named as an external reference (oppenheimer Q2) |
| 8 | INSIGHT-locale-condensed-chain | PROOF-spatial-first-link-condensed-locale (PROOF) | none | the pointless case (an open dependency in notes, not ground) |
| 9 | PRED-cosmic-birefringence | PROOF-g2, PROOF-fano-genesis, PROOF-3gen (3 PROOF) | none | the birefringence physical reading; PROOF-g2 itself chains on DERIV-encoding-level |
| 10 | PRED-a0-saturating-Fmax-7 | 2 PROOF (PROOF-M-proportional-to-a, PROOF-fano-genesis); 3 OBS (OBS-a0-threshold, OBS-rotation-anomaly, OBS-no-anomaly-strong-field, accepted as provenance E); 4 roots (AXIOM-1, META-2, POST-hosting, POST-boundary-encoding) | none | the first link, PRED-a0-redshift-linear, is itself a PRED (and DERIV-sedenion a derived principle); the F_max physical reading (owner records best-fit 13.38, not 7) |
| 11 | PROOF-iron-56-double-octet | PROOF-alpha-particle-quaternion, PROOF-cd-algebra-finrank-2n (2 PROOF) | none | the nuclear identification (7 x 8 = 56 is arithmetic on the algebra dimensions) |
| 12 | PROOF-silicon-28-fano-ladder | PROOF-alpha-particle-quaternion, PROOF-cd-algebra-finrank-2n (2 PROOF) | none | the nuclear identification (7 x 4 = 28); the "Fano ladder" wording is interpretation |
| cascade | PRED-tov-mass-at-bump-peak | PROOF-3gen, PROOF-cd-algebra-finrank-2n (2 PROOF) | **PROOF-stabiliser-order-24 (unencoded id)**, also one of the 13 unresolved ids registered in section A | the TOV integration result (2.194 solar masses) the owner claims |
| cascade | INSIGHT-eos-integration-shifts-tov-by-30pct | PROOF-3gen, PROOF-cd-algebra-finrank-2n (2 PROOF) | **PROOF-stabiliser-order-24 (unencoded id)**, same | the 30 percent TOV shift the owner claims |

**Cascades.** Both left the gated-dangling list when the sound-speed re-point (row 1) landed (a scratch run on that re-point alone cleared them). Their walks also reach PROOF-cd-algebra-finrank-2n and still cite `PROOF-stabiliser-order-24`, one of issue #656 section A's unresolved ids, which no open PR encodes; it stays registered. Their own text claims a TOV integration result, which these grounds do not support.

The reported-only entry that clears is `OBS-jades-gs-z14-0-vrot-lower-100` (via `PRED-a0-saturating-Fmax-7 -> PROOF-fano`, now re-pointed).

## prediction_chain (12 owners)

| Row | Anchor | Old | New | Kind |
|---|---|---|---|---|
| 1 | PRED-conformal-sound-speed-1-over-3 | `[]` | `["PROOF-3gen"]` | populate |
| 2 | PRED-magnetar-energy-fraction-1-over-3 | `[]` | `["PROOF-3gen"]` | populate |
| 3 | DERIV-sterngerlach-qbp | `[]` | `["DERIV-born"]` | populate |
| 4 | DERIV-angle-dependent-qbp | `[]` | `["DERIV-born"]` | populate |
| 5 | DERIV-general3d-qbp | `[]` | `["DERIV-born"]` | populate |
| 6 | DERIV-measurement-ansatz-basic | `[]` | `["DERIV-born"]` | populate |
| 7 | DERIV-crystallisation-spectral-moments | `[]` | `["PROOF-spectral-action-moment-scaling", "REF-spectral-action-principle"]` | populate |
| 8 | INSIGHT-locale-condensed-chain | `["CONJ-condensed-math-for-transition-state"]` | `["PROOF-spatial-first-link-condensed-locale"]` | replace |
| 9 | PRED-cosmic-birefringence | `["PROOF-g2", "PROOF-fano", "PROOF-3gen"]` | `["PROOF-g2", "PROOF-fano-genesis", "PROOF-3gen"]` | replace |
| 10 | PRED-a0-saturating-Fmax-7 | `["PRED-a0-redshift-linear", "DERIV-sedenion", "PROOF-fano"]` | `["PRED-a0-redshift-linear", "DERIV-sedenion", "PROOF-fano-genesis"]` | replace |
| 11 | PROOF-iron-56-double-octet | `["PROOF-alpha-particle-quaternion", "PROOF-fano"]` | `["PROOF-alpha-particle-quaternion", "PROOF-cd-algebra-finrank-2n"]` | replace |
| 12 | PROOF-silicon-28-fano-ladder | `["PROOF-alpha-particle-quaternion", "PROOF-fano"]` | `["PROOF-alpha-particle-quaternion", "PROOF-cd-algebra-finrank-2n"]` | replace |

## New anchor `REF-spectral-action-principle` (appended)

Non-numeric external-model record, same shape as the `REF-method-*` records of section A: tier 3, provenance `T`, `provenance_kind` `theory-external`, status `coherent`, empty `prediction_chain`, no value / error / fit fields.

Reference verified against Crossref (DOI 10.1007/s002200050126): title 'The Spectral Action Principle', authors A. H. Chamseddine and A. Connes, Communications in Mathematical Physics, volume 186, pages 731-750, issued 1997. Metadata only; full text not read.

```text
measured_source: Chamseddine, A. H. & Connes, A., 'The Spectral Action Principle', Commun. Math. Phys. 186, 731-750 (1997), doi:10.1007/s002200050126

description: The spectral action principle: the bosonic action of a noncommutative-geometry model is Tr f(D/Lambda) for the Dirac operator D of the spectral triple. An external standard model of the action, chosen by QBP for the crystallisation moment law; it is NOT a QBP derivation and carries no value, error or degree of freedom.

notes: Cited by DERIV-crystallisation-spectral-moments, whose moment law is true GIVEN this model. Reference checked against Crossref metadata only (title, authors, journal, volume, pages, year; DOI 10.1007/s002200050126); full text not read, so that a given statement appears in the paper is not checked.
```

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

## Register entries removed (`chain_debt`, 46 -> 33)

| # | Id | Why |
|---|---|---|
| 1 | PRED-conformal-sound-speed-1-over-3 | owner re-pointed above |
| 2 | PRED-magnetar-energy-fraction-1-over-3 | owner re-pointed above |
| 3 | DERIV-sterngerlach-qbp | owner re-pointed above |
| 4 | DERIV-angle-dependent-qbp | owner re-pointed above |
| 5 | DERIV-general3d-qbp | owner re-pointed above |
| 6 | DERIV-measurement-ansatz-basic | owner re-pointed above |
| 7 | INSIGHT-locale-condensed-chain | owner re-pointed above |
| 8 | PRED-cosmic-birefringence | owner re-pointed above |
| 9 | PRED-a0-saturating-Fmax-7 | owner re-pointed above |
| 10 | PROOF-iron-56-double-octet | owner re-pointed above |
| 11 | PROOF-silicon-28-fano-ladder | owner re-pointed above |
| 12 | PRED-tov-mass-at-bump-peak | cascade (clears on the sound-speed re-point) |
| 13 | INSIGHT-eos-integration-shifts-tov-by-30pct | cascade (clears on the sound-speed re-point) |

`DERIV-crystallisation-spectral-moments` (row 7) is **not** removed (its entry's `paths`, `resolution` and `added_by` are rewritten to say why: "-> REF-spectral-action-principle (REF not terminal until issue #857)"): its chain now ends on a REF, which `is_terminal` does not accept, so the audit still reports it dangling (the audit demands it stay registered).

## `root_audit.py` before / after

| State | unresolved ids | dangling gated | reported-only dangling | registered chain_debt | result |
|---|---|---|---|---|---|
| master | 13 | 33 | 66 | 46 | PASS |
| this change | 13 | 20 | 66 | 33 | PASS (rc 0, warnings 0) |

Reported-only stays 66: one entry clears (`OBS-jades-gs-z14-0-vrot-lower-100`) and the new REF, with its empty chain, is reported.
