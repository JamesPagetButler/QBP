# Second-pass serial build (post-fix) — inter#325 slot 8

After the 4 root-cause fixes (commit `4481b75`), re-ran the full serial build (one `lake build <module>` at a time, boxrun --gpu --mem-mb 8000, LEAN_NUM_THREADS=1) over all 79 QBP-authored modules plus the `oracle` and `gen_test_vectors` executables.

## Result

- **71/81 clean** (69 of the 79 modules + both executables), including all 8 Sprint12-Inherited modules.
- **10 failing**, deduplicated to new, distinct break locations across 4 files — none overlapping the original 6 (those are all confirmed fixed):

| File:line | Error |
|---|---|
| `Substrate/RuleFlow.lean:641` | `whnf` timeout (200000 heartbeats) in `contDiff_ruleField` |
| `Substrate/RuleFlow.lean:653,737` | kernel "unknown constant `contDiff_ruleField`" (knock-on from 641) |
| `Substrate/RuleFlow.lean:843,858,918` | Unknown identifier `ODE_solution_unique_of_mem_Icc`/`_left` — likely moved to `Mathlib/Analysis/ODE/ExistUnique.lean`, file only imports `ODE.Gronwall` |
| `Substrate/RuleFlow.lean:904` | unsolved goals (knock-on from the above) |
| `Substrate/RuleFlow.lean:924,935` | `whnf` timeout in `stateSphere_invariant` |
| `Substrate/RuleFlow.lean:1380` | type mismatch after simplification (`HasDerivAt.pow` / `simpa`) |
| `Substrate/RuleFlow.lean:1806` | `whnf` timeout on `congr 1` near `bil_assoc_conj_expand` |
| `Foundations/TransitionState.lean:254,274` | type mismatch after simplification (`finrank_tangent`, `finrank_vNeutral`) |
| `Foundations/OctonionAutBranching.lean:530,545,560,599` | `dsimp` made no progress — same no-op idiom class as root cause A |
| `Foundations/LeftMulDet.lean:371` | failed to synthesize `Decidable (∀ i j : Fin 8, demoMat i j = octonionLeftMul demoX i j)` — a kernel-`decide` path |

`RuleFlowBridge`, `RuleFlowInvariants`, `RuleFlowLeafFoliation`, `Substrate`, and the root `QBP`/`QBP.Foundations` aggregators fail only because they transitively import one of the files above — not independent breaks.

## Safety

Peak RSS 3.75 GB (RuleFlow-family modules), never near the 8GB cap. Disk held at 15GB free throughout. 27 thermal-guard waits (max 62.75°C), two boxrun exit-75 (box busy, both retried successfully — Gleipnir's concurrent port build held the lease), zero exit 88/137, `BOXRUN_ALLOW_DEGRADED` never used.

## Status

**None of these 10 have been fixed.** Per cartan's "iterate, post the second-pass table" instruction (live-test seq6283), this is the measurement for sign-off before any further repair — explicitly flagged as requiring review before touching, especially `LeftMulDet.lean:371` (kernel-decide discipline).

## Change history

| Date | Author | Change |
|---|---|---|
| 2026-11-28 | qbp-implementor | v1.0 — second-pass census post-fix, 10 new failing modules / 4 distinct files, none fixed, awaiting sign-off |
