# inter#325 slot 8 — v4.36.0 serial build, first-pass error census

**Status:** measurement only. No statement has been touched. Per cartan's instruction (live-test seq6275/6277): measure first, port second, and every statement change gets listed and signed before it's folded in.

## How this was built

- Fresh worktree `toolchain/proofs-v4-36-0-bump-build` (own `.lake/packages`), `lean-toolchain`→`v4.36.0`, Mathlib pin→`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. `lake update`/`lake exe cache get`: 9116/9116 cache-hit, 0 downloaded, no `Mathlib.*` recompiled.
- No `-j`/jobs flag exists on this Lake build (checked `lake --help` / `lake build --help`), so per deming's reminder (seq6279) about parallel-worker RSS spikes, built **one module at a time** in topological import order (computed from the actual `import` graph of all 79 QBP-authored `.lean` files — no cycles), continuing past failures, logging rc/error-count/peak-RSS/wall/disk-avail per module. `FanoSnapshotGen.lean` excluded (its own doc comment: "NOT part of the default aggregator, run deliberately").
- Two `boxrun --gpu --mem-mb 8000` sessions (the first hit its 3600s timeout at module 42/80, resumed for the remaining 38). [`serial_build_results.csv`](serial_build_results.csv), [`module-build-order.txt`](module-build-order.txt).

## Run safety

- **79/79 modules attempted, 52 clean, 27 reporting failures.**
- **No GUARD KILL, no disk-floor breach.** 17 thermal-guard pauses total (Tctl 65–69°C), all resumed, none escalated to a kill. Max peak RSS **5.24 GB** (well under the 8 GB cap). Disk stayed flat at 15 GB free throughout (never approached the 12 GB floor). Total lean build wall time ≈ 4,861s across both sessions.

## The real finding: 27 "failing" modules are only 6 distinct root causes

Deduplicating every log's `error:` lines (excluding the generic `error: build failed` summary line) across all 27 failing modules gives exactly **6 distinct break locations in 5 files** — every other "failing" module is a transitive importer re-surfacing one of these same six upstream errors, not independent new breakage.

| # | File:line | Error | Likely class |
|---|---|---|---|
| 1 | `QBP/Foundations/Breakdown.lean:168` | `` `simp` made no progress `` on `simp only at hk` (right after `congrArg ... h`) | simp/elaboration drift — bare `simp only` (no lemma args) no longer reduces a `congrArg`-produced hypothesis the way it did under v4.30 |
| 2 | `QBP/Foundations/Alternator.lean:98` | `` `simp` made no progress `` on `simp only at h2` (identical idiom, right after `congrArg`) | **Same systemic cause as #1** — independently hit in a second file using the identical `congrArg` + bare `simp only` idiom |
| 3 | `QBP/Foundations/LocaleDynamics.lean:382` | `failed to compile definition, consider marking it as 'noncomputable' because it depends on 'Real.instDivInvMonoid', which is 'noncomputable'` on `def crackU := ... ⊔ nonVac crackV` (uses the literal `1/4 : ℝ`) | Mathlib noncomputability-marking became stricter for `ℝ` division; likely a one-line `noncomputable def` annotation, no statement change |
| 4 | `QBP/Experiments/General3D.lean:136` | `(deterministic) timeout at whnf, maximum number of heartbeats (200000) has been reached` on `congr 1` (in `expectation_azimuthal_invariance`, after `rw [expectation_general, expectation_general]`) | Proof-robustness regression — a term got harder to unify/normalize post-bump; needs either a heartbeat bump or a restructured tactic sequence, not a statement change |
| 5 | `QBP/Experiments/DoubleSlit.lean:135` | `unsolved goals` after `ext <;> simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]` (`coupling_decomposition`) | Named Quaternion component lemmas may have changed signature/normal form; simp no longer fully closes the goal |
| 6 | `QBP/Experiments/DoubleSlit.lean:144` | Identical `unsolved goals` shape, same lemma set, in `coupling_decomposition_real` (the specialized real-ψ version of #5) | **Likely the same root cause as #5**, hit twice because the two theorems share the same proof idiom |

**So the real count is closer to 4 independent root causes** (the `simp`-after-`congrArg` idiom, the `noncomputable` marking, the `whnf` timeout, and the Quaternion-component `simp` set), not 6, since #2 is the same pattern as #1 and #6 is the same pattern as #5. All are statement-neutral by inspection (tactic-script repairs or a `noncomputable` annotation) — none so far requires changing a theorem's actual claim.

**Caveat (first-pass, not final):** Lean stops elaborating a file at its first error, so a file with one reported break may hide further, currently-invisible breaks later in the same file. The true final count is only known after each of these is repaired and the module rebuilt. No fix has been attempted; this table is the complete first-pass measurement, for cartan/deming sign-off before any statement-script change is made.

## Sprint12-Inherited: clean

All 8 Sprint12-Inherited modules (`Bi2Se3`, `Crystallisation`, `Elements`, `Graphene`, `Kitaev`, `Quaternion`, `Sedenion`, `SedenionHessianTraceSq`) built with **0 errors**, including `Sedenion` (which carries the #582 `native_decide` allowlist entry) — no change in behavior there.

## Change history

| Date | Author | Change |
|---|---|---|
| 2026-11-28 | qbp-implementor | v1.0 — first-pass serial-build measurement, 6 distinct break locations / ~4 root causes, no fixes applied |
