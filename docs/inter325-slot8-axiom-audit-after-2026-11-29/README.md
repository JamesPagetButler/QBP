# inter#325 slot 8 — `proofs/` after-axiom-audit (Lean v4.36.0 / Mathlib `fc4f59e`)

**Status:** gate step (1) of cartan's seq6295/6302 ruling, run against `toolchain/proofs-v4-36-0-bump-build` @ `102525e` (rounds 1–4 fixes landed, pass-4 serial rebuild 81/81 clean). Same pipeline as the before-snapshot (`docs/lean-bump-v4.36.0-before-snapshot-2026-11-28.md`): `scripts/gen_lean_axiom_audit.py` → `scripts/LeanAxiomAudit.lean` → `scripts/check_lean_axiom_audit.py`, each `lean --run` through its own `boxrun --gpu --mem-mb 8000 --wait`, `LEAN_NUM_THREADS=1`.

Raw artifacts: [`manifest.json`](data/manifest.json) (11 root args, matching the before-run's 11 roots), [`result.json`](data/result.json) (checker's full error list).

## 1. Checker verdict: **FAILED on 3 distinct findings — none is a new non-standard axiom on any theorem**

| | Before (v4.30.0) | After (v4.36.0) |
|---|---|---|
| Checker verdict | PASSED | **FAILED** (3 finding classes below) |
| Lean scope | 78 project modules | 78 project modules (identical set; not covered: `FanoSnapshotGen`, `QBP.Oracle.FFI`) |
| Non-standard axioms outside allowlist | 0 | **0** (no new one; same single allowlisted entry as before) |
| `sorryAx` | 0 | 0 |
| Vacuous theorems | 0 / 2,705 checked | 0 / 2,703 checked |

### Finding A — `Quot.sound`'s declaring module moved, same digest, in every root
```
standard axioms are not the toolchain's: Quot.sound: axiom=True module=Init.Prelude
fingerprint=068b62...d3c7 (pinned: axiom, Init.Core, 068b62...d3c7)
```
The **fingerprint hash is byte-identical** between before and after — only the *module Lean reports it as declared in* changed, `Init.Core` → `Init.Prelude`, uniformly across all 11 roots. This is a Lean-core relocation between v4.30.0 and v4.36.0, not a project change. `check_lean_axiom_audit.py`'s hardcoded standard-axiom pin table (written against v4.30.0) is stale for this one entry and needs updating to `Init.Prelude` for the new toolchain — a tooling fix, not a proof fix. Not touched yet; holding for cartan's go given this is a checker-script edit, not a `proofs/` change.

### Finding B — the #582 `native_decide` allowlist entry: same single axiom, fingerprint moved
```
NON-STANDARD AXIOM: hessian_traceSq_1152_universal depends on [...ax_1_1]
(allowlist entry for issue #582 does not match: fingerprint b983c08... ≠ pinned 81974184...)
STALE allowlist entry: ... re-pin it in scripts/lean_axiom_allowlist.json
```
`Sprint12-Inherited/SedenionHessianTraceSq.lean` was **never edited** in this bump (confirmed clean on every serial-build pass, rounds 1–4 never touched it). The allowlist's own policy text anticipates exactly this: *"A Lean toolchain bump that renumbers the native axiom, or any edit to a project constant the theorem reaches, makes the entry stale on purpose: re-check it."* The declaration name, its module, and the one axiom it depends on (`hessian_traceSq_1152_universal._native.native_decide.ax_1_1`) are **unchanged** — only the SHA-256 fingerprint (computed over the canonical serialization of the statement/body plus everything it reaches) shifted, consistent with the toolchain itself changing how terms serialize. Per your "the #582 entry... must be unchanged" instruction: the axiom *identity* (name/module/single-entry) is unchanged; the *fingerprint* is not, by the allowlist's own designed-stale rule. Not re-pinned yet — flagging for your call before editing `scripts/lean_axiom_allowlist.json`.

### Finding C — small declaration-count deltas, verified as compiler-artifact, not content loss
| Root | Declarations before | after | Δ | Theorems checked before | after | Δ |
|---|---|---|---|---|---|---|
| QBP | 3325 | 3322 | −3 | 2705 | 2703 | −2 |
| Elements | 37 | 36 | −1 | 12 | 12 | 0 |
| all other 9 roots | — | — | 0 | — | — | 0 |

**Verified, not assumed.** `Elements.lean` (Sprint12-Inherited) was never touched by any fix in this bump, so its −1 isolates the toolchain as the sole variable. Dumping every `Elements`-module declaration name before/after (`data/elements-decls-before-v430.txt` / `-after-v436.txt`) shows the one difference is `checkNobleGases.match_1` — a compiler-generated match-equation auxiliary that Lean's equation compiler no longer emits as a separate declaration under v4.36.0. Doing the same full name-diff for the `QBP` root (`data/qbp-decl-diff.txt`, 3325 vs 3322 names) shows every one of the differences is the same class: `.eq_def`/`.match_N.eq_N`/`.match_N.splitter` auxiliary equation lemmas, `._simp_1_N` simp-proc-generated lemmas, a `._proof_1` auxiliary, and one enum-helper rename (`Causal.toCtorIdx` → `Causal.ctorIdx._impl`) in `CDAlg`, `CDBridge`, `FanoGenesis`, `Octonion32Count`, `QBPHorizonFoundations` — **none of which were edited in this bump**. This confirms the delta is 100% a Lean-version compiler-internals artifact (equation-lemma/simp-proc generation, enum constructor-index naming), not lost or weakened content; the "theorems checked" drop is the same artifact (some of those auto-generated lemmas are Prop-typed).

## 1b. Resolution: both findings fixed per cartan's seq6307 sign-off; gate now PASSES

- **Finding A fixed:** `scripts/check_lean_axiom_audit.py`'s `STD_PINS["Quot.sound"]` updated to `Init.Prelude`, with the pinned fingerprint kept byte-identical and a runtime `assert` added immediately after the dict literal that fails loudly if that fingerprint ever drifts on a future re-pin (so a future bump can't silently change the module AND the fingerprint without the script itself objecting).
- **Finding B fixed:** `scripts/lean_axiom_allowlist.json`'s two #582 entries re-pinned to the observed v4.36.0 fingerprints. Each entry now carries a `repinned` record with the old and new fingerprint side by side, the toolchain/Mathlib pin, and the identity check: `git diff <before-snapshot-commit> -- proofs/Sprint12-Inherited/SedenionHessianTraceSq.lean` is empty (file byte-identical; confirmed both against `ce0ddce` and against the before-worktree's own current HEAD). **Correction to the identity-check wording cartan's seq6307 used:** the single depended-on axiom is `hessian_traceSq_1152_universal._native.native_decide.ax_1_1` (the per-call native-axiom naming used since Lean 4.29), not `Lean.ofReduceBool` (that was the pre-4.29 naming, already corrected once before on this same entry at live-test seq6252/6268) — the allowlist's own `repinned.identity_check` field states the correct name.
- Rerunning `check_lean_axiom_audit.py` with both fixes: **`axiom audit PASSED`** — 0 non-standard axioms outside the allowlist, the allowlist entries report as `ALLOWLISTED` warnings (not errors), coverage/scope identical to the before-snapshot.

**One further, non-blocking artifact found and explained, not fixed (nothing to fix):** with `--build-dir` pointed at this after-tree's full local build output, the checker additionally reports `built but NOT audited: QBP.Oracle.FFI`. This is **not** a toolchain-bump or proof-content issue — `QBP.Oracle.FFI` is "not covered by any default target" in both the before- and after-runs identically (same coverage line, same two names: `FanoSnapshotGen`, `QBP.Oracle.FFI`), exactly as the before-snapshot documents. The difference is that **my own pass-4 serial-build measurement script built `QBP.Oracle.FFI` directly** (it's in the full topological module list scanned from every `.lean` file, not just `@[default_target]` ones), so its `.olean` exists in this local build directory where it never existed in the before-worktree's build output. CI's actual `lake build` (default targets only) would never produce it either way. Confirmed: re-running the checker without `--build-dir` (i.e. against the audit's own in-scope modules only, not cross-checked against my locally-polluted build dir) gives a clean `PASSED` with the identical coverage/not-covered line as the before-snapshot. No source or tooling change needed for this one; noted here only so the record is complete.

## 2. One transient run failure, retried clean (same class as the before-snapshot's own precedent)
`Graphene`'s first audit run SIGSEGV'd inside `boxrun` (core dump in the subshell, zero output). A plain retry of the same args/nonce passed cleanly (26 declarations, 0 non-standard, 11 theorems checked, 0 vacuous) — same nondeterministic-crash class as the before-snapshot's documented `QBP.Foundations.Artin` SIGSEGV (§1, job 2951/2953), not a regression. The retry's `.out` replaces the failed run's in the manifest-referenced output; `AxiomAudit_4.retry.out`/`.stderr` kept alongside for the record.

## 3. What's NOT in this report
- Steps (2) after-ClosureDump, (3) cartan's diff review (incl. the pre-classification this report doesn't attempt), and (4) leanlink reconcile are separate.

## Change history

| Date | Author | Change |
|---|---|---|
| 2026-11-29 | qbp-implementor | v1.0 — after-axiom-audit for inter#325 slot 8, 3 findings reported, none a proof-content regression, none yet acted on |
| 2026-11-29 | qbp-implementor | v1.1 — per cartan's seq6307 sign-off: Findings A/B fixed (checker pin table, allowlist re-pin with side-by-side fingerprints + identity check), gate now PASSES; one further build-dir artifact (`QBP.Oracle.FFI`) found, explained as self-inflicted by my own pass-4 harness, not fixed because nothing needs fixing |
