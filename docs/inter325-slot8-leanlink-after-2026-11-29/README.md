# inter#325 slot 8 — `leanlink` reconcile, after-state (Lean v4.36.0 / Mathlib `fc4f59e`)

**Status:** gate step (4), per cartan's seq6302/6313 ruling (1→2→4→3-review order; (3) already approved on seq6313). Run against `toolchain/proofs-v4-36-0-bump-build` @ `43e5e0a`.

## Invocation

```
cth lean-link \
  archive/cth-inventory/confluent-trust-inventory-v5_3.v0.3.json \
  proofs/ \
  --base docs/inter325-slot8-leanlink-before-2026-11-28/inventory-base-55c0ada.json \
  -o docs/inter325-slot8-leanlink-after-2026-11-29/report.md
```

`confluent-trust` `main` @ `a59a729` (includes #146's comment-aware namespace/section/mutual fix, same as the before-run's `673dec4` baseline plus that later fix). `--base` is the frozen before-state inventory snapshot cartan asked for (`inventory-base-55c0ada.json`), feeding `leanlink.DetectRegressions` — this is a base *inventory*, not a prior report; the inventory itself was never mutated by the bump (`--update-inventory` not passed, same as the before-run). No Lean/`lake` invocation (`leanlink.WalkCorpus` is a regex parser over the `.lean` source text), so no boxrun needed — exit 0, zero stderr warnings.

## Headline — compared to the before-state

| Class | Before | After | Δ |
|---|---|---|---|
| Proof-bearing anchors examined | 131 | 131 | 0 |
| Theorems found in corpus | 2411 | 2410 | **−1 (explained below)** |
| Proven & wired | 391 | 391 | 0, **list byte-identical** |
| Orphan theorems | 1990 | 1989 | **−1 (same cause)** |
| Stale references | 706 | 706 | 0, **list byte-identical** |
| Sorry-count drift | 0 | 0 | 0 |
| Phantom-theorem (Invariant 5) | 0 | 0 | 0 |
| Awaiting | 0 | 0 | 0 |
| Discharged while open | 0 | 0 | 0 |
| Provenance-kind mismatches | 1 | 1 | 0, same entry (`INSIGHT-octonion-quaternion-branching`/`gammaAut`, QBP#851) |
| **Verification regressions (against `--base`)** | n/a (no `--base` given) | **0** | — |
| Proposed updates | 1 | 1 | 0, same entry (`PROOF-hessian`, QBP#852) — now correctly reads `toolchain=leanprover/lean4:v4.36.0` |

**Every list diffed in full, not just the counts:** the 391-row Proven & wired table, the 706-row Stale references table, the provenance-mismatch entry, and the proposed-update entry are all **byte-identical** to the before-report. Zero verification regressions against the frozen before-inventory.

### The one explained delta: `crackU`

The only change anywhere is `crackU` (`QBP/Foundations/LocaleDynamics.lean`) dropping out of the Orphan theorems list. Diffed both reports' full orphan tables directly — that is the *only* line that differs. Cause: round-1's required toolchain-bump fix changed `def crackU := ...` to `noncomputable def crackU := ...` (signed off, already landed and audited clean). `leanlink`'s regex-based declaration scanner does not recognize a `noncomputable`-prefixed `def` line as a declaration, so `crackU` silently falls out of its scan entirely rather than being reclassified. Not a corpus or inventory regression: `crackU` was never cited by any of the 131 anchors in either state (it was an uncited orphan `def` before, and is simply unscanned now), so no inventory-tracking coverage is lost. Filed as a tool-limitation note, not a gate blocker (see below).

## What this is and isn't

- **Is:** the committed after-state reconcile, diffed line-for-line (not just by count) against the before-snapshot, with the regression check (`--base`) cartan asked for coming back clean.
- **Isn't:** a mutation of the live inventory (no `--update-inventory`); the full gate's remaining step is cartan's final go/merge-readiness call across all four steps.

## Tool note (not a gate blocker, filed for the record)

`leanlink.WalkCorpus`'s declaration-detection regex doesn't match a `def`/`theorem`/`lemma` line prefixed with a modifier keyword like `noncomputable` — confirmed concretely above. Low severity (the declaration simply drops out of scan rather than misclassifying), but worth a fix so a future `noncomputable`-marked declaration that *is* cited by an anchor doesn't silently vanish from coverage. Filed: `JamesPagetButler/confluent-trust#148`.

## Change history

| Date | Author | Change |
|---|---|---|
| 2026-11-29 | qbp-implementor | v1.0 — after-state leanlink reconcile, 0 verification regressions, every list byte-identical to before except the one explained `crackU`/`noncomputable` scanner-coverage drop |
