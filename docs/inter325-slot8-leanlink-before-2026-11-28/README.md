# inter#325 slot 8 — `leanlink` reconcile, before-state (Lean v4.30.0 / Mathlib `c5ea003`)

**Status:** the gate item deming named at live-test seq6273 ("leanlink reconcile, then cartan's go") before the v4.36.0 bump itself can start.

## Tool

`cth lean-link <inventory.json> <lean-corpus-root>` (confluent-trust `cmd/cth/leanlink.go`, `internal/leanlink`). Unlike `cited-roots`/ClosureDump, this does **not** invoke Lean or `lake` at all — `leanlink.WalkCorpus` is a regex-based parser over the `.lean` source text, so the run is a lightweight Go CLI call with no compile, no boxrun needed.

## Invocation

```
cth lean-link \
  archive/cth-inventory/confluent-trust-inventory-v5_3.v0.3.json \
  proofs/ \
  -o docs/inter325-slot8-leanlink-before-2026-11-28/report.md
```

Run from a fresh build of `confluent-trust` `main` @ `673dec4` (includes both #143 cited-roots FQ resolution and #145's schema fix, so `store.LoadInventory` validates the live inventory cleanly — no bypass wrapper needed, unlike the provisional pre-merge cited-roots run). Corpus root is QBP's `proofs/` at the same commit as the ClosureDump before-dump (`69130bb`). Exit 0, zero stderr warnings (no unbalanced namespace/section/mutual nests per #146's check).

## Headline (the before-state baseline)

| Class | Count |
|---|---|
| Proof-bearing anchors examined | 131 |
| Theorems found in corpus | 2411 |
| Proven & wired | 391 |
| Orphan theorems (in corpus, no anchor reference) | 1990 |
| Stale references | 706 |
| Sorry-count drift | 0 |
| Phantom-theorem (Invariant 5) | 0 |
| Awaiting | 0 |
| Discharged while open | 0 |
| Provenance-kind mismatches | 1 |
| Verification regressions (no `--base` given — trivially 0) | 0 |
| Proposed updates | 1 |

## What's pre-existing, not new

- **706 stale references / the bulk of the 1990 orphans:** the same proof_file/citation-mismatch class cartan already flagged on the cited-roots run (live-test seq6178/slot-8 cited-roots README) — an anchor cites a name that isn't in the file its own `proof_file` points to. Not a tool gap, not introduced by this run; this is the before-state count so the after-diff can confirm the bump introduces **no new** instances of this class.
- **1 provenance-kind mismatch** (`INSIGHT-octonion-quaternion-branching` / `gammaAut`: `provenance_kind: proof` but `gammaAut` is a `def`, not a theorem/lemma) — pre-existing inventory metadata issue, orthogonal to the toolchain bump.
- **1 proposed update** (`PROOF-hessian`: populate a missing verification record) — not applied (no `--update-inventory` passed); this run is read-only reconnaissance, not a mutation.

Orphan theorems are expected and not itself a finding: most of the corpus's 2411 theorems simply aren't cited by any of the 131 proof-bearing CTH anchors (anchors only cite named claims; the rest of the corpus is free to exist without inventory coverage).

## What this is and isn't

- **Is:** the committed before-state reconcile baseline, same role as the axiom-audit snapshot and the ClosureDump before-dump. `--base` takes a base *inventory* (for `leanlink.DetectRegressions`), not a prior report — since this run didn't mutate the inventory (no `--update-inventory`), the inventory itself is unchanged by the bump, so the after-run's verification-regression class is expected to stay 0; the real diff after the bump is this table's Proven/Orphan/Stale/Drift/Phantom counts against the after-run's, read by eye against this committed before snapshot.
- **Isn't:** a mutation of the inventory (no `--update-inventory`), and isn't the axiom/sorry audit or ClosureDump (separate, already-committed pipelines).

## Change history

| Date | Author | Change |
|---|---|---|
| 2026-11-28 | qbp-implementor | v1.0 — before-state leanlink reconcile, 131 anchors / 2411 theorems, exit 0, report sha `9bf8d44968ade58ab7649b81368b00db95f535b047e8e7d43f21b20aead5c85e` |
