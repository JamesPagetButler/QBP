# inter#325 slot 8 — `proofs/` before-snapshot (Lean v4.30.0 / Mathlib `c5ea003`)

**Status:** before-state record for the QBP#723 hygiene bump (`lean-version-cadence.md`), executed as inter#325 slot 8. Taken on a genuine cold rebuild at `origin/master` `ce0ddce`, per `~/Documents/inter` live-test bus seq6180/6187/6209/6220 (deming). This is the record §4.2 step 4–5 of `docs/lean-version-cadence.md` asks a bump PR to carry; it is captured here, ahead of the bump itself, so the ClosureDump before-dumps (still gated on confluent-trust#143/#145) have a fixed, committed baseline to diff against.

## 1. Build provenance

- **Toolchain / Mathlib pin:** `leanprover/lean4:v4.30.0`, Mathlib `c5ea00351c28e24afc9f0f84379aa41082b1188f` — unchanged by this snapshot; this is the *before* side of the bump.
- **Source commit:** `origin/master` `ce0ddce`.
- **Build:** genuine cold rebuild (`.lake` deleted, `lake-manifest.json` kept as committed — no `lake update`, so the pin never moved; `lake exe cache get`; then 81 targets built serially, one `lake build <target>` process at a time, `LEAN_NUM_THREADS=1`, under `boxrun --wait --gpu --mem-mb 8000`). Full per-target exit/peak-RSS/wall-time table: [`serial_build_peaks.csv`](lean-bump-v4.36.0-before-snapshot-2026-11-28-data/serial_build_peaks.csv). All 81 targets: exit 0.
  - Max single-module peak RSS: `QBP.Foundations.FanoGenesis`, 5,976,276 KB (≈5.83 GB) — the box-safety cap basis for the v4.36.0 rebuild.
  - Slowest by wall time: `QBP.Foundations.Alternator`, 466 s (peak 5.1 GB).
  - One transient `lake build QBP.Foundations.Artin` SIGSEGV (`ArtinTrace.lean`, job 2951/2953, exit 139) on a prior attempt, confirmed nondeterministic by a plain retry (deming's bounded 2-step diagnostic, live-test seq6210/6211/6213/6214) — not a regression, not reproduced on this build.

## 2. Axiom / sorry / vacuity audit

Run via the repo's own Lean-enumerated audit pipeline (`scripts/gen_lean_axiom_audit.py` → `scripts/LeanAxiomAudit.lean` → `scripts/check_lean_axiom_audit.py`), the same mechanism `lean-foundations.yml`'s `lake build (zero errors)` / axiom-audit job runs in CI — i.e. this is the `#check`/`#print axioms`/sorry-count snapshot in its mechanized, Lean-decided form, not a hand-picked sample.

Raw artifacts: [`manifest.json`](lean-bump-v4.36.0-before-snapshot-2026-11-28-data/manifest.json) (11 root args), [`result.json`](lean-bump-v4.36.0-before-snapshot-2026-11-28-data/result.json) (full per-declaration audit).

| | Result |
|---|---|
| **Checker verdict** | **PASSED** (`checker_exit=0`) |
| **Lean scope** | 78 project modules Lean actually loaded for the default targets (coverage/AC3 cross-check); not covered by any default target: `FanoSnapshotGen`, `QBP.Oracle.FFI` |
| **Declaration audits** | 3,689 (overlapping roots counted per root; 3,325 in the `QBP` root alone, 66 modules) |
| **Non-standard axioms** | **0** outside the pre-existing, fingerprint-pinned allowlist entry |
| **Allowlisted (issue #582)** | `hessian_traceSq_1152_universal` (module `SedenionHessianTraceSq`) — `native_decide` fingerprint, pinned by module+fingerprint, pending #582 |
| **`sorryAx` occurrences** | **0** across all 11 run logs — zero sorries in the entire built corpus |
| **Vacuity check** (Prop-typed constants reducing to `True`) | 2,705 theorems checked across all roots, **0 vacuous, 0 undecided** |
| **Hurwitz axiom retirement (QBP#589)** | Confirmed holding: `QBP.Foundations.Hurwitz`'s 8 declarations all carry exactly `{propext, Classical.choice, Quot.sound}` — no `hurwitz_classification` |

**Reading this table against `docs/lean-version-cadence.md` §3:** G1 (zero-error build) and G3 (axiom audit ⊆ standard three, modulo the one named #582 exception) both hold on this before-state. G2/G4 are not re-derived here (foundations-standard token gate and PA-reconcile are CI-only checks against source, unaffected by a toolchain-pin snapshot).

## 3. What this snapshot is and isn't

- **Is:** the committed, reproducible *before* baseline for inter#325 slot 8 — a genuinely cold v4.30.0/`c5ea003` build and its full axiom/sorry/vacuity audit, to diff the *after* (v4.36.0/`fc4f59e5`) snapshot against once the bump itself runs.
- **Isn't:** the ClosureDump before-dumps (separate, root-set-driven, still gated on confluent-trust#143 FQ-name resolution + confluent-trust#145 schema fix per live-test seq6220's gate list) or the CTH `cth lean-link` reconcile (same gate).
- **Excluded from this baseline's root set, by design:** the ~75 QBP#848 AC4 anchors whose cited Lean names don't resolve in their own declared `proof_file` on master, before any bump — no ClosureDump can cover them on either side, so the bump neither causes nor hides that finding (deming/cartan ruling, live-test seq6180/6184).

## Change history

| Date | Author | Change |
|---|---|---|
| 2026-11-28 | qbp-implementor | v1.0 — before-snapshot for inter#325 slot 8, taken on the cold v4.30.0/`c5ea003` rebuild at `ce0ddce` |
