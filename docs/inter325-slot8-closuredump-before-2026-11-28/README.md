# inter#325 slot 8 — ClosureDump before-dump (Lean v4.30.0 / Mathlib `c5ea003`)

**Status:** the proof-erased ClosureDump before-dump for the 665-root slot-8 set (cartan-approved, QBP `75759bd`), per cartan's GO (live-test seq6252) and deming's box clearance/sizing recipe (seq6254).

## Tool

`Satellite/ClosureDump.lean` from `JamesPagetButler/Gleipnir` (the Gleipnir#188 tool), copied verbatim into [`drivers/ClosureDump.lean`](drivers/ClosureDump.lean). It imports only `Lean` (no Mathlib), so the same text runs against both the v4.30.0 before-pin and the v4.36.0 after-pin. Each root is dumped via one `closure_dump <root> "QBP" "<out.tsv>"` elaborator-command line in a driver `.lean` file (there is no CLI/manifest built into the tool itself — see [`drivers/`](drivers/) for the 13 driver files actually run).

## Why 13 batches, not a plain chunking of 665

`QBP`'s 635 cited roots share one library and import cleanly together. The 30 non-`QBP` roots are top-level declarations split across 8 independent `Sprint12-Inherited/*.lean` libraries (`Bi2Se3`, `Crystallisation`, `Elements`, `Graphene`, `Kitaev`, `Quaternion`, `Sedenion`, `SedenionHessianTraceSq`) that were **never designed to be imported together** — the first attempt (`import Graphene` + `import Kitaev` in one driver) failed at the very first batch with `environment already contains 'mulSign' from Graphene`. Fix: one driver file per Sprint12 module (batches 1–8, 1–9 roots each) plus the 635 `QBP.*` roots chunked at 150/batch (batches 9–13, deming's probe-then-size recipe).

## Run record

Probe (50 `QBP.*` roots, run separately to size the rest per deming's seq6254): peak RSS **3,924,556 KB (≈3.83 GB)**, wall 27s — comfortably under the 7,000 MB ceiling deming set, so the planned 150-root chunking was kept as-is (import cost is dominated by the fixed environment load, not by root count).

Full run, [`batch-peaks.csv`](batch-peaks.csv):

| Batch | Roots | Peak RSS | Wall |
|---|---|---|---|
| 1–8 (one per Sprint12 module) | 1–9 each (30 total) | ≈1.47 GB flat | 3s each |
| 9 (QBP, 150) | 150 | 3.93 GB | 58s |
| 10 (QBP, 150) | 150 | 3.94 GB | 58s |
| 11 (QBP, 150) | 150 | 3.94 GB | 69s |
| 12 (QBP, 150) | 150 | 3.97 GB | 117s (thermal-guard pauses, not kills) |
| 13 (QBP, 35) | 35 | 3.95 GB | 31s |

All 13 batches: **exit 0**. All well under the 8,000 MB `boxrun` cap and the 7,000 MB measured-peak ceiling. Disk stayed flat at 31 GB free across every batch (`df` checked after each). A handful of CPU thermal-guard pauses (Tctl 65.2–65.8°C) occurred during batches 11–13; each paused and resumed correctly, no kill.

## Output

- **665/665 roots dumped** (one TSV per root, `<name-with-dots-replaced-by-underscores>.tsv`). Total size **415 MB**, under deming's 2 GB total-output ceiling; largest individual file well under 1 MB, far under the 500 MB `ulimit -f` per-process safety cap.
- **[`manifest.tsv`](manifest.tsv)**: 665 rows of `root-name␉relative-tsv-path␉sha256-of-that-tsv`.
- **Manifest sha256 (the artifact cartan asked for): `c1648d5a442f0cbc0b5ae55bc3860d40781433123899d49198932778e7a300d1`**
- The raw 665 TSVs (415 MB) are **not committed** — regenerable byte-for-byte from the committed driver files + `ClosureDump.lean` against the committed before-snapshot build (`../lean-bump-v4.36.0-before-snapshot-2026-11-28.md`, `4d8721f`); `manifest.tsv`'s per-file sha256 is what the after-diff compares against, not the raw text.

## The `hessian_traceSq_1152_universal` / `native_decide` question (cartan, seq6252)

Cartan's note: *"`hessian_traceSq_1152_universal` is the #582 `native_decide` root, so its closure legitimately carries `Lean.ofReduceBool`... the checklist must show that axiom unchanged."*

**Checked directly: `Lean.ofReduceBool` does not appear anywhere in `hessian_traceSq_1152_universal.tsv`** (263 constants walked, grepped for `ofReduceBool`/`native_decide`/`axiom` — zero hits). This is **by design, not a gap**: `ClosureDump`'s own doc comment (l.9) says it walks "the value of definitions and opaques (**not of theorems**: proofs are irrelevant)". `hessian_traceSq_1152_universal` is itself a `theorem`, so **its own proof body — the only place `native_decide`/`Lean.ofReduceBool` could appear — is never walked, in either erased or strict mode.** ClosureDump proves the *statement* is unchanged; it cannot see, and was never meant to see, the axiom set a proof depends on.

**The axiom-unchanged check cartan asked for is satisfied by the separate axiom-audit**, already run and committed for this same before-state (`../lean-bump-v4.36.0-before-snapshot-2026-11-28.md`): `hessian_traceSq_1152_universal` is the one allowlisted (#582) non-standard-axiom entry, fingerprint-pinned, module+name keyed — that's the record to diff against after the bump, not ClosureDump's output.

## What this is and isn't

- **Is:** the committed, reproducible *before* record for every one of the 665 cartan-approved roots, ready to diff against the identically-structured *after* dump once the v4.36.0 bump itself runs.
- **Isn't:** the `leanlink` reconcile (separate, CTH-side, gated the same way as the root-set re-run) or the axiom/sorry snapshot (separate pipeline, already committed).

## Change history

| Date | Author | Change |
|---|---|---|
| 2026-11-28 | qbp-implementor | v1.0 — before-dump for inter#325 slot 8, 665/665 roots, manifest sha `c1648d5a…00d1` |
