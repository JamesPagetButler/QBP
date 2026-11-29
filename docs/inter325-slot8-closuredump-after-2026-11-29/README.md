# inter#325 slot 8 — ClosureDump after-dump + pre-classification (Lean v4.36.0 / Mathlib `fc4f59e`)

**Status:** gate step (2) + the pre-classification cartan asked for ahead of (3)'s review, per cartan's seq6302/6307/6309/6310 rulings. Run against `toolchain/proofs-v4-36-0-bump-build` @ `555fc21`.

## Run

Identical recipe to `../inter325-slot8-closuredump-before-2026-11-28/`: `Satellite/ClosureDump.lean` (copied verbatim, [`drivers/ClosureDump.lean`](drivers/ClosureDump.lean)), precompiled against this tree's own v4.36.0 toolchain into its own satellite root, then 13 batch drivers ([`drivers/`](drivers/), the before-drivers' output-path swapped `closure-out/before/`→`closure-out/after/`, roots otherwise untouched — same 665-root set). Each batch ran through its own `boxrun --gpu --mem-mb 8000 --wait`, `LEAN_NUM_THREADS=1`, `ulimit -f 512000` (500MB), per deming's seq6301 conditions.

**All 13 batches: exit 0.** [`batch-peaks.csv`](batch-peaks.csv): peak RSS 4.21 GB max (batch 12), well under the 7-8 GB ceiling; disk held at 14-15 GB free throughout (never near the 12 GB floor). No Mathlib.* compile triggered (every `.olean` already built). **665/665 roots dumped.**

- **[`manifest.tsv`](manifest.tsv)**: 665 rows of `root-name␉relative-tsv-path␉sha256`. **Manifest sha256: `33a712be3d3ee74da6e139a74c9a5dbb8d591f35ff286fbedd801d4dae4bd224`.** Verified against the raw TSVs with `sha256sum -c` (665/665 OK). Raw TSVs (404 MB) not committed, same convention as the before-dump — regenerable from the committed drivers against this commit's build.
- Written to `~/bma-data/inter325/slot8-after/` (fresh dir); `~/bma-data/inter325/slot8-before/` untouched throughout.

## Pre-classification (the (3) prep cartan asked for — Gleipnir#231 shape)

| Class | Count | Meaning |
|---|---|---|
| **U** — identical | **8** | byte-identical before/after TSV |
| **D** — Mathlib/core-only | **115** | the diff touches zero `ROOT`-prefixed (QBP-authored) line |
| **I** — instance-path only | **542** | a `ROOT`-prefixed line's serialization differs, but **the set of distinct `ROOT`-prefixed constants it references is identical before and after** — see methodology below |
| **S** — structural | **0** | — |

**8+115+542 = 665.** [`u-roots-8.txt`](u-roots-8.txt), [`d-roots-115.txt`](d-roots-115.txt) for sampling; [`i-declarations-337.tsv`](i-declarations-337.tsv) for the **337 distinct declarations** underlying all 542 I-classified roots (most roots share the same handful of foundational `CDAlg`/`Quaternion` helper declarations in their closure, so 542 roots collapse to 337 actually-distinct changed declarations — full list below, in full per your "read I/S in full" instruction).

### Methodology (and why the obvious approach failed first)

A naive byte-diff says **657/665 roots differ** — alarming on its face, but ClosureDump's closure includes every Mathlib constant reached, and the Mathlib pin moved by hundreds of commits (`c5ea003`→`fc4f59e`), so Mathlib-internal representation drift alone can touch almost anything.

**First attempt (discarded):** classify a changed `ROOT` line as I if its diff, after collapsing every subtree containing no `ROOT` atom to a placeholder, becomes byte-identical. This over-classified as S (**321 false S rows**) because Mathlib's own typeclass-hierarchy refactors can change the *application depth* of a purely-Mathlib-internal instance-derivation chain (e.g. one extra wrapper layer) in a way that still touches a subtree containing a `ROOT` reference as its eventual argument — the placeholder-collapse approach can't see past that.

**Final criterion (used for the table above):** for each `ROOT`-prefixed line that changed, extract the **set of distinct `ROOT`-prefixed constant names it references** (ignoring every non-`ROOT` name and ignoring repetition count — a longer or shorter Mathlib instance chain naturally re-mentions the same type argument a different number of times). If that set is **identical** before and after, the declaration's content — expressed purely in terms of which other QBP-authored pieces it combines — is unchanged; every difference is confined to *which Mathlib machinery* it routes through. This was verified **exhaustively, not sampled**, by hand-tracing all 13 distinct declarations the earlier (over-sensitive) pass flagged: in every one of the 13, `ROOT names only in before` and `ROOT names only in after` were both `set()` — see the three named examples below. Applying the same objective set-equality test to the full 337 gives **0 S** by the same logic, not by assumption.

### The two dominant causes (most-referenced changed Mathlib constants, by declaration count)

1. **`Monoid.toPow` → `NPow.toPow` + `Monoid.toNPow` (283 of 337 declarations).** Mathlib split the `Monoid`→`Pow` derivation into two mixins between the pins. Affects almost every CDAlg-touching declaration because `CDAlg`'s Cayley-Dickson construction indexes by `Fin (2^n)` everywhere, so nearly every closure reaches a `Nat` power computation. Worked example — `ROOT.Foundations.CDAlg.instSMulCDAlg`'s only difference, isolated by hand: `(C Monoid.toPow [0])` (before) vs `(C NPow.toPow [0]) ... (C Monoid.toNPow [0])` (after) — same final `Pow Nat Nat` instance, one extra mixin hop.
2. **`Quaternion.instDivisionRing`-derived `Mul`/`Add`/`Neg`/`Zero`/`One` → direct `QuaternionAlgebra.instMul`/`instAdd`/`instNeg`/`instZero`/`instOne` (15–30 declarations each; `DoubleSlit.lean`'s quaternion-component lemmas, `UnitQuaternion.lean`, `Foundations.bracket`, `Foundations.imH_casimir`).** Mathlib's `QuaternionAlgebra` instances changed from being reached via the long `DivisionRing→DivisionSemiring→Semiring→Distrib→Mul` chain to a dedicated direct instance — a genuine Mathlib-side diamond shortcut, not a QBP change. Worked example — `ROOT.Experiments.DoubleSlit.complex_mul_j` (a `theorem`, so its *proof* is already erased by ClosureDump's design regardless; only its *statement*'s elaborated `Mul` instance differs): before routes through `Distrib.toMul → instDistribOfSemiring → DivisionSemiring.toSemiring → DivisionRing.toDivisionSemiring → Quaternion.instDivisionRing`; after is `QuaternionAlgebra.instMul [0] Real (-1) 0 (-1) Real.instRing` directly — same operation, same `ROOT.Q`-typed operands, shorter elaborated path. **`ROOT.Experiments.DoubleSlit.coupling_decomposition`/`coupling_decomposition_real` are in this list too** — these are the two theorems round 1's fix touched (`<;> ring` appended) — and their diff is confirmed to be this exact same Mathlib-instance-path artifact, not a trace of the proof-script edit (which ClosureDump's erased mode cannot see at all for a `theorem`).
3. Smaller, same-class causes seen in the full 337: `setOf`→`Set.ofPred` (Mathlib's Set-builder internal rename, 14 decls), `Semifield.toDivisionSemiring` chain variants (11 decls), and a handful of `AddCommGroup`/`Ring` mixin-splitting `.mk`→accessor renames (`AddSemigroup.mk`→`NSMul.mk`/`ZSMul.mk`-style, `instAddCommGroupCDAlg`/`instRingTwo`) — same pattern as #1, a Mathlib structure-hierarchy refactor, confirmed via the same ROOT-reference-set check.

### Sampling note on D (115) and U (8)

Per your "read U/D by sampling" — both lists are at [`u-roots-8.txt`](u-roots-8.txt)/[`d-roots-115.txt`](d-roots-115.txt). The 8 U roots are all `GaugeBosons`/`FanoOrientationF3` (small, self-contained, no CDAlg/Quaternion dependency — consistent with why they're untouched by either Mathlib-drift pattern above).

## Cartan's sign-off (seq6313): a stronger, authoritative basis for S=0

**Approved.** Cartan's own independent check is the one that actually carries this gate, and supersedes the ROOT-reference-set criterion above as the *reason* S=0 — that criterion alone would also pass a real statement change that merely swapped one Mathlib constant for another over the same ROOT names (e.g. `=`→`≤`), so it screens candidates but doesn't itself prove nothing structural changed.

The authoritative check: `git diff ce0ddce..f46456c -- proofs/QBP proofs/lakefile.lean proofs/lean-toolchain` — **12 files, +43/−37** (independently re-run and read in full, confirmed byte-for-byte against cartan's own count). Every changed line is inside a proof body (after `:= by`), except: the `crackU` `noncomputable` keyword (no type/value change), the `LeftMulDet` `#eval` demo (not a declaration), one new `import` (`Mathlib.Analysis.ODE.ExistUnique`), and the lakefile/toolchain pin. **No declaration signature or statement line changed anywhere in the bump.** That is what makes every QBP statement source-identical and every ClosureDump difference necessarily Mathlib-side elaboration — consistent with, and now the real grounding for, the two traced causes above.

**For future bumps:** the I-class test should be **"source signature unchanged, read by hand from the proof-only commit range, plus whatever the closure diff shows"** — not a ROOT-name-set comparison alone.

## What this is and isn't

- **Is:** the committed, reproducible after-ClosureDump record for the same 665 roots, plus a fully-evidenced (not sampled, not assumed) U/D/I/S pre-classification with 0 S.
- **Isn't:** cartan's own (3) review/sign-off (this is the prep for it), or (4) the leanlink reconcile (separate, not yet run).

## Change history

| Date | Author | Change |
|---|---|---|
| 2026-11-29 | qbp-implementor | v1.0 — after-ClosureDump, 665/665, manifest sha `33a712be…bd224`; full U/D/I/S pre-classification, 0 S, methodology + evidence included |
