/-
TOOLCHECK KL02 — KNOWN LIMIT (report-only, version probe): elaborator `decide` gets
STUCK on `Fin.foldl` on the current pins.

On v4.30.0, `Fin.foldl`'s inner loop is well-founded (irreducible by default), so
`decide` reports "did not reduce to `isTrue` or `isFalse`". `decide +kernel` and the
structural `simp [Fin.foldl_succ]` both work (tests/T18_FinFold.lean). Upstream:
lean4#14267 (v4.33.0) makes `Fin.foldl` reduce in the kernel, and lean4#14554 (v4.35.0)
splits its type-theoretic and runtime implementations. So on the #723 target this probe
is EXPECTED to report "CHANGED" — which then confirms those items landed as described.
It never fails the suite.

CLOSED on v4.36.0 / Mathlib fc4f59e (QBP#824 re-read, qbp-architecture issuecomment-7286284211):
`decide` now succeeds (Lean exits 0) — lean4#14267/#14554 landed as predicted above, between
v4.30.0 and here. Kept as a report-only probe (not promoted to `tests/`), since it still exists
to say so if a future bump ever makes `Fin.foldl` irreducible again.

TOOLCHECK-EXPECT: known-limit lean-ok
-/

namespace QBPToolcheck.KL02

/-- Stuck on v4.30.0 (elaborator `decide`). -/
theorem foldl_by_decide : Fin.foldl 8 (fun a i => a + i.val) 0 = 28 := by decide

end QBPToolcheck.KL02
