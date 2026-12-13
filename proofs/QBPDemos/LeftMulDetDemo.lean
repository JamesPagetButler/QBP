/-
  QBPDemos.LeftMulDetDemo — QBP#836. A NON-DEFAULT library (see `lakefile.lean`): never built by the
  CI gate, never imported by a default-target module, and nothing here is evidence. The five demo
  lines below used to be build-time `#eval`s at the end of `QBP/Foundations/LeftMulDet.lean` (moved
  here verbatim, comments included). The determinant identity itself is a theorem in that module.
-/
import QBP.Foundations.LeftMulDet

open QBP.Foundations.LeftMulDet QBP.Foundations.CDAlg MvPolynomial Matrix

#eval demoRows                        -- the concrete 8×8 structure matrix
-- Lean v4.36 instance search no longer nests `Nat.decidableForallFin` under the outer
-- binder (it finds the one-`∀` layer but not `DecidablePred fun i => ∀ j, …`), so the
-- instance it resolved at v4.30 is supplied explicitly, term for term (#synth at v4.30:
-- `Nat.decidableForallFin 8 _ fun a => Nat.decidableForallFin 8 _ fun a_1 =>
-- instDecidableEqRat _ _`).  This is a compiled `#eval` demo, not a proof.
#eval @decide (∀ i j : Fin 8, demoMat i j = octonionLeftMul demoX i j)
  (@Nat.decidableForallFin 8 (fun i => ∀ j : Fin 8, demoMat i j = octonionLeftMul demoX i j)
    (fun a => @Nat.decidableForallFin 8 (fun j => demoMat a j = octonionLeftMul demoX a j)
      (fun a_1 => instDecidableEqRat (demoMat a a_1) (octonionLeftMul demoX a a_1))))  -- true
#eval demoMat.det                     -- 1731891456
#eval N demoX ^ 4                     -- 1731891456  (= 204⁴, matching the theorem)
#eval decide (demoMat.det = N demoX ^ 4)                       -- true
