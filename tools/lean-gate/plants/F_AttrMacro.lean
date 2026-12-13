-- MUST-FAIL: a hand-written `@[macro]` (computed expansion, not a syntax quotation).
import Lean
syntax (name := macxKind) "macx" : term
@[macro macxKind] def expandMacx : Lean.Macro := fun _ => `(1)
