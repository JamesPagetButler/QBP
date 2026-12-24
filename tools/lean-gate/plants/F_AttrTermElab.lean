-- MUST-FAIL: a hand-written term elaborator.
import Lean
open Lean Elab Term
syntax (name := termxKind) "termx" : term
@[term_elab termxKind] def elabTermx : TermElab := fun _ _ => pure (mkNatLit 1)
