-- MUST-FAIL: `elab_rules`.
import Lean
syntax "elabr" : term
elab_rules : term | `(elabr) => pure (Lean.mkNatLit 1)
