-- MUST-FAIL: `elab` defines an elaborator (arbitrary TermElabM code at each use).
import Lean
elab "elabx" : term => pure (Lean.mkNatLit 1)
