-- MUST-FAIL (addition): `run_tac` runs TacticM code (full IO) at build time.
import Lean
example : True := by run_tac pure (); exact trivial
