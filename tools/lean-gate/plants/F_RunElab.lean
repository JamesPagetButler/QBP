-- MUST-FAIL: `run_elab` runs TermElabM code at build time.
import Lean
run_elab Lean.logInfo "ran"
