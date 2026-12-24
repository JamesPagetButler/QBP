-- MUST-FAIL: `run_cmd` runs CommandElabM code (full IO) at build time.
import Lean
run_cmd Lean.logInfo "ran"
