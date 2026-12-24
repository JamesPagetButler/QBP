-- MUST-FAIL: `run_meta` runs MetaM code at build time.
import Lean
run_meta Lean.logInfo "ran"
