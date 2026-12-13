-- MUST-FAIL: a macro that expands to `run_cmd`.
import Lean
macro "boom" : command => `(run_cmd Lean.logInfo "ran")
