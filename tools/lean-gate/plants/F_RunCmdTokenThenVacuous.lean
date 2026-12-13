-- MUST-FAIL (PR #829 Gemini r4 finding 1 shape): a mid-file `run_cmd` that could register a
-- token, followed by a vacuous theorem. The `run_cmd` alone fails the file.
import Lean
run_cmd Lean.logInfo "would register a token here"
theorem hidden : True := trivial
