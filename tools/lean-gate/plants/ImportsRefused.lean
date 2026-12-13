-- MUST-FAIL (orchestrator order plant): imports F_Eval, which the grader refuses. run_gate.py must
-- refuse this file and never run or build it; the driver alone refuses it as an unapproved import.
import F_Eval
theorem importsRefused : 1 = 1 := rfl
