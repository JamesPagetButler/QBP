-- MUST-FAIL: `simproc_decl`.
import Lean
simproc_decl myProc (Nat.succ _) := fun _ => pure .continue
