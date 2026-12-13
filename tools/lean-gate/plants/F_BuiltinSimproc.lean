-- MUST-FAIL: `builtin_simproc`.
import Lean
builtin_simproc myProc (Nat.succ _) := fun _ => pure .continue
