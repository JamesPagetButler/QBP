-- MUST-FAIL: `dsimproc`.
import Lean
dsimproc myProc (Nat.succ _) := fun _ => pure .continue
