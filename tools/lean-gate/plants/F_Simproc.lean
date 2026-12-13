-- MUST-FAIL: `simproc` registers MetaM code that runs inside `simp`.
import Lean
simproc myProc (Nat.succ _) := fun _ => pure .continue
