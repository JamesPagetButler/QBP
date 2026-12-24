-- MUST-PASS, and must be judged WITHOUT LeakA's token: alone, `zz/-` here is `zz` followed by a
-- block comment, so the `#eval` inside it is comment text. If LeakA's token leaked into this
-- file, the parser would see a real `#eval` and REFUSE this file.
def q := zz/-
#eval (1 : Nat)
-/
theorem b : 1 = 1 := rfl
