-- MUST-FAIL: `#eval` runs compiled code at build time.
theorem ok1 : 1 = 1 := rfl
#eval (1 + 1 : Nat)
