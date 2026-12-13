-- MUST-FAIL: a macro that expands to `#eval`.
macro "boom" : command => `(#eval (1 : Nat))
