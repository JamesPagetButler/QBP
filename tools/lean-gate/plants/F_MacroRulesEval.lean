-- MUST-FAIL: `macro_rules` whose rule expands to `#eval`.
syntax "boom" : command
macro_rules | `(boom) => `(#eval (1 : Nat))
