-- MUST-FAIL (addition): `#guard` evaluates its condition with compiled code, like `#eval`.
#guard (1 + 1 : Nat) == 2
