-- MUST-FAIL: `#eval!` (the variant that runs even with `sorry` around).
#eval! (1 + 1 : Nat)
