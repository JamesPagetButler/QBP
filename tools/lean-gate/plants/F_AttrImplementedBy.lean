-- MUST-FAIL: `@[implemented_by]` swaps the compiled code of a safe definition.
unsafe def impl : Nat := 2
@[implemented_by impl] def spec : Nat := 1
