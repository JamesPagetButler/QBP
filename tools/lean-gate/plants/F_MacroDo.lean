-- MUST-FAIL: a macro whose right-hand side is computed (`do`), not a syntax quotation.
macro "boom" : term => do let x ← `(1); pure x
