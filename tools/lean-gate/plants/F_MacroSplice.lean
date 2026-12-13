-- MUST-FAIL: a quotation with a computed splice `$(...)` cannot be checked statically.
import Lean
macro "boom" : term => `($(Lean.mkIdent `x))
