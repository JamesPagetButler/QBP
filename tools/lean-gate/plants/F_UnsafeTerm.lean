-- MUST-FAIL (addition): an `unsafe` term block (an escape hatch to unsafe code from safe code).
def u : Nat := unsafe (1 : Nat)
