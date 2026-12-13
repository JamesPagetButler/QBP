-- MUST-FAIL: the token `zz/-` makes real Lean see the `#eval` below. A parser that ignored the
-- in-file `notation` would read `zz` then a block comment, and miss it.
notation "zz/-" => (0 : Nat)
def q := zz/-
#eval (1 : Nat)
-- -/
