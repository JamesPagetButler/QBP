-- MUST-PASS (AC1b): pure syntax macros and notation, declared AND used in the same file.
declare_syntax_cat qbpcat
syntax "qbptok" : qbpcat
notation:65 a " ⊞⊞ " b => a + b
infixl:65 " +++ " => HAdd.hAdd
prefix:max "√√" => Nat.succ
postfix:max "!!!" => Nat.succ
macro "twice " x:term : term => `($x + $x)
syntax "thrice " term : term
macro_rules | `(thrice $x) => `($x + $x + $x)
theorem use1 : (1 ⊞⊞ 2) = 3 := rfl
theorem use2 : (1 +++ 2) = 3 := rfl
theorem use3 : √√ 1 = 2 ∧ 1 !!! = 2 := ⟨rfl, rfl⟩
theorem use4 : twice 2 = 4 ∧ thrice 1 = 3 := ⟨rfl, rfl⟩
