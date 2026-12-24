-- MUST-PASS: a project module that declares notation, imported by NotationUse.lean.
notation:65 a " ⊠⊠ " b => a * b
theorem defThm : (2 ⊠⊠ 3) = 6 := rfl
