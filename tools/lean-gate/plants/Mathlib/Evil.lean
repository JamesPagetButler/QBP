-- MUST-FAIL: a project file may not claim a pinned root (its module name is `Mathlib.Evil`).
theorem t : 1 = 1 := rfl
