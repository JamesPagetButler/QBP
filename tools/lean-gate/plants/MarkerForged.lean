-- MUST-PASS (source): clean. But the `.olean` the test puts on the project path is compiled from
-- `forge/MarkerForged.lean`, which has an `initialize` (an olean that does not match its source).
theorem markerThm : 1 = 1 := rfl
