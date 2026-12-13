-- MUST-FAIL: imports an APPROVED module whose `.olean` carries an `[init]` entry; the pre-flight
-- (no code runs) must refuse it, and the marker file must not be written.
import MarkerForged
theorem usesForged : 1 = 1 := rfl
