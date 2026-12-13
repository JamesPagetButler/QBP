-- MUST-FAIL: imports the project module `Marker`, which was not parsed clean. The gate must
-- refuse WITHOUT importing it, so the marker file is never written.
import Marker
theorem usesMarker : 1 = 1 := rfl
