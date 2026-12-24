-- MUST-FAIL: a direct import of a pinned package that is not on trusted_import_roots.
import Plausible
theorem t : 1 = 1 := rfl
