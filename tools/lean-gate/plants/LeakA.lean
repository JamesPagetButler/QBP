-- MUST-PASS: declares the token `zz/-` (and opens a namespace). Runs in the same import group
-- as LeakB.lean, BEFORE it.
notation "zz/-" => (0 : Nat)
namespace LeakSpace
