-- MUST-PASS: a plain theorem file (scope commands and `set_option` included).
namespace PlantPass
open Nat
set_option maxHeartbeats 400000 in
theorem two : (1 : Nat) + 1 = 2 := by decide
section
variable (n : Nat)
theorem add_zero' : n + 0 = n := rfl
end
end PlantPass
#print axioms PlantPass.two
#reduce (2 + 2 : Nat)
