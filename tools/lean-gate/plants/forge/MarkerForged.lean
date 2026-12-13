-- NOT a plant input: the source the test compiles to `MarkerForged.olean` (see MarkerForged.lean).
initialize do
  if let some p ← IO.getEnv "QBP_GATE_MARKER" then IO.FS.writeFile p "MarkerForged initializer ran\n"
theorem markerThm : 1 = 1 := rfl
