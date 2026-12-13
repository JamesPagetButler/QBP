-- MUST-FAIL (architect's marker plant): an `initialize` that writes a marker file when executed.
initialize do
  if let some p ← IO.getEnv "QBP_GATE_MARKER" then IO.FS.writeFile p "Marker initializer ran\n"
theorem markerThm : 1 = 1 := rfl
