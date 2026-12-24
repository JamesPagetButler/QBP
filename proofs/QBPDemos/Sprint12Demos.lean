/-
  QBPDemos.Sprint12Demos — QBP#836. A NON-DEFAULT library (see `lakefile.lean`): never built by the
  CI gate, never imported by a default-target module, and nothing here is evidence. These are the
  compiled demo prints that used to be build-time `#eval`s inside default-target modules; build-time
  execution there is banned (issue #836, beekeeper decision 2026-11-25).
-/
import Elements

#eval aufbauOrder.length          -- expect: sufficient for 118 elements
