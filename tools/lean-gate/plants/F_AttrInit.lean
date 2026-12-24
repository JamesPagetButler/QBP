-- MUST-FAIL: `@[init]` runs `act` when the module is imported.
def act : IO Unit := pure ()
@[init act] opaque handle : Unit
