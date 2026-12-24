-- MUST-FAIL: `[init]` through the `attribute` command instead of `@[...]`.
def act : IO Unit := pure ()
opaque handle : Unit
attribute [init act] handle
