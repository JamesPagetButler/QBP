-- MUST-FAIL: `@[builtin_init]`.
def act : IO Unit := pure ()
@[builtin_init act] opaque handle : Unit
