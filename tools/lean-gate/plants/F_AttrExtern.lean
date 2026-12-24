-- MUST-FAIL: `@[extern]` binds native code.
@[extern "qbp_native_fn"] opaque nativeFn : Nat → Nat
