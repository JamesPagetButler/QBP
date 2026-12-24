import Lake
open Lake DSL

-- Mathlib pin (foundations rebuild Phase 0, housekeeping item §2 in discovery
-- response action items): pinned to the SHA already resolved in
-- proofs/lake-manifest.json so `lake update` is reproducible across machines.
-- This SHA is a Mathlib `v4.36.0`-compatible commit, compatible with toolchain
-- `leanprover/lean4:v4.36.0` (see proofs/lean-toolchain). Bumped from
-- `c5ea00351c28e24afc9f0f84379aa41082b1188f` (v4.30.0) per inter#325 slot 8. To bump:
-- 1. update this @ "<sha>" to a known-good Mathlib STABLE tag (per #489 cadence),
--    2. run `lake update`, 3. `lake exe cache get`, 4. verify zero-sorry rebuild
--    + `#print axioms` audit before merge.
require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

package «QBPProofs» where
  -- Package configuration

@[default_target]
lean_lib «QBP» where
  roots := #[`QBP]

-- Sprint 12 inherited Lean corpus (folded from archive/lean-project/ per #81 PR8).
-- These files were authored on toolchain v4.18.0; this Lake project is v4.30.0.
-- Toolchain migration is the work — see paper/Sprint12-Inherited-Reconciliation.md.
-- Original package: «qbp»; renamed to «QBPSprint12» to avoid collision with «QBP» above.
-- #482: promoted to @[default_target] so the CI `lake build` actually compiles this
-- corpus — it previously did NOT (only «QBP» was default), which is why native_decide
-- survived un-gated here. Now CI-verified. NOTE: the sedenion kernel `decide`s add
-- ~1–2 min to the build (Sedenion ~77s); one theorem (Tr(H²)) retains native_decide
-- per the documented #582 exception.
@[default_target]
lean_lib «QBPSprint12» where
  srcDir := "Sprint12-Inherited"
  roots := #[`Bi2Se3, `Crystallisation, `Elements, `Graphene, `Kitaev, `Quaternion, `Sedenion, `SedenionHessianTraceSq]

-- #836: demos that used to be build-time `#eval`s inside default-target modules. NOT a default
-- target (no @[default_target]): the CI gate builds none of it, no default-target module may import
-- it (the build-execution gate refuses that), and nothing in it is evidence. If CI builds it at all,
-- it is a separate, non-gating, informational job with its own workspace (no shared oleans).
lean_lib «QBPDemos» where
  srcDir := "QBPDemos"
  roots := #[`Sprint12Demos, `LeftMulDetDemo]

-- Phase 4d: Float oracle executable for differential testing.
-- @[default_target] (#646): CI runs bare `lake build`, which compiles only the
-- default targets. Without this, the oracle corpus (Main + FloatCompute) was
-- compiled by nothing in CI — a broken proof there would ride green (the #625
-- build-invisibility class). Marking it default makes CI compile it; the #625
-- build-visibility gate then sees it as visible.
@[default_target]
lean_exe «oracle» where
  root := `QBP.Oracle.Main

-- SI conversion test vector generator. @[default_target] (#646): same rationale —
-- CI now compiles the gen_test_vectors corpus (GenTestVectors + Units.Oracle).
@[default_target]
lean_exe «gen_test_vectors» where
  root := `QBP.Units.GenTestVectors
