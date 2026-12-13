/-
  SigDump — QBP#836. Prints one line per declaration of the imported modules:
      <name> <TAB> <kind> <TAB> <universe params> <TAB> <type, structural print> <TAB> <axioms>
  so a conversion's "no theorem statement changed" claim is a diff of two dumps, not an assertion.
  Counts `sorryAx` and every axiom a declaration depends on (`collectAxioms`).
  usage: lean --run SigDump.lean MODULE...      (LEAN_PATH must reach the modules' oleans)
  Trusted test tooling (ours, never a default target). It imports the oleans it is pointed at;
  the modules it is pointed at are the repository's own (checked clean by the build-exec gate).
-/
import Lean

open Lean

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"

def main (mods : List String) : IO UInt32 := do
  initSearchPath (← Lean.findSysroot)
  let env ← importModules (mods.toArray.map fun m => { module := m.toName }) {} (loadExts := false)
  let mut rows : Array String := #[]
  for m in mods do
    let some idx := env.getModuleIdx? m.toName | do IO.eprintln s!"module {m} not found"; return 1
    for (n, ci) in env.constants.map₁.toList do
      if env.getModuleIdxFor? n == some idx && !n.isInternal then
        let (ax, _) ← Core.CoreM.toIO (collectAxioms n) { fileName := "", fileMap := default } { env := env }
        let axs := (ax.map toString).qsort (· < ·) |>.toList
        rows := rows.push s!"{n}\t{kindOf ci}\t{ci.levelParams}\t{ci.type}\t{axs}"
  for r in rows.qsort (· < ·) do IO.println r
  return 0
