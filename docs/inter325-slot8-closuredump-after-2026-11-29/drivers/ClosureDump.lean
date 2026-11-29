/-
Gleipnir satellite tool: dump a constant's elaborated closure (E1 of Gleipnir#171, the kill test).

LIMIT (Cartan pin 2): text-identical transfer only; moves no LOCK-0 leg. This is a checker. It
compares two environments; it proves nothing.

`closure_dump root "Prefix" "out.tsv"` walks every constant reachable from `root`:
  * through the **type** of every constant;
  * through the **value** of definitions and opaques (not of theorems: proofs are irrelevant);
  * through inductives' constructors.
It writes one line per constant: `name <TAB> kind <TAB> serialization`, sorted by name.

* The serializer is hand-written (no pretty-printer, no `Expr.hash`), so its output doesn't depend
  on the Lean version's notation or hash function.
* **Proof subterms are erased** to the token `⟨proof⟩` (`Meta.isProof`: a term whose *type is a
  Prop*). By proof irrelevance, two definitions that differ only inside proofs are definitionally
  equal, so a proof refactor in Mathlib is not a change of meaning. Terms in `Type` are never erased,
  so `Decidable`, `DecidableEq` and `Fintype` instances stay in the diff (Cartan seq 657, guard (a));
  `Satellite/ClosureControl.lean` checks both directions.
* **Strict mode** (`closure_dump_strict`, guard (b)) skips the erasure. Its diff is reported as
  information only, never as the kill criterion, so the record shows what the erasure hid. Theorem
  values are not walked in either mode; in strict mode, theorems referenced inside definitions'
  proofs enter the closure through their statements.
* Names starting with `Prefix` are renamed to `ROOT`, so `Gleipnir.Clay.InP` and
  `Satellite.Clay.InP` compare equal when their content is equal. The rename also covers the names in an
  inductive's or constructor's header (#188 R2), and a dump refuses any original name that already starts
  with `ROOT`, so the rename stays injective (#188 H2).
* **Universe parameters are positional** (#188 R1): a `.param` is written as its index in the constant's
  `levelParams`, so `F.{u,v}` and `F.{v,u}` with the same body differ, and renaming parameters doesn't.
* **Fail closed** (#188 H1): a free variable, a metavariable or an unknown universe parameter in a stored
  constant is an error, never a shared token.

Kill criterion (Cartan seq 657): any Type-level constant or any statement differs in the erased dump.
That covers a definition, an instance, a universe or an elaboration (sketch, fidelity check 2).

This file imports only `Lean`, so the same text runs at both pins (v4.30.0 and v4.36.0-rc2).
-/
import Lean

open Lean Meta Elab Command

namespace Satellite.ClosureDump

/-- Rename the compared root prefix to `ROOT`. -/
def renameName (pre : Name) (n : Name) : Name :=
  n.replacePrefix pre `ROOT

/-- 0-based position of `n` in `l`. Written out, so it doesn't depend on a core name that moved between pins. -/
def idxIn (l : List Name) (n : Name) : Option Nat :=
  go l 0
where
  go : List Name → Nat → Option Nat
    | [], _ => none
    | x :: xs, i => if x == n then some i else go xs (i + 1)

/-- The token that marks a term the serializer must not accept. `dump` fails closed if a line contains it
(#188 H1), so a free variable, a metavariable or an unknown universe parameter can never collapse to a
shared token and compare equal. -/
def badTok : String := "(⊥BAD "

/-- Serialize a level. A universe parameter is written as its **0-based position in the constant's
`levelParams`** (#188 R1): instantiation is positional, so `F.{u,v}` and `F.{v,u}` with the same body mean
different things and must differ, while renaming the parameters changes nothing. -/
def lvl (lps : List Name) : Level → String
  | .zero => "0"
  | .succ l => s!"(S {lvl lps l})"
  | .max a b => s!"(max {lvl lps a} {lvl lps b})"
  | .imax a b => s!"(imax {lvl lps a} {lvl lps b})"
  | .param n => match idxIn lps n with
    | some k => s!"(p {k})"
    | none => s!"{badTok}param {n})"
  | .mvar _ => s!"{badTok}level-mvar)"

def bi : BinderInfo → String
  | .default => "d" | .implicit => "i" | .strictImplicit => "s" | .instImplicit => "c"

/-- Serialize `e`. Binder names are dropped (they carry no meaning); de Bruijn indices are kept. -/
partial def ser (pre : Name) (lps : List Name) : Expr → String
  | .bvar i => s!"#{i}"
  | .fvar _ => s!"{badTok}fvar)"
  | .mvar _ => s!"{badTok}mvar)"
  | .sort l => s!"(Sort {lvl lps l})"
  | .const n ls => s!"(C {renameName pre n} [{",".intercalate (ls.map (lvl lps))}])"
  | .app f a => s!"(A {ser pre lps f} {ser pre lps a})"
  | .lam _ t b i => s!"(L{bi i} {ser pre lps t} {ser pre lps b})"
  | .forallE _ t b i => s!"(P{bi i} {ser pre lps t} {ser pre lps b})"
  | .letE _ t v b _ => s!"(Let {ser pre lps t} {ser pre lps v} {ser pre lps b})"
  | .lit (.natVal k) => s!"(N {k})"
  -- `⊥` is escaped inside string literals, so `badTok` can only come from the serializer (Gemini fr1 note).
  | .lit (.strVal s) => s!"(Str {(toString (repr s)).replace "⊥" "\\u{22a5}"})"
  | .mdata _ e => ser pre lps e
  | .proj s i e => s!"(J {renameName pre s} {i} {ser pre lps e})"

/-- Replace every proof subterm by the constant `⟨proof⟩`. -/
def eraseProofs (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun s => do
    if s.isSort then return .continue
    if ← isProof s then return .done (mkConst `«⟨proof⟩») else return .continue)

/-- The kind header, the expressions to serialize, and extra names to walk. Names inside the header are
renamed under the prefix too (#188 R2), so an inductive under the compared prefix compares equal. -/
def kindAndParts (pre : Name) (ci : ConstantInfo) : String × List Expr × List Name :=
  match ci with
  | .axiomInfo v => ("axiom", [v.type], [])
  | .defnInfo v => ("def", [v.type, v.value], [])
  | .thmInfo v => ("thm", [v.type], [])
  | .opaqueInfo v => ("opaque", [v.type, v.value], [])
  | .quotInfo v => ("quot", [v.type], [])
  | .inductInfo v => (s!"ind np={v.numParams} ni={v.numIndices} rec={v.isRec} ctors={v.ctors.map (renameName pre)}",
      [v.type], v.ctors)
  | .ctorInfo v => (s!"ctor {renameName pre v.induct} idx={v.cidx} np={v.numParams} nf={v.numFields}", [v.type], [])
  | .recInfo v => (s!"rec np={v.numParams} ni={v.numIndices} nm={v.numMotives} nmi={v.numMinors} k={v.k}",
      [v.type], [])

/-- Walk the closure of `root` and return the sorted lines. `erase := false` is strict mode. -/
def dump (root pre : Name) (erase : Bool := true) : MetaM (Array String) := do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut queue : Array Name := #[root]
  let mut out : Array String := #[]
  let mut i := 0
  while h : i < queue.size do
    let n := queue[i]
    i := i + 1
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throwError "closure_dump: unknown constant {n}"
    -- #188 H2: the rename to ROOT must be injective, so no original name may already start with ROOT.
    if (`ROOT).isPrefixOf n then
      throwError "closure_dump: {n} already has the ROOT prefix, so the rename would not be injective"
    let (kind, parts, extra) := kindAndParts pre ci
    let mut sers : Array String := #[]
    for e in parts do
      let e' ← if erase then eraseProofs e else pure e
      let s := ser pre ci.levelParams e'
      -- #188 H1: fail closed instead of letting an fvar, mvar or unknown universe collapse to a shared token.
      if (s.splitOn badTok).length > 1 then
        throwError "closure_dump: {n} serialises a free variable, metavariable or unknown universe parameter"
      sers := sers.push s
      for c in e'.getUsedConstants do
        unless seen.contains c || c == `«⟨proof⟩» do queue := queue.push c
    for c in extra do
      unless seen.contains c do queue := queue.push c
    let lps := ci.levelParams.length
    out := out.push s!"{renameName pre n}\t{kind} lps={lps}\t{" | ".intercalate sers.toList}"
  return out.qsort (· < ·)

def writeDump (id : Ident) (pre path : StrLit) (erase : Bool) : CommandElabM Unit := do
  let root ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let lines ← liftTermElabM <| dump root pre.getString.toName erase
  IO.FS.writeFile path.getString ("\n".intercalate lines.toList ++ "\n")
  logInfo m!"closure_dump{if erase then "" else " (strict)"} {root}: {lines.size} constants → {path.getString}"

/-- `closure_dump root "Prefix" "out.tsv"`: write the sorted, proof-erased closure dump of `root`. -/
elab "closure_dump " id:ident pre:str path:str : command => writeDump id pre path true

/-- `closure_dump_strict root "Prefix" "out.tsv"`: the same, without erasing proofs (information only). -/
elab "closure_dump_strict " id:ident pre:str path:str : command => writeDump id pre path false

/-- `closure_compare r₁ "P₁" r₂ "P₂"`: compare two erased closures in one environment. Logs only `EQUAL` or
`DIFF`; the line counts and the first differing name go to stdout. Used by the controls. -/
def compareCmd (a : Ident) (pa : StrLit) (b : Ident) (pb : StrLit) (erase : Bool) : CommandElabM Unit := do
  let ra ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let rb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
  let la ← liftTermElabM <| dump ra pa.getString.toName erase
  let lb ← liftTermElabM <| dump rb pb.getString.toName erase
  let onlyA := la.filter (!lb.contains ·)
  let onlyB := lb.filter (!la.contains ·)
  -- The verdict is the only message (exact, for `#guard_msgs`); the detail goes to stdout.
  if onlyA.isEmpty && onlyB.isEmpty then
    IO.println s!"closure_compare {ra} ~ {rb}: {la.size} constants each"
    logInfo "EQUAL"
  else
    IO.println s!"closure_compare {ra} vs {rb}: {onlyA.size} lines only left, {onlyB.size} only right; first: {(onlyA ++ onlyB)[0]!.takeWhile (· != '\t')}"
    logInfo "DIFF"

elab "closure_compare " a:ident pa:str b:ident pb:str : command => compareCmd a pa b pb true

/-- Strict-mode compare (no erasure): information only, and the controls' non-vacuity check. -/
elab "closure_compare_strict " a:ident pa:str b:ident pb:str : command => compareCmd a pa b pb false

end Satellite.ClosureDump
