/-
BuildExecParse — the parser driver of the QBP#836 build-time-execution gate. Derived from
`tools/lean-toolcheck/LeanSubsetParse.lean` (PR #824; that file is not modified). Trusted
toolchain code; run with `lean --run`, never imported.

usage: env -u LEAN_PATH \
         QBP_GATE_CONFIG=<deny_kinds.json> \
         QBP_GATE_PINNED_PATH=<pinned package lib dirs, ':'-separated> \
         QBP_GATE_PROJECT_PATH=<dirs holding oleans of APPROVED project modules, ':'-separated> \
         QBP_GATE_SRC_ROOTS=<source roots, ':'-separated> \
         [QBP_GATE_FILE_TIMEOUT_S=<seconds, default 300>] \
         [QBP_GATE_APPROVED=<file: project modules approved by earlier processes of this run>] \
       lean --run BuildExecParse.lean NONCE FILE...

FILEs are processed in the ORDER GIVEN; a caller lists a project module before every file that
imports it. Every output line is one JSON object carrying NONCE and (except the final `run-done`)
the FILE path. Per FILE: a `header` line, one line per command, any `gate-refusal` lines, then
exactly one `file-done` line. The grader (`check_build_exec.py`) is the verdict of record; the
driver's own verdict (`clean` in `file-done`) exists only to decide which project modules a later
file may import.

SOUNDNESS RULE (QBP#836 rulings, oppenheimer + architect, 2026-12-13):
  NEVER IMPORT — hence never execute an initializer of — A PROJECT MODULE WHOSE OWN SOURCE HAS
  NOT BEEN PARSED CLEAN EARLIER IN THIS SAME RUN.
  * An import whose root is in `trusted_import_roots` (the toolcheck's `ALLOWED_IMPORT_ROOTS`) is a
    pinned package and is trusted, as in LeanSubsetParse.
  * An import whose root is another pinned package (`pinned_closure_roots`, e.g. Plausible) is
    refused when imported DIRECTLY (it is not on the allowlist); such modules may only appear
    transitively, under Mathlib.
  * Any other import is a PROJECT module. It is imported only if it is the module name of an
    EARLIER file of this run whose driver verdict was clean, or is listed in QBP_GATE_APPROVED
    (written by `run_gate.py`, which runs one driver process per import list: it lists only
    modules an earlier process of the same gate run graded clean and that were then built from
    the graded source bytes, sha256-checked). Otherwise the file gets a
    `gate-refusal` and the import is never performed.
  * Before the real import, a PRE-FLIGHT that imports nothing and runs no code reads the
    `.olean` of every project module in the import closure (`readModuleData`) and checks (a) it
    is approved and lies under QBP_GATE_PROJECT_PATH, (b) every pinned-root module it names
    resolves under the toolchain or QBP_GATE_PINNED_PATH, and (c) it carries no `[init]` /
    `[builtin_init]` entry and does not use the module system. (c) is the olean-provenance
    backstop: a clean SOURCE does not prove the `.olean` on disk was built from it.
  * A FILE may not claim a pinned root as its own module name (no `Mathlib.Evil` in the project).

FILE's own code never runs. Commands are parsed WITHOUT elaborating them, with two exceptions,
both of which run only toolchain code and only after checking that every macro and command
elaborator registered for the command's kind comes from a trusted module (`handler_untrusted`
otherwise, and the file fails):
  1. a TOP-LEVEL `namespace`/`section`/`end`/`open`/`set_option`, exactly as LeanSubsetParse;
  2. a token-declaring command (`syntax`, `syntax` abbreviation, `declare_syntax_cat`, `notation`,
     `infix`/`prefix`/`postfix`, `macro`): `notation`/mixfix/`macro` are expanded with Lean's own
     builtin macro, and ONLY the resulting `syntax`/`declare_syntax_cat` commands are elaborated
     (they add parser entries and tokens). `macro_rules` and every other expansion output are
     skipped, so FILE's macros are never registered and never run. Why this exception: the gate
     ALLOWS pure syntax macros (AC1b), and without it the parser would read the rest of FILE with
     a token table real Lean does not use: a token made of `zz` plus a block-comment opener hides an `#eval` behind a fake block
     comment (plant `TokenCommentForge.lean`). LeanSubsetParse did not need this because it
     refused every token-declaring command.

ISOLATION: the post-import `Environment` is cached per exact ordered import list (Mathlib is
imported once per distinct list). Every file starts from that SAME cached value with a FRESH
`Command.State`, parser state and scope stack; nothing one file declares, opens or registers can
reach the next file (plants `LeakA.lean` / `LeakB.lean`).

FAIL CLOSED: a header parse error, a `module` header, an import failure, an exception, or the
per-file wall-clock timeout produces a `gate-refusal` line and `file-done` with `clean: false`.
After a timeout the hung worker cannot be stopped, so every remaining file is refused unprocessed
and the process exits.
-/
import Lean

open Lean Elab Parser

namespace QBPLeanGate.BuildExec

/-! ## Syntax walkers (same as LeanSubsetParse) -/

/-- Every syntax-node kind in `stx` (atoms and identifiers are not nodes). -/
partial def kinds (stx : Syntax) (acc : Std.HashSet Name := {}) : Std.HashSet Name :=
  match stx with
  | .node _ k args => args.foldl (fun a s => kinds s a) (acc.insert k)
  | _ => acc

/-- Nested nodes whose kind is in `cat` (the command category), excluding the root. -/
partial def nestedIn (cat : SyntaxNodeKindSet) (stx : Syntax) (root := true)
    (acc : Array Name := #[]) : Array Name :=
  match stx with
  | .node _ k args =>
    let acc := if !root && cat.contains k then acc.push k else acc
    args.foldl (fun a s => nestedIn cat s false a) acc
  | _ => acc

/-- Attribute names: the kind of each `attrInstance`'s attribute node, and for the generic
`Attr.simple` form its identifier too (`simple:ext`, `simple:init`, …). -/
partial def attrs (stx : Syntax) (acc : Array String := #[]) : Array String :=
  match stx with
  | .node _ k args =>
    let acc :=
      if k == ``Lean.Parser.Term.attrInstance then
        match args[1]! with
        | .node _ ak aargs =>
          if ak == ``Lean.Parser.Attr.simple then acc.push s!"simple:{aargs[0]!.getId}"
          else acc.push ak.toString
        | _ => acc.push "?"
      else acc
    args.foldl (fun a s => attrs s a) acc
  | _ => acc

/-- `set_option` keys anywhere (command, `… in`, tactic and term forms). -/
partial def optKeys (stx : Syntax) (acc : Array String := #[]) : Array String :=
  match stx with
  | .node _ k args =>
    let acc :=
      if k == ``Lean.Parser.Command.set_option || k == ``Lean.Parser.Tactic.set_option ||
          k == ``Lean.Parser.Term.set_option then
        acc.push (args[1]!.getId.toString)
      else acc
    args.foldl (fun a s => optKeys s a) acc
  | _ => acc

/-- Position of the command's first token outside a doc comment. -/
partial def headPos : Syntax → Option String.Pos.Raw
  | .node _ k args =>
    if k == ``Lean.Parser.Command.docComment then none
    else args.foldl (fun r s => r <|> headPos s) none
  | stx@(.atom ..) | stx@(.ident ..) => stx.getPos?
  | _ => none

/-- Option names in tactic configurations (`decide +kernel`, …). -/
partial def configs (stx : Syntax) (acc : Array String := #[]) : Array String :=
  match stx with
  | .node _ k args =>
    let acc :=
      if k == ``Lean.Parser.Tactic.posConfigItem || k == ``Lean.Parser.Tactic.negConfigItem ||
          k == ``Lean.Parser.Tactic.valConfigItem then
        match args.find? (·.isIdent) with
        | some i => acc.push i.getId.toString
        | none => acc.push "?"
      else acc
    args.foldl (fun a s => configs s a) acc
  | _ => acc

/-! ## Macro right-hand sides (AC1b) -/

/-- An antiquotation that splices anything but a plain identifier (`$(f x)`, `$[…]*`, …) cannot
be checked statically, so it makes the right-hand side impure. -/
partial def hasComplexAntiquot : Syntax → Bool
  | stx@(.node _ _ args) =>
    if stx.isAntiquotSplice || stx.isAntiquotSuffixSplice then true
    else if stx.isAntiquot && !stx.getAntiquotTerm.isIdent then true
    else args.any hasComplexAntiquot
  | _ => false

/-- The right-hand sides of every `macro` / `macro_rules` node anywhere in `stx`, as
`(kind of the RHS node, pure?)`. Pure = the RHS is a single syntax quotation (`kind` in `quots`)
whose antiquotations are plain identifiers. A `do` block, a function call, a `$(…)` splice: impure. -/
partial def macroRhs (quots : Std.HashSet Name) (stx : Syntax)
    (acc : Array (Name × Bool) := #[]) : Array (Name × Bool) :=
  match stx with
  | .node _ k args =>
    let judge (acc : Array (Name × Bool)) (rhs : Syntax) : Array (Name × Bool) :=
      let rk := rhs.getKind
      acc.push (rk, quots.contains rk && !hasComplexAntiquot rhs)
    let acc :=
      if k == ``Lean.Parser.Command.macro then
        -- `macro … : cat => rhs`: the last argument is `macroTail` (`: cat => macroRhs`), and
        -- `macroRhs` wraps the right-hand-side term
        let tail := args.back!
        let rhs := tail.getArgs.back!
        if tail.getKind == ``Lean.Parser.Command.macroTail &&
            rhs.getKind == ``Lean.Parser.Command.macroRhs && rhs.getNumArgs == 1 then
          judge acc rhs[0]!
        else acc.push (`unrecognisedMacroShape, false)
      else if k == ``Lean.Parser.Command.macro_rules then
        -- the top-level `| pats => rhs` alternatives only (a `match` INSIDE a quotation is
        -- part of that quotation, not a rule)
        match args.find? (·.getKind == ``Lean.Parser.Term.matchAlts) with
        | some alts => alts[0].getArgs.foldl (fun a alt => judge a alt.getArgs.back!) acc
        | none => acc.push (`noMatchAlts, false)
      else acc
    args.foldl (fun a s => macroRhs quots s a) acc
  | _ => acc

/-! ## Configuration (shared with the grader) -/

structure Config where
  trustedRoots : Std.HashSet Name
  pinnedRoots  : Std.HashSet Name
  denyKinds    : Std.HashSet Name
  denyAttrs    : Std.HashSet String
  quots        : Std.HashSet Name

def jsonKeys (j : Json) (field : String) : Except String (Array String) := do
  match j.getObjVal? field with
  | .ok (.obj kvs) => pure (kvs.toArray.map (·.1))
  | .ok (.arr xs) => xs.mapM fun x => x.getStr?
  | .ok _ => throw s!"config field {field} is neither an object nor an array"
  | .error e => throw e

def loadConfig (path : String) : IO Config := do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let get (f : String) : IO (Array String) := IO.ofExcept (jsonKeys j f)
  let names (xs : Array String) : Std.HashSet Name :=
    xs.foldl (fun s x => s.insert x.toName) {}
  return { trustedRoots := names (← get "trusted_import_roots"),
           pinnedRoots := names (← get "pinned_closure_roots"),
           denyKinds := names (← get "deny_kinds"),
           denyAttrs := (← get "deny_attrs").foldl (·.insert ·) {},
           quots := names (← get "quotation_kinds") }

/-! ## Commands the driver elaborates -/

def scopeKinds : List Name :=
  [``Lean.Parser.Command.namespace, ``Lean.Parser.Command.section, ``Lean.Parser.Command.end,
   ``Lean.Parser.Command.open, ``Lean.Parser.Command.set_option]

/-- Commands that only declare syntax; elaborated by Lean's builtin elaborator. -/
def syntaxDeclKinds : List Name :=
  [``Lean.Parser.Command.syntax, ``Lean.Parser.Command.syntaxAbbrev,
   ``Lean.Parser.Command.syntaxCat]

/-- Token-declaring commands that are builtin macros expanding to `syntax` + `macro_rules`. -/
def syntaxMacroKinds : List Name :=
  [``Lean.Parser.Command.notation, ``Lean.Parser.Command.mixfix, ``Lean.Parser.Command.macro]

/-- Is `d` (a macro or command elaborator) from a trusted module? Declarations compiled into the
`lean` binary and absent from `env` are builtins (trusted); a declaration of the module being
parsed, or of a module whose root is not pinned, is not. -/
def trustedDecl (cfg : Config) (env : Environment) (d : Name) : Bool :=
  match env.getModuleIdxFor? d with
  | some idx =>
    let m := env.header.moduleNames[idx.toNat]!
    cfg.trustedRoots.contains m.getRoot || cfg.pinnedRoots.contains m.getRoot
  | none => !env.contains d

/-- Untrusted macros / command elaborators registered for `k`. -/
def untrustedHandlers (cfg : Config) (env : Environment) (k : Name) : List Name :=
  ((macroAttribute.getEntries env k).map (·.declName) ++
    (Command.commandElabAttribute.getEntries env k).map (·.declName)).filter
    (!trustedDecl cfg env ·)

/-- Elaborate only the syntax declarations in `stx` (see header, exception 2). -/
partial def elabSyntaxOnly (cfg : Config) (stx : Syntax) : Command.CommandElabM Unit := do
  let k := stx.getKind
  if k == nullKind then
    for s in stx.getArgs do elabSyntaxOnly cfg s
    return
  let isDecl := syntaxDeclKinds.contains k
  let isMac := syntaxMacroKinds.contains k
  unless isDecl || isMac do return  -- `macro_rules`, unexpanders, …: never elaborated
  let bad := untrustedHandlers cfg (← getEnv) k
  unless bad.isEmpty do
    throwError m!"handler_untrusted: {k} has untrusted handlers {bad}"
  if isDecl then
    Command.elabCommand stx
  else if k == ``Lean.Parser.Command.notation then
    -- the `syntax` half of Lean's own `elabNotation` (Lean/Elab/Notation.lean); the
    -- `macro_rules` and unexpander halves are skipped. Doc comment and attributes do not affect
    -- the parser and are dropped.
    match stx with
    | `($[$_doc?:docComment]? $[@[$_attrs?,*]]? $attrKind:attrKind
        notation $[: $prec?]? $[(name := $name?)]? $[(priority := $prio?)]? $items* => $_rhs) => do
      let prio ← liftMacroM <| evalOptPrio prio?
      let syntaxParts ← liftMacroM <| items.mapM Command.expandNotationItemIntoSyntaxItem
      let cat := mkIdentFrom stx `term
      discard <| Command.elabSyntax (← `($attrKind:attrKind
        syntax $[: $prec?]? $[(name := $name?)]? (priority := $(quote prio)) $[$syntaxParts]* : $cat))
    | _ => throwError "unsupported `notation` shape"
  else if k == ``Lean.Parser.Command.macro then
    -- the `syntax` half of Lean's own `elabMacro` (Lean/Elab/Macro.lean)
    match stx with
    | `($[$_doc?:docComment]? $[@[$_attrs?,*]]? $attrKind:attrKind
        macro $[:$prec?]? $[(name := $name?)]? $[(priority := $prio?)]? $args:macroArg* : $cat => $_rhs) => do
      let prio ← liftMacroM <| evalOptPrio prio?
      let (stxParts, _) := (← args.mapM Command.expandMacroArg).unzip
      discard <| Command.elabSyntax (← `($attrKind:attrKind
        syntax $[:$prec?]? $[(name := $name?)]? (priority := $(quote prio):num) $[$stxParts]* : $cat))
    | _ => throwError "unsupported `macro` shape"
  else
    -- mixfix (`infix`/`prefix`/`postfix`): Lean's builtin macro rewrites it to `notation`
    match ← liftMacroM (expandMacroImpl? (← getEnv) stx) with
    | some (_, .ok stx') => Command.withMacroExpansion stx stx' (elabSyntaxOnly cfg stx')
    | some (_, .error _) => throwError m!"expanding {k} failed"
    | none => throwError m!"no builtin expander for {k}"

/-! ## Output -/

def strs (xs : Array String) : Json := toJson xs
def names (xs : Array Name) : Json := toJson (xs.map (·.toString))

/-- Cached per ordered import list: the post-import environment (or the refusal reason). -/
abbrev EnvCache := Std.HashMap String (Except String Environment)

def importKey (imps : Array Import) : String :=
  ";".intercalate (imps.toList.map fun i =>
    s!"{i.module}|{i.importAll}|{i.isExported}|{i.isMeta}")

def underAny (dirs : List System.FilePath) (p : System.FilePath) : IO Bool := do
  let rp ← IO.FS.realPath p
  for d in dirs do
    let rd ← IO.FS.realPath d
    let rds := if rd.toString.endsWith "/" then rd.toString else rd.toString ++ "/"
    if rds.isPrefixOf rp.toString then return true
  return false

/-- Pre-flight, no code runs and nothing is imported: walk the PROJECT part of the import closure
by reading each project module's `.olean` directly (`readModuleData`), and check (a) every
project module reached is approved and its `.olean` is under QBP_GATE_PROJECT_PATH, (b) every
pinned-root module it names resolves under the toolchain or the pinned packages, (c) no project
`.olean` carries an `[init]` / `[builtin_init]` entry or uses the module system. Pinned packages
are not descended into. (A first version imported the closure with `loadExts := false` and freed
it with `withImportModules`; the real Mathlib import after that segfaulted, so it was replaced.) -/
unsafe def preflight (cfg : Config) (approved : Std.HashSet Name)
    (trustedDirs projectDirs : List System.FilePath) (imps : Array Import) :
    IO (Option String) := do
  let initExts : List Name := [regularInitAttr.ext.name, builtinInitAttr.ext.name]
  let mut seen : Std.HashSet Name := {}
  let mut todo : List Name := imps.toList.map (·.module)
  repeat
    match todo with
    | [] => break
    | m :: rest =>
      todo := rest
      if seen.contains m then continue
      seen := seen.insert m
      let r := m.getRoot
      let ol ← findOLean m
      if cfg.trustedRoots.contains r || cfg.pinnedRoots.contains r then
        unless ← underAny trustedDirs ol do
          return some s!"pinned-root module {m} resolves outside the pinned packages: {ol}"
      else
        unless approved.contains m do
          return some s!"import closure contains unapproved project module {m}"
        unless ← underAny projectDirs ol do
          return some s!"project module {m} resolves outside QBP_GATE_PROJECT_PATH: {ol}"
        -- the region is deliberately never freed (small, and nothing may outlive a free)
        let (md, _) ← readModuleData ol
        if md.isModule then
          return some s!"project module {m}: its .olean uses the module system (not supported)"
        let n := md.entries.foldl (init := 0) fun n (ext, es) =>
          if initExts.contains ext then n + es.size else n
        if n > 0 then
          return some s!"project module {m} carries {n} [init] entries in its .olean"
        todo := md.imports.toList.map (·.module) ++ todo
  return none

/-- Pre-flight (no code runs), then the real import. -/
unsafe def importChecked (cfg : Config) (approved : Std.HashSet Name)
    (trustedDirs projectDirs : List System.FilePath) (imps : Array Import) :
    IO (Except String Environment) := do
  if let some why ← preflight cfg approved trustedDirs projectDirs imps then
    return .error why
  -- (2) the real import: extensions loaded, pinned initializers run (as LeanSubsetParse).
  try
    enableInitializersExecution
    pure (.ok (← importModules imps {} (loadExts := true)))
  catch e => pure (.error s!"import failed: {e}")

/-- Parse one file from `env` with a fresh command state. Never elaborates FILE's code. -/
unsafe def parseFile (cfg : Config) (nonce : String) (file : String) (input : String)
    (env : Environment) (mps0 : ModuleParserState) (lines0 : Array Json) :
    IO (Array Json × Bool × Nat) := do
  let ictx := mkInputContext input file
  let mut lines := lines0
  let line (fields : List (String × Json)) : Json :=
    Json.mkObj (("nonce", toJson nonce) :: ("file", toJson file) :: fields)
  let some cmdCat := (parserExtension.getState env).categories.find? `command
    | return (lines.push (line [("kind", "gate-refusal"),
        ("reason", "no command category in the imported environment")]), false, 0)
  let opts : Options := {}
  let mut cs : Command.State := Command.mkState env {} opts
  let mut mps := mps0
  let mut n := 0
  let mut clean := true
  repeat
    let scope := cs.scopes.head!
    let pmctx : ParserModuleContext :=
      { env := cs.env, options := scope.opts, currNamespace := scope.currNamespace,
        openDecls := scope.openDecls }
    let before := cs.messages.toList.length
    let (cmd, mps', msgs') := parseCommand ictx pmctx mps cs.messages
    mps := mps'
    let perr := msgs'.toList.drop before |>.any (·.severity == .error)
    cs := { cs with messages := msgs' }
    if isTerminalCommand cmd then break
    n := n + 1
    let k := cmd.getKind
    let pos := ictx.fileMap.toPosition (cmd.getPos?.getD 0)
    let hpos := ictx.fileMap.toPosition ((headPos cmd).getD (cmd.getPos?.getD 0))
    let ks := kinds cmd
    let as := attrs cmd
    let rhs := macroRhs cfg.quots cmd
    let denied : Array String :=
      (ks.toArray.filter cfg.denyKinds.contains |>.map (·.toString)) ++
      (as.filter cfg.denyAttrs.contains)
    let impure := rhs.any (!·.2)
    -- Elaborate scope commands and syntax declarations only, and only when the command is not
    -- itself denied (a denied command fails the file; nothing it declares is needed).
    let mut serr := false
    let mut serrMsg := ""
    let isScope := scopeKinds.contains k
    let isSyn := syntaxDeclKinds.contains k || syntaxMacroKinds.contains k
    if !perr && denied.isEmpty && !impure && (isScope || isSyn) then
      let ctx : Command.Context :=
        { cmdPos := cmd.getPos?.getD 0, fileName := ictx.fileName, fileMap := ictx.fileMap,
          snap? := none, cancelTk? := none }
      let before2 := cs.messages.toList.length
      let act : Command.CommandElabM Unit :=
        if isScope then do
          let bad := untrustedHandlers cfg (← getEnv) k
          unless bad.isEmpty do
            throwError m!"handler_untrusted: {k} has untrusted handlers {bad}"
          Command.elabCommandTopLevel cmd
        else elabSyntaxOnly cfg cmd
      match (← EIO.toIO' ((act ctx).run cs)) with
      | .error e =>
        serr := true
        serrMsg ← (match e with
          | .error _ m => m.toString
          | .internal _ _ => pure "internal exception")
      | .ok ((), s') =>
        cs := s'
        let new := cs.messages.toList.drop before2 |>.filter (·.severity == .error)
        unless new.isEmpty do
          serr := true
          serrMsg ← new.head!.data.toString
    if perr || serr || !denied.isEmpty || impure then clean := false
    lines := lines.push (line [("i", toJson n), ("line", toJson pos.line),
          ("col", toJson pos.column),
          ("head_line", toJson hpos.line), ("head_col", toJson hpos.column),
          ("kind", toJson k.toString),
          ("nested", names (nestedIn cmdCat.kinds cmd)),
          ("kinds", names (ks.toArray.qsort (·.toString < ·.toString))),
          ("attrs", strs as), ("set_option", strs (optKeys cmd)),
          ("config", strs (configs cmd)),
          ("macro_rhs", toJson (rhs.map fun (rk, p) =>
            Json.mkObj [("kind", toJson rk.toString), ("pure", toJson p)])),
          ("driver_denied", strs denied),
          ("parse_error", toJson perr),
          ("scope_error", toJson serr), ("scope_error_msg", toJson serrMsg)])
  return (lines, clean, n)

/-- Run `act` on a dedicated thread; `none` if it has not finished after `ms`. -/
def withTimeout (ms : UInt32) (act : IO α) : IO (Option (Except IO.Error α)) := do
  let work ← IO.asTask (prio := .dedicated) (some <$> act)
  -- the timer sleeps in 100 ms steps and stops once cancelled, so a finished file does not
  -- leave a sleeping thread behind (the runtime waits for those at exit)
  let timer ← IO.asTask (prio := .dedicated) do
    let mut left := ms.toNat
    while left > 0 do
      if ← IO.checkCanceled then return none
      IO.sleep (min left 100).toUInt32
      left := left - min left 100
    return none
  let r ← IO.waitAny [work, timer]
  IO.cancel timer
  match r with
  | .ok (some a) => pure (some (.ok a))
  | .ok none => pure none
  | .error e => pure (some (.error e))

/-- The longest source root that contains `rp` (already a real path). -/
def bestRoot (srcRoots : List System.FilePath) (rp : System.FilePath) :
    IO (Option System.FilePath) := do
  let mut best : Option (Nat × System.FilePath) := none
  for r in srcRoots do
    if (← r.pathExists) then
      let rr ← IO.FS.realPath r
      let rrs := if rr.toString.endsWith "/" then rr.toString else rr.toString ++ "/"
      if rrs.isPrefixOf rp.toString && best.all (·.1 < rrs.length) then
        best := some (rrs.length, rr)
  return best.map (·.2)

/-- Header, module name and import admission (the soundness rule). Main thread, no import. -/
def admitFile (cfg : Config) (approved : Std.HashSet Name) (srcRoots : List System.FilePath)
    (file : String) (emitHeader : Array String → Bool → IO Unit) :
    IO (Except String (String × Array Import × ModuleParserState × Name)) := do
  let input ← IO.FS.readFile file
  let ictx := mkInputContext input file
  let (header, mps, msgs) ← parseHeader ictx
  let imports := headerToImports header
  emitHeader ((imports.filter (·.module != `Init)).map (·.module.toString)) msgs.hasErrors
  if msgs.hasErrors then return .error "header parse error"
  if !header.raw[0]!.isNone then
    return .error "`module` header (module system) is not supported by the gate"
  let rp ← IO.FS.realPath file
  let some root ← bestRoot srcRoots rp | return .error "file is under no QBP_GATE_SRC_ROOTS entry"
  let modName ← moduleNameOfFileName rp (some root)
  let r0 := modName.getRoot
  if cfg.trustedRoots.contains r0 || cfg.pinnedRoots.contains r0 then
    return .error s!"project file claims the pinned root {r0} ({modName})"
  for i in imports do
    let r := i.module.getRoot
    if cfg.trustedRoots.contains r then continue
    if cfg.pinnedRoots.contains r then
      return .error s!"imports pinned package module {i.module} whose root is not on trusted_import_roots"
    if !approved.contains i.module then
      return .error s!"imports unapproved project module {i.module}"
  return .ok (input, imports, mps, modName)

end QBPLeanGate.BuildExec

open QBPLeanGate.BuildExec in
unsafe def main (args : List String) : IO UInt32 := do
  let nonce :: files := args
    | IO.eprintln "usage: BuildExecParse NONCE FILE..."; return 2
  let need (v : String) : IO String := do
    let some x ← IO.getEnv v | throw (IO.userError s!"{v} is not set")
    pure x
  let cfg ← loadConfig (← need "QBP_GATE_CONFIG")
  let pinned := System.SearchPath.parse (← need "QBP_GATE_PINNED_PATH")
  let project := System.SearchPath.parse ((← IO.getEnv "QBP_GATE_PROJECT_PATH").getD "")
  let srcRoots := System.SearchPath.parse (← need "QBP_GATE_SRC_ROOTS")
  let timeoutS := ((← IO.getEnv "QBP_GATE_FILE_TIMEOUT_S").bind String.toNat?).getD 300
  let timeoutMs : UInt32 := (min (timeoutS * 1000) 4000000000).toUInt32
  -- Toolchain library FIRST (as PR #829's auditor), then the pinned packages, then the project
  -- oleans: no project directory can supply `Init` or shadow a pinned module.
  let tcLib ← getLibDir (← getBuildDir)
  searchPathRef.set ([tcLib] ++ pinned ++ project)
  let trustedDirs := tcLib :: pinned
  let emit (j : Json) : IO Unit := do
    IO.println j.compress
    (← IO.getStdout).flush
  let base (file : String) (fields : List (String × Json)) : Json :=
    Json.mkObj (("nonce", toJson nonce) :: ("file", toJson file) :: fields)
  let refuse (file reason : String) : IO Unit := do
    emit (base file [("kind", "gate-refusal"), ("reason", toJson reason)])
    emit (base file [("kind", "file-done"), ("clean", toJson false), ("commands", toJson 0)])
  let mut cache : EnvCache := {}
  -- Approved project modules from EARLIER driver processes of the same gate run (one process per
  -- import list, `run_gate.py`): one module name per line. The orchestrator writes it only with
  -- modules the grader cleared and it then built from the same source bytes (sha256-checked).
  let mut approved : Std.HashSet Name := {}
  if let some ap ← IO.getEnv "QBP_GATE_APPROVED" then
    for l in (← IO.FS.readFile ap).splitOn "\n" do
      let m := l.trimAscii.toString
      unless m.isEmpty do approved := approved.insert m.toName
  let mut timedOut := false
  let mut nClean := 0
  for file in files do
    if timedOut then
      refuse file "not processed: an earlier file timed out"
      continue
    let emitHeader (imps : Array String) (perr : Bool) : IO Unit :=
      emit (base file [("kind", "header"), ("imports", toJson imps), ("parse_error", toJson perr)])
    let adm ← (admitFile cfg approved srcRoots file emitHeader).toBaseIO
    let (input, imports, mps, modName) ← match adm with
      | .error e => refuse file s!"exception before import: {e}"; continue
      | .ok (.error why) => refuse file why; continue
      | .ok (.ok r) => pure r
    -- Environment for this exact ordered import list (cached).
    let key := importKey imports
    let mut envE : Except String Environment := .error "unset"
    if let some e := cache[key]? then
      envE := e
    else
      match ← withTimeout timeoutMs (importChecked cfg approved trustedDirs project imports) with
      | none =>
        timedOut := true
        envE := .error s!"timeout: import did not finish within {timeoutS} s"
      | some (.error e) => envE := .error s!"exception during import: {e}"
      | some (.ok e) =>
        envE := e
        cache := cache.insert key e
    let env ← match envE with
      | .ok env => pure env
      | .error why => refuse file why; continue
    -- Parse on a worker thread, bounded by the per-file timeout.
    match ← withTimeout timeoutMs (parseFile cfg nonce file input env mps #[]) with
    | none =>
      timedOut := true
      refuse file s!"timeout: parsing did not finish within {timeoutS} s"
    | some (.error e) => refuse file s!"exception while parsing: {e}"
    | some (.ok (lines, clean, n)) =>
      for l in lines do emit l
      if clean then
        approved := approved.insert modName
        nClean := nClean + 1
      emit (base file [("kind", "file-done"), ("clean", toJson clean),
                       ("module", toJson modName.toString), ("commands", toJson n)])
  -- resident memory split (Linux): file-backed pages are the mmapped .oleans, shared with
  -- the page cache; anonymous pages are what the cached environments really cost
  let status ← try IO.FS.readFile "/proc/self/status" catch _ => pure ""
  let field (k : String) : String :=
    ((status.splitOn "\n").find? (·.startsWith k)).map (fun l => (l.drop k.length).trimAscii.toString)
      |>.getD "?"
  emit (Json.mkObj [("nonce", toJson nonce), ("kind", "run-done"),
                    ("files", toJson files.length), ("clean", toJson nClean),
                    ("groups", toJson cache.size),
                    ("rss_anon", toJson (field "RssAnon:")), ("rss_file", toJson (field "RssFile:")),
                    ("vm_hwm", toJson (field "VmHWM:"))])
  -- A timed-out worker may still be running; do not wait for it.
  if timedOut then IO.Process.exit 1
  return 0
