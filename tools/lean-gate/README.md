# `tools/lean-gate/`: build-time execution gate (QBP#836)

A default-target Lean module must not run code while it is built. This gate checks that with
**Lean's own parser** (pinned toolchain), before anything is built, and a Python grader gives the
verdict.

| File | Role |
|---|---|
| `BuildExecParse.lean` | Driver. `lean --run BuildExecParse.lean NONCE FILE...`. Parses every FILE (in the order given) **without elaborating it** and prints one JSON line per command: kind, position, nested command kinds, every syntax-node kind (including inside syntax quotations), attribute names, macro right-hand sides. Every line carries NONCE and FILE. Derived from `tools/lean-toolcheck/LeanSubsetParse.lean` (PR #824), which is not modified. |
| `check_build_exec.py` | Grader, the verdict of record. Exit 1 with one `file:line: reason` per offence. |
| `deny_kinds.json` | The deny list (syntax kinds, attributes), the trusted import roots, the quotation kinds. Every entry says how its name was found. |
| `plants/` + `plants/manifest.json` | Must-fail and must-pass plants with their expected verdicts. |
| `test_check_build_exec.py` | pytest: the real driver on every plant, plus grader unit tests and grader mutants that must be killed. |
| `run_gate.py` | Orchestrator over the real default targets: one driver process per import list, dependency order, build each module only after the grader clears it (see below). |
| `test_run_gate.py` | pytest: orchestrator unit tests and real runs on small fake projects made of plants. |

## What it proves

For each FILE the grader passes: no command of the file is `#eval` (any variant), `#guard`,
`run_cmd`/`run_elab`/`run_meta`/`run_tac`, `initialize`/`builtin_initialize`, `elab`/`elab_rules`,
a simproc declaration, an `unsafe` declaration or term, and no attribute is `init`,
`builtin_init`, `implemented_by`, `extern`, or an elaborator / macro / parser / delaborator
attribute; this holds also inside syntax quotations, so a macro that expands to one is refused.
`syntax`, `declare_syntax_cat`, `notation`, `infix`/`prefix`/`postfix`, and `macro`/`macro_rules`
whose every right-hand side is a single syntax quotation with plain-identifier antiquotations are
**allowed** (ruling AC1b). The parse it checks is the parse real Lean does: the token table is the
real one (pinned packages, approved project imports, and the file's own syntax declarations).

## The soundness rule (driver header, §1a of the brief)

**Never import, and so never run an initializer of, a project module whose own source has not
been parsed clean earlier in the same run.**

- An import whose root is in `trusted_import_roots` (= the toolcheck's `ALLOWED_IMPORT_ROOTS`) is
  a pinned package. Another pinned package root (Plausible, ProofWidgets, …) may appear only
  transitively under Mathlib; a direct import of one is refused.
- Any other import is a project module. It is imported only if an earlier FILE of this run with
  that module name was judged clean by the driver. Otherwise the file is refused
  (`gate-refusal: imports unapproved project module X`) and **the import is never performed**.
  So the caller must list files in dependency order.
- Before the real import, a pre-flight that imports nothing and runs no code reads each project
  module's `.olean` in the import closure directly (`readModuleData`) and checks: it is approved
  and under `QBP_GATE_PROJECT_PATH`; every pinned-root module it names resolves under the
  toolchain or the pinned package dirs; it does not use the module system; **it has no
  `[init]`/`[builtin_init]` entry**. The last
  check exists because a clean source does not prove the `.olean` on disk was built from it
  (plant `UsesMarkerForged.lean`).
- A FILE may not take a pinned root as its own module name (`plants/Mathlib/Evil.lean`).

Files are grouped by their exact ordered import list (one import per distinct list). Each file
starts from the same cached environment value with a fresh command, parser and scope state, so
nothing one file declares, opens or registers reaches the next (plants `LeakA`/`LeakB`).

What the driver elaborates, all with toolchain code only: top-level
`namespace`/`section`/`end`/`open`/`set_option` (as LeanSubsetParse), and the syntax-declaring
part of `syntax`/`declare_syntax_cat`/`notation`/mixfix/`macro` (expanded with Lean's builtin
macro; only the resulting `syntax` commands are elaborated; `macro_rules` are never registered).
Before either, every macro or command elaborator registered for that command kind must come from
a trusted module, or the file fails. Without the syntax step, an in-file token would let the
driver read the rest of the file differently from real Lean (`plants/F_TokenCommentForge.lean`:
the token `zz/-` hides an `#eval` from a parser that ignores it).

## What it does NOT cover

- **Untrusted, model-generated proof text** needs a real sandbox (Hyggja#7). This gate is a
  parse-time check of the repo's own sources, not an isolation boundary.
- **Pinned-package initializers DO run** during import (`enableInitializersExecution`, as in the
  reference driver): Mathlib's parser extensions and environment extensions need them. Project
  initializers never run (rule above).
- **Tactic extensions from pinned packages** run when the file is really built (`norm_num`,
  `positivity`, `aesop` rules, …); that is trusted code. A *project* attribute that registers such
  an extension (`@[norm_num …]`, `@[positivity …]` on a `def`) is **not** on the deny list: a deny
  list cannot enumerate every extension attribute. Such a definition is MetaM code that runs at
  build time. None occurs in `proofs/` today.
- **`native_decide` / `decide +native`** compile and run code at build time but are not denied
  here (one documented use remains, `SedenionHessianTraceSq.lean`, #582); the foundations checker
  bans them where it applies.
- Timeouts: the per-file wall clock (`QBP_GATE_FILE_TIMEOUT_S`, default 300 s) refuses the file;
  the worker thread cannot be stopped, so every later file is refused unprocessed and the driver
  exits 1. The caller's own wall clock (boxrun) is the backstop: no `run-done` line = refused.

## Memory: one cached environment per distinct import list

Each distinct import list costs a full import, and the cached environments are never freed
(their regions cannot be released once initializers have run; an earlier pre-flight that freed
an import with `withImportModules` made the next Mathlib import segfault). Measured 2026-12-12
(lean 4.36.0, boxrun 3.2-prototype): two distinct Mathlib import lists plus one import-free file
in one process ended at RssAnon 5.1 GB + RssFile 3.2 GB (VmHWM 8.3 GB); a third distinct
Mathlib list crossed boxrun's 10 000 MB cap (which in 3.2 also counts the mapped `.olean` pages)
and was killed (exit 87). So a caller with many distinct import lists must split the files
across driver processes; `run_gate.py` does exactly that (ruling, oppenheimer seq 7694).

The driver's own compile messages go to stdout; any non-JSON line there is refused by the
grader, so the driver must compile without warnings.

## The orchestrator: `run_gate.py`

The default targets are 78 files with 62 distinct import lists (33 with Mathlib), so one driver
process cannot hold them all. `run_gate.py` (ruling: oppenheimer seq 7694):

1. Takes the default-target files and their imports from `scripts/check_layer_imports.py`
   (`lakefile_targets`, `build_visible_files`, `imports_of`) and groups them by exact ordered
   import list.
2. Runs **one driver process per group**, in dependency order: a group runs only when every
   project module it imports is CLEAN **and built** by this run. The approved module names go to
   the next process in `QBP_GATE_APPROVED`; a process never caches more than one environment.
3. After the grader clears a file, copies its source to a snapshot, checks that the snapshot's
   sha256 equals the sha256 taken when it was graded, and builds the snapshot with `lean -o` into
   the run's project-olean dir (`QBP_GATE_PROJECT_PATH` of later groups). A changed source is
   refused and not built. **`lake build` is never run.**
4. Fails closed: a file whose project import is not CLEAN is refused, never run and never built.
   A pre-flight refusal (an `.olean` with `[init]` entries, an olean outside the project dir, an
   unapproved module in the closure) of a file whose imports this run had approved, or a driver
   header that disagrees with the ordered import list, is a **DISAGREEMENT**: exit 3.
5. Prints one line per refusal and a per-group line (files, wall, driver max RSS). Exit 0 only if
   every default-target file is CLEAN and built; 1 on a refusal; 3 on a disagreement.

Every Lean process (driver and build) runs under `boxrun --wait --gpu --mem-mb 10000`; set
`QBP_GATE_RUNNER=none` for CI (refused unless `CI` or `QBP_GATE_ALLOW_BARE=1` is set), or
`QBP_GATE_RUNNER="<command> --"` for another wrapper.

```bash
python3 tools/lean-gate/run_gate.py --packages proofs/.lake/packages --out /tmp/lean-gate-run
```

## Running the driver by hand

```bash
cd tools/lean-gate
NONCE=$(python3 -c 'import secrets; print(secrets.token_hex(8))')
env -u LEAN_PATH \
  QBP_GATE_CONFIG=$PWD/deny_kinds.json \
  QBP_GATE_PINNED_PATH=$(ls -d ../../proofs/.lake/packages/*/.lake/build/lib/lean | paste -sd:) \
  QBP_GATE_PROJECT_PATH=<dir with oleans of approved project modules> \
  QBP_GATE_SRC_ROOTS=../../proofs:../../proofs/Sprint12-Inherited \
  boxrun --wait --gpu --mem-mb 10000 -- \
  ~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean --run BuildExecParse.lean $NONCE FILE... \
  > out.jsonl
python3 check_build_exec.py --nonce $NONCE --input out.jsonl --verdicts FILE...
python3 -m pytest test_check_build_exec.py      # under boxrun, as above
```

Project `.olean`s for `QBP_GATE_PROJECT_PATH` must come only from compiling sources this gate
already passed, in a job where no unapproved code has run; building them with a plain `lake build`
first would run the very code the gate exists to refuse. The pre-flight `[init]` check is a
backstop for that ordering, not a replacement.
