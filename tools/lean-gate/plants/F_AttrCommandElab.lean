-- MUST-FAIL: a hand-written command elaborator (arbitrary IO each time the syntax is used).
import Lean
open Lean Elab Command
syntax (name := cmdxKind) "cmdx" : command
@[command_elab cmdxKind] def elabCmdx : CommandElab := fun _ => pure ()
