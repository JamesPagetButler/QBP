-- MUST-FAIL: a hand-written parser runs its code while LATER files are parsed.
import Lean
open Lean Parser
@[term_parser] def myParser : Parser := leading_parser "myparse"
