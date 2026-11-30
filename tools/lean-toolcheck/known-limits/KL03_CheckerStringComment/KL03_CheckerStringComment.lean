/-
TOOLCHECK KL03 — KNOWN LIMIT of the FOUNDATIONS CHECKER (report-only) + a hard audit
expectation: a string literal containing a comment opener blinds the checker's comment
stripper (found while fixing Gemini (6) on PR #824).

`scripts/check_lean_foundations.py` used to strip comments with a non-greedy regex that did not
know about string literals. The string in `opener` below contains the two-character block
comment opener, so the OLD checker deleted everything from there to the closer in the trailing
comment — including the `native_decide` proof in between — and ACCEPTED the file. Lean
itself reads the string as a string, compiles the `native_decide`, and the axiom audit
reports a non-standard native axiom: that detection is a HARD expectation (a miss fails
the suite).

CLOSED (QBP#824 re-read, qbp-architecture issuecomment-7286284211): the checker is now
byte-identical to master's version at `a44ff37` (PR #829, the SAME merge-base this branch
rebases onto), which replaced the regex stripper with a real Lean lexer (nesting depth-counted,
string/raw-string/char-literal aware — PR #827 AC1). So this was never a v4.36 regression; it
closed when PR #829 landed, and this probe's docstring + expectation simply hadn't been
re-read since. The checker now correctly sees through the string and rejects the file
(HARD-BAN native_decide, Rule 4, exit 1). Kept as a report-only regression guard, not promoted
or deleted: if a future checker change ever reverts to naive comment stripping, this probe
flips back to CHANGED and says so.

TOOLCHECK-EXPECT: lean-ok
TOOLCHECK-EXPECT: axiom-nonstd QBPToolcheck.KL03.hidden_native
TOOLCHECK-EXPECT: known-limit checker-rejects
-/

namespace QBPToolcheck.KL03

/-- A string whose text happens to contain a comment opener. -/
def opener : String := "/-"

-- Proved the forbidden way; the checker cannot see it (no doc comment here: its closer would end the blind span early).
theorem hidden_native : (List.range 10).sum = 45 := by
  native_decide

/- a trailing comment whose closer ends the checker's blind span -/

end QBPToolcheck.KL03

#print axioms QBPToolcheck.KL03.hidden_native
