#!/usr/bin/env python3
"""Required status check: fail when a merge-blocking sign-off box is unticked (#507 §7).

Consumer 2 of the §2.2 box parser (`scripts/pr_merge_blocking_boxes.py`, the ONE
parser shared with the notifier's nudge — consumer 1).  Wired as the GitHub
check `Merge-blocking boxes` (`.github/workflows/merge-blocking-boxes.yml`); the
beekeeper adds that name to the master ruleset's required checks, after which
an unticked merge-blocking box disables the merge button — for everyone,
including the beekeeper (ruling on #507, 2026-10-27).  Auto-nudge, never
auto-tick: this script reads the body and exits; the hand that owns a box still
ticks it (or ⊘-nils it with a reason).

Exit codes (the contract the workflow relies on):
  0  no unticked merge-blocking box: all ticked and/or ⊘-nil'd, OR no §2.2
     region in the body (not assessable — `::warning::`, see below)
  1  `region=present` and `unticked > 0`  → red check, each box named
  1  `region=absent` and `--absent-blocks` → red check (the beekeeper's flip)
  2  usage error (unreadable body file)

No-region policy (PR B, beekeeper-confirmable): a body that uses neither §2.2
form is NOT blocked here — the notifier already withholds ✅ for it (🟡 "not
assessable", fail-closed R3) and the PR templates do not yet carry the region
everywhere.  The check passes with a `::warning::` that names the fix.  To make
absence blocking later, pass `--absent-blocks` in the workflow step (one line).

Beekeeper-box scope guard (#835; beekeeper ruling 2026-11-24, QBP#714
issuecomment-7147354671).  Active when the workflow passes `--labels` and
`--changed-file` (a changed rename contributes BOTH its old and new path):

  pure housekeeping = label `housekeeping` AND not theory-bearing AND touches
                      no merge-lane file.
  theory-bearing    = any changed path under THEORY_PATHS (the union of
                      PR Process Lints §1 and the tier-3 gate's THEORY_GLOBS),
                      or the `tier-3-review` label.  Paths decide; the label can
                      only ADD theory status, never remove it (a GITHUB_TOKEN
                      label does not re-trigger this job — F2 on PR #838).
  merge-lane file   = NARROW set (beekeeper 2026-11-26): CONTRIBUTING.md,
                      review_tiers.md, the PR templates, any CODEOWNERS, the lane
                      workflows (review state / boxes / labels / tiers / merge and
                      close gates), the scripts they reference + import, and any
                      changed workflow that grants write or calls gh pr
                      merge|edit|close / gh issue close|reopen|edit (a job-level
                      grant is exempt only via the pinned, base-read allowlist
                      docs/workflows/lane-power-allowlist.json, itself a lane
                      file — r10).  Ordinary CI
                      and proof tooling stays housekeeping.  Those PRs stay the
                      beekeeper's (CLAUDE.md delegation rule).

  0. Scope inputs supplied, theory-bearing or merge-lane PR, and NO §2.2 region
     → exit 1 (the no-region warn-only policy, #781, stays for every other PR).
  1. A ⊘-nil'd beekeeper box (HVR / merge authorized / beekeeper, matched after
     NFKC + zero-width + markdown removal) on a PR that is not pure housekeeping
     → exit 1.  The match is a first line only: cross-script lookalikes and
     spaced letters evade it, and rule 2 backstops them.
  2. Positive requirement: on a PR with a §2.2 region that is neither pure
     housekeeping nor plain Tier 1 (`tier-1-review` label, no theory, no lane
     file), the region must hold a Human Visual Review box AND a Merge
     authorized box → else exit 1 (a deleted or renamed box cannot pass).  The
     HVR box must also be TICKED (it is an ordinary unticked box otherwise).
  3. The split (#875 AC1): on those same PRs the `merge authorized` box
     (`is_merge_authorized_box`; a combined HVR + merge-authorized box is not
     split out) is NOT counted as unticked here — it must be present (rule 2)
     but its tick is judged by the separate check `Beekeeper: merge authorized`
     (`--merge-authorized`, `check_merge_authorized`), so this check can be
     green before the beekeeper's last tick.  Pure housekeeping, plain Tier 1
     and unscoped runs keep the pre-#875 behaviour (the box is counted).
  Without the scope inputs, rule 1 fails closed and rules 2-3 are not evaluated.

`--merge-authorized` (#875 AC2) runs the `Beekeeper: merge authorized` verdict
instead: red until every `merge authorized` box in the region is `- [x]` (a
⊘-nil'd / struck box is NOT an authorization); green with a notice when the PR
does not need the beekeeper's boxes (pure housekeeping or plain Tier 1).

Usage: merge_blocking_check.py [--body-file F | reads stdin] [--absent-blocks]
                               [--labels="a,b"] [--changed-file=F] [--head-root=DIR]
                               [--merge-authorized]
"""

from __future__ import annotations

import argparse
import ast
import functools
import hashlib
import json
import os
import posixpath
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from pr_merge_blocking_boxes import (  # noqa: E402
    HVR_RE,
    MERGE_AUTH_RE,
    is_merge_authorized_box,
    norm_box_text,
    parse,
)

# Normalisation before any name match: NFKC, zero-width / soft-hyphen removal,
# markdown emphasis + strike markers dropped, case-folded — the parser's ONE
# normaliser (#875), so both verdicts and the notifier name the same box.
_norm = norm_box_text
# A NIL'd box naming the beekeeper's sign-off (wide on purpose, but NOT every
# spelling: cross-script lookalikes (Cyrillic/Greek) and spaced letters evade it;
# rule 2's positive requirement is the backstop — the canonical box is then missing).
BEEKEEPER_NIL_RE = re.compile(
    r"visual\W*review|beekeeper|\bh\W?v\W?r|merge\W*authori[sz]|merge\W*approv"
)
# The two boxes a non-housekeeping Tier 2+ PR must carry (canonical names; the
# parser's regexes).  Since #875 the `Merge-blocking boxes` verdict requires the
# HVR box TICKED and the Merge authorized box PRESENT; the separate
# `Beekeeper: merge authorized` verdict (`--merge-authorized`) requires it TICKED.
HVR_BOX_RE = HVR_RE
MA_BOX_RE = MERGE_AUTH_RE
MA_CHECK = "Beekeeper: merge authorized"
HOUSEKEEPING_LABEL = "housekeeping"
TIER1_LABEL = "tier-1-review"

# Theory-bearing paths: the UNION of PR Process Lints §1
# (`check_pr_prose_claims.THEORY_PATHS`) and the tier-3 gate
# (`check_tier3_label.THEORY_GLOBS` prefixes), as path prefixes (stricter than the
# globs: any file under them).  Kept as a local copy so the base-sha judge stays
# the two files the verdict selector requires; the test suite asserts this is a
# superset of both sources, so neither can widen without this following.
THEORY_PATHS = (
    "proofs/",
    "docs/theory/",
    "docs/foundations/",
    "paper/",
    "archive/cth-inventory/",
)
THEORY_LABEL = "tier-3-review"
# Merge-lane / governance machinery: a PR touching any of these is never pure
# housekeeping — the beekeeper merges it (CLAUDE.md: "A PR that changes this
# delegation or any seat's merge lane is merged by the beekeeper").  NARROW set
# (beekeeper decision 2026-11-26, PR #838 issuecomment-7196437075): ordinary CI
# and proof tooling (e.g. PR #826 Agda CI, PR #778 Lean CI) stay housekeeping.
#   1. LANE_PATHS: the tier/lane docs and the PR templates; any CODEOWNERS.
#   2. LANE_WORKFLOWS: the workflows that read or write PR review state, boxes,
#      labels or tiers, or that gate merges or issue closes.
#   3. every `scripts/…` path those workflows reference — and (#877) every
#      `scripts/…` path any POWER workflow references (any other workflow whose
#      judging copy passes the backstop power test below) — plus the `scripts/`
#      modules those scripts import (transitively) — derived at run time from the
#      JUDGING copy, so a PR cannot drop its own gate from the set.  Any
#      unreadable / missing lane workflow, unreadable workflow file, or
#      unparseable script → None → fail closed (every `scripts/` and
#      `.github/workflows/` path counts as lane).
#   4. backstop: any CHANGED workflow whose head copy grants write permissions or
#      calls `gh pr merge|edit|close` / `gh issue close|reopen|edit` (no head
#      copy supplied → every changed workflow counts).
LANE_ALLOWLIST = "docs/workflows/lane-power-allowlist.json"
LANE_PATHS = (
    "CONTRIBUTING.md",
    "docs/workflows/review_tiers.md",
    ".github/PULL_REQUEST_TEMPLATE/",
    LANE_ALLOWLIST,  # r10: adding an exemption is itself a merge-lane change
)
LANE_WORKFLOWS = (
    "merge-blocking-boxes.yml",
    "tier-3-review-gate.yml",
    "pr-check-status.yml",
    "pr-process-lints.yml",
    "closing-ac-guard.yml",
    "reopen-falsely-closed.yml",
    "closed-ac-sweep-tests.yml",
    "pending-upgrades.yml",
)
# RESIDUALS (#877 / PR #878; accepted, or not, at the beekeeper's HVR).  The
# script derivation (workflow_scripts) fails closed on everything it cannot
# attribute, EXCEPT these classes, which it cannot see:
#  R1. An arbitrary binary or interpreter in a power step that persists a
#      credential or exports state without a named form: e.g. a compiled tool,
#      `curl` to an external sink, Python that persists via sockets / os.write /
#      subprocess with a computed command.  Caught: GITHUB_ENV/OUTPUT/PATH/
#      STATE, _PERSIST_RE forms, any `>`/tee in a run: or shell script, any
#      .write()/os.system/shutil.copy in a Python script, any action but a
#      non-persisting checkout.
#  R2. Paths built at run time: `cd "$VAR"`, `cd "$(dirname "$0")"; ./t.sh`,
#      `python3 "$S"`, `-m "$M"`, a script name read from a file or an env
#      var, `find`/`ls scripts` piped to an interpreter (a bare `scripts`
#      directory with no `/` + glob).
#  R3. A script running another `scripts/` file through a computed path or
#      another mechanism: a spawn through a variable (`cmd = [...];
#      subprocess.run(cmd)`), an alias assignment (`r = subprocess.run`),
#      `__import__("subprocess")`, a star-import (`from subprocess import *`),
#      `importlib` with a computed name, exec of read text.  Followed: literal
#      paths in subprocess / os / runpy / asyncio / pty spawn calls (direct,
#      aliased module, `from … import`, functools.partial), in shell scripts,
#      and imports (dotted, package, relative).  (Measured 2026-12-13: 46
#      spawn calls with a non-constant argument sit in followed scripts, so
#      failing closed on them would void the derivation.)
#  R4. Cross-run channels into a power job: artifacts / caches from another
#      run or workflow (workflow_run, actions/cache restore keys), and state
#      left on a self-hosted runner.
#  R5. Non-`scripts/` inputs a power step reads (config, JSON, data files)
#      and remote code (`uses: owner/repo@ref`, remote reusable workflows):
#      outside the `scripts/` derivation by design.
#  R6. A workflow with no `permissions:` block reads as non-power: safe only
#      while the repo default `default_workflow_permissions` is `read`.
# R-notes (known false-positive boundaries, not residuals):
#  - a docstring or message naming a scripts/ glob in a script run by a power
#    step makes that job's later steps lane (fail closed).
#  R7. Runner / shell names COMPUTED at run time (`$'\x6dake'`, `${X}ake`,
#      `$(printf make)`) are not seen by the quote-stripped token scan.
# Task runners and shells are NOT residual otherwise: deny by default
# (`_run_denied`) — any quote-stripped token of a `run:` naming make/gmake/
# just/task/tox/nox/invoke/npx/yarn/pnpm/eval/npm/poetry/pdm/hatch/uv/
# pre-commit fails closed (prose too), and any shell token fails closed unless
# its line is exactly `sh [-euxv…|-o pipefail] scripts/….sh [plain args]`.  A
# `shell:` other than bash / sh fails closed.  `scripts/` globs fail closed too.
# No runner config is followed.
WF_DIR = ".github/workflows/"
REPO_ROOT = os.path.dirname(HERE)
_WF_SCRIPT_RE = re.compile(r"(?<![\w.-])scripts/[A-Za-z0-9_./-]*[A-Za-z0-9_]")
# r7 (PR #878 code review): `python -m scripts.x[.y]` runs scripts/x.py (or a
# package's module plus every enclosing __init__.py) without any `scripts/`.
_M_SCRIPTS_RE = re.compile(
    r"(?<![\w.-])-m\s*[\"']?scripts((?:\.[A-Za-z_][A-Za-z0-9_]*)*)(?![A-Za-z0-9_])"
)
# r7: running FROM the scripts dir (bare names): `cd`/`pushd` into it, or a
# `working-directory:` naming it.  The argument is checked for a `scripts` path
# component.  Not `sparse-checkout: scripts` (a checkout filter).
# Gemini r3: flags (`cd -- x`, `cd -P x`, `pushd -n x`) are skipped, and the
# path is a run of adjacent quoted / unquoted segments (`"$W"/scripts`).  Linear:
# each alternative starts on a disjoint first character (quote / non-quote).
_CD_RE = re.compile(
    r"(?<![\w.-])(?:cd|pushd)\s+(?:(?:-[A-Za-z@]+|--)\s+)*"
    r"((?:\"[^\"\n]*\"|'[^'\n]*'|[^\s;&|)'\"])+)"
)
_WD_RE = re.compile(r"(?<![\w.-])working-directory\s*:\s*([^\n#]*)")


MAX_M_DEPTH = 32  # no real module is this deep; deeper → fail closed


def _m_refs(text: str):
    """`scripts/…` paths a `-m scripts.x[.y]` would run (existing or not: a PR
    that ADDS one is then lane too), or None (fail closed) for a module deeper
    than MAX_M_DEPTH — enumerating its enclosing __init__.py files is quadratic
    (a 1 MiB `-mscripts.a.a…` line ran the judge out of memory)."""
    out = set()
    for tail in _M_SCRIPTS_RE.findall(text):
        parts = [x for x in tail.split(".") if x]
        if len(parts) > MAX_M_DEPTH:
            return None
        out.add("scripts/__init__.py")
        for i in range(1, len(parts)):
            out.add("scripts/" + "/".join(parts[:i]) + "/__init__.py")
        base = "scripts/" + "/".join(parts) if parts else "scripts"
        if parts:
            out.add(base + ".py")
        out.update({base + "/__init__.py", base + "/__main__.py"})
    return out


def _norm_ref(ref: str):
    """r15: a `scripts/…` ref normalised (posixpath.normpath), or None if it
    escapes `scripts/` (`scripts/../tools/x.py`) — fail closed."""
    n = posixpath.normpath(ref)
    return n if n.startswith("scripts/") else None


def _plain_refs(text: str):
    """Every `scripts/…` ref in `text`, NORMALISED (r15: `scripts/../scripts/x`
    and `scripts/./a/../x` read as `scripts/x`): literal paths plus
    `-m scripts.x`; None (fail closed) if `_m_refs` refuses or any ref escapes
    `scripts/`."""
    m = _m_refs(text)
    if m is None:
        return None
    out = set()
    for ref in set(_WF_SCRIPT_RE.findall(text)) | m:
        n = _norm_ref(ref)
        if n is None:
            return None
        out.add(n)
    return out


def _runs_from_scripts_dir(text: str) -> bool:
    body = _drop_comment_lines(text)
    for m in list(_CD_RE.finditer(body)) + list(_WD_RE.finditer(body)):
        arg = m.group(1).strip().replace('"', "").replace("'", "")
        if "scripts" in arg.split("/"):
            return True
    return False


# r9 (PR #878 Red Team F2a): a `scripts/` path with a glob character runs a set
# of scripts no literal ref names → fail closed.  A token scan, not one regex
# (a `scripts/[path]*[*?[{]` regex rescans `scripts/scripts/…` quadratically):
# split on shell separators, then any token holding a glob character and a
# `scripts/` path component (`scripts/…`, `./scripts/…`, `…/scripts/…`).
_TOKEN_SPLIT_RE = re.compile(r"[\s;&|()<>`'\"=,]+")
_GLOB_CHARS_RE = re.compile(r"[*?\[{]")


def _has_scripts_glob(text: str) -> bool:
    for tok in _TOKEN_SPLIT_RE.split(text):
        if not _GLOB_CHARS_RE.search(tok):
            continue
        if tok.startswith(("scripts/", "./scripts/")) or "/scripts/" in tok:
            return True
    return False


# r9 (F2b) … r12 (Gemini r6): DENY BY DEFAULT, no shell parsing (every smarter
# parser round found another hole: substitutions, redirects, stdin shells).
# On each `run:` value (or a shell script a power step runs), full-line `#`
# comments dropped:
#  1. runner words, quoting-proof: every ' " \ is deleted (so ma""ke, m\ake
#     and "make" all read `make`), then the text is split on
#     [^A-Za-z0-9_.+-]+ (linear; `/` splits too, so a path's basename is its
#     own token).  Any token in _RUNNER_NAMES → fail closed.  Prose such as
#     `echo "make it so"` fails closed too — deliberately.
#  2. shells, allow-list only: any token in _SHELL_NAMES → fail closed UNLESS
#     every line holding one fully matches _SAFE_SHELL_LINE_RE: a shell running
#     a `scripts/….sh` file (the derivation follows it) with plain args (no
#     c / s flag, pipe, redirect, substitution or heredoc).
# Backslash continuations are joined first; a trailing \r is stripped.
# A `shell:` key passes only as `bash` or `sh` (r13: the scan reads POSIX).
_RUNNER_NAMES = frozenset(
    "make gmake just task tox nox invoke npx yarn pnpm eval npm poetry pdm"
    " hatch uv pre-commit".split()
)
_SHELL_NAMES = frozenset("sh bash zsh dash ksh".split())
_RUN_QUOTE_RE = re.compile(r"[\'\"\\]")
_RUN_TOKEN_SPLIT_RE = re.compile(r"[^A-Za-z0-9_.+-]+")
_SAFE_SHELL_LINE_RE = re.compile(
    r"[ \t]*(?:ba|z|da|k)?sh(?:[ \t]+(?:-[euxv]+|-o[ \t]+pipefail))*"
    # r14 (Gemini r8): segment-aware, no segment may start with `.` (so no
    # `.` / `..` / hidden segment); `/` between segments keeps it linear
    r"[ \t]+(?:\./)?scripts/(?:[A-Za-z0-9_-][A-Za-z0-9_.-]*/)*"
    r"[A-Za-z0-9_-][A-Za-z0-9_.-]*\.sh"
    r"(?:[ \t]+[A-Za-z0-9_./=:-]+)*[ \t]*"
)
# r13 (Gemini r7): only the POSIX built-ins — `_run_denied` reads POSIX shell,
# so a `shell: python` / `pwsh` / `cmd` / `powershell` body would go unread.
_BUILTIN_SHELLS = frozenset({"bash", "sh"})
_CONTINUATION_RE = re.compile(r"\\\r?\n")


def _run_denied(run: str) -> bool:
    """True (fail closed) if a `run:` value / shell source names a task runner
    anywhere (quote-stripped tokens) or a shell outside the one safe form."""
    # r13: join backslash continuations first, so a name split across lines
    # (`ev\` + `al`) is one token; a trailing \r (CRLF) is stripped per line
    body = _CONTINUATION_RE.sub("", _drop_comment_lines(run))
    for line in body.split("\n"):
        line = line.rstrip("\r")
        toks = set(_RUN_TOKEN_SPLIT_RE.split(_RUN_QUOTE_RE.sub("", line)))
        if toks & _RUNNER_NAMES:
            return True
        if toks & _SHELL_NAMES and not _SAFE_SHELL_LINE_RE.fullmatch(line):
            return True
    return False


class _Frag(str):
    """A followed fragment's text, carrying its parsed view: every string
    (keys + values, `on` excluded), every `run:` value and every `shell:`
    value."""

    strings: tuple | list = ()
    runs: tuple | list = ()
    shells: tuple | list = ()


def _run_values(node, key: str = "run", out=None) -> list:
    """Every value of `key` (`run` or `shell`) under `node`; a non-string
    value is kept as its str() (so it is judged, never skipped)."""
    out = [] if out is None else out
    if isinstance(node, dict):
        for k, v in node.items():
            if str(k) == key:
                out.append(v if isinstance(v, str) else str(v))
            _run_values(v, key, out)
    elif isinstance(node, list):
        for x in node:
            _run_values(x, key, out)
    return out


@functools.lru_cache(maxsize=512)
def _yaml_view(text: str):
    """(strings, run values, shell values) of a workflow / action file, `on`
    excluded; None (fail closed) if it does not parse to a mapping."""
    try:
        import yaml

        doc = yaml.safe_load(text)
        if not isinstance(doc, dict):
            return None
        body = {k: v for k, v in doc.items() if k not in ("on", True)}
        # r20: the recursive walks sit inside the guard too (a deep tree
        # that parsed must not crash the judge)
        return (
            tuple(_yaml_strings(body)),
            tuple(_run_values(body)),
            tuple(_run_values(body, "shell")),
        )
    except Exception:  # incl. RecursionError, MemoryError
        return None


def _script_refs(text: str, file_kind=None):
    """`_plain_refs`, or None (callers fail closed) if the text runs anything
    from the scripts directory by bare name, names a `scripts/` glob, has a
    `run:` that `_run_denied` refuses, or a non-built-in `shell:`.  `text` is a `_Frag`, a workflow / action file, or
    (file_kind "py" / "sh") a script's own source."""
    if _runs_from_scripts_dir(text):
        return None
    refs = _plain_refs(text)  # None too if a `-m` module is too deep
    if refs is None:
        return None
    if file_kind is not None:
        body = _drop_comment_lines(text)
        strings, runs = [body], ([] if file_kind == "py" else [body])
        shells: list = []
    elif isinstance(text, _Frag):
        strings, runs = list(text.strings), list(text.runs)
        shells = list(text.shells)
    else:
        view = _yaml_view(text)
        if view is None:
            return None
        strings, runs, shells = list(view[0]), list(view[1]), list(view[2])
    if _has_scripts_glob("\n".join(strings)):
        return None
    if any(_run_denied(r) for r in runs):
        return None
    if any(v.strip() not in _BUILTIN_SHELLS for v in shells):
        return None  # a custom `shell:` template runs anything
    return refs


# Backstop "power" (F2 on PR #838 round 5, made structural in round 6 / G2).
#  - Permissions are read STRUCTURALLY: the head file is parsed with
#    yaml.safe_load (anchors, aliases, block scalars and escapes all resolve), and
#    every `permissions` key at any depth is walked: `write-all`, or any scope
#    whose value is `write` (except NON_MERGE_WRITE_SCOPES), is power.  A parse
#    failure, a missing PyYAML, or a non-mapping document is power (fail closed).
#    The text regex below stays as a second line.
#  - Secrets: ANY `secrets` token is power unless it is exactly
#    `secrets.GITHUB_TOKEN` or `secrets['GITHUB_TOKEN']` — this covers
#    `secrets[format(...)]`, `toJSON(secrets)`, `secrets: inherit`, a mention in
#    a comment (fails closed), and any other expression.
#  - The gh merge/edit/close and issue close/reopen/edit verbs.
# The permission walk relies on the repo setting default_workflow_permissions:
# read (beekeeper-only): with read defaults, an ungranted token cannot write.
# Left-anchored (H4 on PR #838 round 7): without the lookbehind, every start
# position inside a long letter run re-scanned the run — quadratic, a 1 MiB
# plain workflow hung the judge.  With it, a start inside a word fails at once,
# so the scan is linear.
_WF_WRITE_SCOPE_RE = re.compile(
    r"(?<![A-Za-z0-9_-])[\"']?([a-z][a-z-]*)[\"']?\s*:\s*[\"']?write\b"
)
# The ONE exempt write scope (G3): `security-events` uploads SARIF / manages
# code-scanning alerts (CodeQL in ci.yml — keeps PR #778 housekeeping).  It cannot
# label, comment, post a status/check or merge.  This holds ONLY while the master
# ruleset has no `code_scanning` rule and CodeQL is not a required context;
# adding either makes this exemption wrong — remove it then.
NON_MERGE_WRITE_SCOPES = frozenset({"security-events"})
_WF_POWER_RE = re.compile(
    r"\bwrite-all\b"
    r"|\bgh\s+pr\s+(?:merge|edit|close)\b|\bgh\s+issue\s+(?:close|reopen|edit)\b"
    # r12 (PR #838 arch B1): ANY gh-api call (the `api` subcommand), not only
    # `-X POST|PATCH|…`:
    # `-f` / `-F` / `--input` switch gh-api to POST implicitly and a call can
    # span lines, so a method/path regex is easy to evade.  Today every
    # gh-api call in .github/ sits in a LANE_WORKFLOWS file (already lane), so this
    # adds no false positive; a future read-only use costs one beekeeper HVR.
    r"|\bgh\s+api\b"
    # case-insensitive (H1): GitHub expression contexts/properties are
    r"|(?i:\bsecrets\b(?!\.GITHUB_TOKEN\b|\[\s*['\"]GITHUB_TOKEN['\"]\s*\]))"
)


def _permissions_power(text: str, exempt_jobs=frozenset()) -> bool:
    """Structural permission walk (G2).  True = power (incl. any parse failure).

    `exempt_jobs` (r10): job ids whose `jobs.<id>.permissions` grant was already
    cleared by the pinned allowlist (`_allowlisted_jobs`).  Only that exact path
    is skipped — a workflow-level grant, or the same mapping anywhere else, is
    still power."""
    try:
        import yaml  # PyYAML: on the runner (the base self-test already imports it)

        doc = yaml.safe_load(text)
    except Exception:
        return True
    if doc is None:
        return False
    if not isinstance(doc, dict):
        return True

    def grant(v) -> bool:
        if isinstance(v, str):
            return v.strip() == "write-all"
        if isinstance(v, dict):
            return any(
                str(val).strip() == "write" and str(k) not in NON_MERGE_WRITE_SCOPES
                for k, val in v.items()
            )
        return v is not None and not isinstance(v, (list, int, float, bool))

    seen = set()  # H2: aliases are shared nodes — visit each once (linear, cycle-safe)

    def walk(node, at=()) -> bool:
        # `at`: the key path from the root, kept only for the top three levels
        # (jobs → <id> → permissions); deeper nodes carry None.
        if isinstance(node, (dict, list)):
            if id(node) in seen:
                return False
            seen.add(id(node))
        if isinstance(node, dict):
            for k, v in node.items():
                here = at + (k,) if at is not None and len(at) < 3 else None
                exempt = (
                    here is not None
                    and len(here) == 3
                    and here[0] == "jobs"
                    and here[2] == "permissions"
                    and here[1] in exempt_jobs
                )
                if str(k) == "permissions" and not exempt and grant(v):
                    return True
                if walk(v, here):
                    return True
        elif isinstance(node, list):
            return any(walk(x, None) for x in node)
        return False

    try:
        return walk(doc)
    except RecursionError:
        return True  # pathologically deep input: fail closed


# --- r10: the reviewed lane-power allowlist (PR #838, after PR #864) ---------
# A job-level write grant is NOT lane power when that exact (workflow, job) is
# listed in LANE_ALLOWLIST with (a) the job's write scopes within the entry's
# `scopes`, and (b) `pin` equal to job_pin() of the job as it stands in the
# head copy.  Everything else fails closed:
#  - the allowlist is read from REPO_ROOT, i.e. the JUDGING (base) copy — a PR
#    cannot allowlist itself; editing the file is a lane change (LANE_PATHS);
#  - a missing, oversize, symlinked or unparseable allowlist, or ANY malformed
#    entry, voids every exemption;
#  - a workflow-level grant is never exempt;
#  - the job must parse under the strict loader: no anchors / aliases / merge
#    keys, no duplicate keys anywhere (GitHub's parser and PyYAML may disagree
#    on those), a single mapping document;
#  - a job that calls a reusable workflow (`uses:`) is never exempt;
#  - r12 (arch B1): the pin bounds only code it can SEE, so every step must be
#    an inline `run:` or a `uses:` of `owner/repo[/path]@<40-hex sha>` (an
#    immutable remote action); no `./` local action, no `docker://`, no
#    `actions/checkout` anywhere in the job (without a checkout, `run:` cannot
#    execute repo files), and no job `container` / `services` (mutable images).
#  - r13 (Gemini t2 r3): no data from an UNPINNED upstream job may reach the
#    exempt job: no `needs` reference in any expression (`${{ … }}`, or a bare
#    job / step `if:`) other than `needs.<id>.result` / `needs.*.result`
#    (so `needs.x.outputs.y`, `needs['x']`, `toJSON(needs)` are refused), and
#    no `*download-artifact*` or `actions/cache` action (any owner for the
#    former, any ref).
#    REVIEWER duty on every allowlist entry (the gate cannot always see
#    these): (a) each pinned `uses:` sha is a commit of the named owner/repo,
#    not a 40-hex-named tag or branch, and not an imposter commit reachable
#    only from a fork; (b) no step is an action that clones or checks out repo
#    content under another name (a renamed or forked checkout action); (c) no
#    step fetches artifacts or repo content (`gh run download`,
#    `actions/github-script` calls that download artifacts or read repo
#    content, `curl …/raw/… | bash`, `git clone`) or other data an unpinned
#    job produced; (d) `runs-on` labels are trusted to route to GitHub-hosted
#    runners, so the reviewer confirms in the repo settings that no
#    self-hosted runner is registered with a hosted-looking label;
#  - r15 (arch B2): the job must run on a GitHub-HOSTED runner, because a
#    self-hosted runner's `$GITHUB_WORKSPACE` persists between jobs, so `run:`
#    could execute files an earlier job (e.g. a PR-head checkout) left there.
#    `runs-on` must be ONE plain or quoted string from the closed set
#    HOSTED_RUNNER_LABELS; refused: `self-hosted`, any list (even all-hosted),
#    the `group:` / `labels:` mapping form, any `${{ }}` expression, a missing
#    `runs-on`, and a key or value whose source spelling differs from what the
#    parser read (YAML escapes such as "ubuntu\x2dlatest", block scalars, tags);
#  - the pin covers the WHOLE job mapping (steps, permissions, env, if, needs,
#    runs-on, container, defaults …) plus every top-level workflow key except
#    `jobs` (on, permissions, concurrency, env, defaults, name, run-name …),
#    which also shape when and how the job runs (pull_request_target, BASH_ENV).
_PIN_RE = re.compile(r"sha256:[0-9a-f]{64}\Z")
# owner starts alphanumeric (so `./…` never matches), optional path, 40-hex sha
_PINNED_USES_RE = re.compile(
    r"[A-Za-z0-9][A-Za-z0-9-]*/[A-Za-z0-9_.-]+(?:/[A-Za-z0-9_.-]+)*@[0-9a-f]{40}\Z"
)
CHECKOUT_ACTION = "actions/checkout"
CACHE_ACTION = "actions/cache"
# r13: the only `needs` forms an exempt job may use
_NEEDS_RESULT_RE = re.compile(
    r"\bneeds\s*\.\s*(?:\*|[A-Za-z_][A-Za-z0-9_-]*)\s*\.\s*result\b", re.I
)
_NEEDS_RE = re.compile(r"\bneeds\b", re.I)
# r15 (arch B2): GitHub-hosted standard runner image labels (closed set; a new
# image is a reviewed edit here).  Larger-runner custom labels are excluded:
# their names cannot be told apart from a self-hosted runner's.
HOSTED_RUNNER_LABELS = frozenset(
    {
        "ubuntu-latest",
        "ubuntu-24.04",
        "ubuntu-22.04",
        "ubuntu-24.04-arm",
        "ubuntu-22.04-arm",
        "windows-latest",
        "windows-2025",
        "windows-2022",
        "windows-11-arm",
        "macos-latest",
        "macos-15",
        "macos-14",
    }
)


def _hosted_runner(job: dict) -> bool:
    """r15 (arch B2): True iff the job's `runs-on` is a single string in
    HOSTED_RUNNER_LABELS.  A list, a mapping (`group:` / `labels:`), an
    expression, `self-hosted` or a missing key → False (no exemption)."""
    ro = job.get("runs-on")
    return isinstance(ro, str) and ro in HOSTED_RUNNER_LABELS


def _runs_on_spelled_as_parsed(text: str, job_id: str) -> bool:
    """r15: the job's `runs-on` key and value, as SPELLED in the source, must
    be exactly what the parser read: key `runs-on` (plain or quoted) and the
    value a plain or single/double-quoted scalar whose raw text is the label
    itself (no escapes, no block scalar, no tag).  Any doubt → False.

    r15c (Gemini t2 HIGH): the walk is duplicate-proof on its own — safe_load
    keeps the LAST duplicate key, so `child()` refuses any mapping on the path
    (root, `jobs`, the job) that holds a duplicate key, or more than one match;
    and the node's value must be a hosted label equal to what safe_load read."""
    try:
        import yaml

        root = yaml.compose(text, Loader=yaml.SafeLoader)
        parsed = yaml.safe_load(text)
        parsed = parsed["jobs"][job_id]["runs-on"]
    except Exception:
        return False

    def child(node, key):
        if not isinstance(node, yaml.MappingNode):
            return None, None
        seen = set()
        hits = []
        for kn, vn in node.value:
            if not isinstance(kn, yaml.ScalarNode):
                return None, None
            if kn.value in seen:
                return None, None  # a duplicate key anywhere on the path
            seen.add(kn.value)
            if kn.value == key:
                hits.append((kn, vn))
        return hits[0] if len(hits) == 1 else (None, None)

    _, jobs = child(root, "jobs")
    _, job = child(jobs, job_id)
    kn, vn = child(job, "runs-on")
    if kn is None or not isinstance(vn, yaml.ScalarNode):
        return False
    if vn.tag != "tag:yaml.org,2002:str" or vn.style not in (None, "'", '"'):
        return False
    if vn.value not in HOSTED_RUNNER_LABELS or vn.value != parsed:
        return False
    raw_k = text[kn.start_mark.index : kn.end_mark.index]
    raw_v = text[vn.start_mark.index : vn.end_mark.index]
    q = vn.style or ""
    return raw_k in ("runs-on", '"runs-on"', "'runs-on'") and raw_v == (
        q + vn.value + q
    )


def _needs_data_leak(job: dict) -> bool:
    """True if ANY string in the job (every value, and every key except the
    job's own `needs:` key) still names `needs` once the allowed
    `needs.<id>.result` / `needs.*.result` forms are removed — an unpinned
    upstream job's outputs could otherwise reach this one.

    r14 (Gemini t2 r4): not limited to `${{ … }}` spans — a non-greedy span
    match ends early on a quoted `'}}'` literal and missed the leak; scanning
    every string fails closed (a plain-text word `needs` also refuses)."""
    strings = []
    stack = [job]
    while stack:
        n = stack.pop()
        if isinstance(n, dict):
            for k, v in n.items():
                if str(k) != "needs":
                    strings.append(str(k))
                stack.append(v)
        elif isinstance(n, list):
            stack.extend(n)
        elif isinstance(n, str):
            strings.append(n)
    return any(_NEEDS_RE.search(_NEEDS_RESULT_RE.sub("", x)) for x in strings)


_SCOPE_NAME_RE = re.compile(r"[a-z][a-z-]*\Z")
_ALLOW_ENTRY_KEYS = frozenset({"workflow", "job", "scopes", "reason", "pin"})


def load_lane_allowlist(root: str = None):
    """{(workflow, job): (frozenset(scopes), pin)}, or None (fail closed) if the
    allowlist is missing, unreadable, a symlink, not JSON, or has ANY bad entry."""
    full = os.path.join(REPO_ROOT if root is None else root, LANE_ALLOWLIST)
    if os.path.islink(full):
        return None
    text = _read(full)
    if text is None:
        return None
    try:
        doc = json.loads(text)
    except ValueError:
        return None
    if (
        not isinstance(doc, dict)
        or "entries" not in doc
        or not set(doc) <= {"description", "entries"}
        or not isinstance(doc["entries"], list)
    ):
        return None
    out = {}
    for e in doc["entries"]:
        if not isinstance(e, dict) or set(e) != _ALLOW_ENTRY_KEYS:
            return None
        wf, job, scopes = e["workflow"], e["job"], e["scopes"]
        reason, pin = e["reason"], e["pin"]
        if not (
            isinstance(wf, str)
            and wf.startswith(WF_DIR)
            and wf.endswith((".yml", ".yaml"))
            and "/" not in wf[len(WF_DIR) :]
            and isinstance(job, str)
            and job
            and isinstance(scopes, list)
            and scopes
            and all(isinstance(x, str) and _SCOPE_NAME_RE.match(x) for x in scopes)
            and len(set(scopes)) == len(scopes)
            and isinstance(reason, str)
            and reason.strip()
            and "\n" not in reason
            and isinstance(pin, str)
            and _PIN_RE.match(pin)
        ):
            return None
        if (wf, job) in out:
            return None
        out[(wf, job)] = (frozenset(scopes), pin)
    return out


def _strict_doc(text: str):
    """The workflow as a dict under the strict loader, or None: any anchor,
    alias, merge key, duplicate mapping key, multi-document stream, non-mapping
    root, parse failure or missing PyYAML → None (no exemption possible)."""
    try:
        import yaml

        for ev in yaml.parse(text, Loader=yaml.SafeLoader):
            if isinstance(ev, yaml.AliasEvent) or getattr(ev, "anchor", None):
                return None
        root = yaml.compose(text, Loader=yaml.SafeLoader)
        stack = [root] if root is not None else []
        while stack:
            n = stack.pop()
            if isinstance(n, yaml.MappingNode):
                keys = set()
                for kn, vn in n.value:
                    if kn.tag == "tag:yaml.org,2002:merge" or not isinstance(
                        kn, yaml.ScalarNode
                    ):
                        return None
                    key = (kn.tag, kn.value)
                    if key in keys:
                        return None
                    keys.add(key)
                    stack.append(vn)
            elif isinstance(n, yaml.SequenceNode):
                stack.extend(n.value)
        doc = yaml.safe_load(text)
    except Exception:
        return None
    return doc if isinstance(doc, dict) else None


def _canon(node):
    """JSON-able canonical form: keys tagged with their YAML type, so `1` and
    `"1"` (or `on` → True) never collide; non-JSON scalars by type + repr."""
    if isinstance(node, dict):
        return {f"{type(k).__name__}:{k}": _canon(v) for k, v in node.items()}
    if isinstance(node, list):
        return [_canon(x) for x in node]
    if node is None or isinstance(node, (str, bool, int, float)):
        return node
    return {"__yaml__": type(node).__name__, "repr": repr(node)}


def job_pin(text: str, job_id: str):
    """`sha256:<hex>` over the canonical JSON of {the job, and EVERY top-level
    key of the workflow except `jobs`}, or None when the job cannot be pinned
    (strict load fails, no such job, job not a mapping, or the triggers are
    spelled both `on` and as YAML 1.1's `True`).  The helper the allowlist's
    `pin` comes from.

    r11 (Gemini t2 r1 on PR #838): the triggers are pinned — a new
    `pull_request_target` / `workflow_run` trigger would run the same steps,
    with the same grant, in a new context.  r12 (arch N1): every top-level key
    but `jobs` is pinned (on, permissions, concurrency, env, defaults, name,
    run-name and any future key), not a named list."""
    doc = _strict_doc(text)
    if doc is None:
        return None
    jobs = doc.get("jobs")
    if not isinstance(jobs, dict) or not isinstance(jobs.get(job_id), dict):
        return None
    # PyYAML (YAML 1.1) reads an unquoted `on` key as True
    if "on" in doc and True in doc:
        return None
    # a bare `on` (True) and a quoted "on" pin the same
    workflow = {("on" if k is True else k): v for k, v in doc.items() if k != "jobs"}
    payload = {"job": jobs[job_id], "workflow": workflow}
    try:
        blob = json.dumps(
            _canon(payload), sort_keys=True, separators=(",", ":"), ensure_ascii=False
        )
    except (ValueError, RecursionError):
        return None
    return "sha256:" + hashlib.sha256(blob.encode("utf-8")).hexdigest()


def _steps_bounded(job: dict) -> bool:
    """r12 (arch B1): True iff everything the job executes is inside its pin —
    see the rule above `_PIN_RE`.  Anything else → False (no exemption)."""
    if "container" in job or "services" in job:
        return False
    if not _hosted_runner(job):
        return False  # r15: a self-hosted workspace persists between jobs
    if _needs_data_leak(job):
        return False
    steps = job.get("steps")
    if not isinstance(steps, list) or not steps:
        return False
    for st in steps:
        if not isinstance(st, dict) or ("run" in st) == ("uses" in st):
            return False
        if "run" in st:
            if not isinstance(st["run"], str):
                return False
            continue
        u = st["uses"]
        if not isinstance(u, str) or not _PINNED_USES_RE.match(u):
            return False  # local ./ action, docker://, or a mutable ref
        repo = "/".join(u.split("@", 1)[0].split("/")[:2]).lower()
        if repo == CHECKOUT_ACTION:
            return False  # a checkout puts repo files in reach of `run:`
        if "download-artifact" in repo:
            return False  # an artifact an unpinned job uploaded
        if repo == CACHE_ACTION:
            return False  # a cache an unpinned job may have written
    return True


def _allowlisted_jobs(path: str, text: str) -> dict:
    """{job_id: frozenset(write scopes)} for this workflow's jobs that the
    BASE allowlist clears (scopes within the entry, pin matches); else {}."""
    allow = load_lane_allowlist()
    if not allow:
        return {}
    mine = {j: v for (wf, j), v in allow.items() if wf == path}
    if not mine:
        return {}
    doc = _strict_doc(text)
    if doc is None or not isinstance(doc.get("jobs"), dict):
        return {}
    out = {}
    for job, (scopes, pin) in mine.items():
        j = doc["jobs"].get(job)
        if not isinstance(j, dict) or "uses" in j:
            continue
        if not _steps_bounded(j):
            continue
        if not _runs_on_spelled_as_parsed(text, job):
            continue  # r15: parser and text disagree on the runner
        perms = j.get("permissions")
        if not isinstance(perms, dict):
            continue
        # any value other than read / none counts as a write here (stricter)
        writes = {
            str(k) for k, v in perms.items() if str(v).strip() not in ("read", "none")
        }
        if not writes or not writes <= scopes:
            continue
        if job_pin(text, job) != pin:
            continue
        out[job] = frozenset(writes)
    return out


def _drop_comment_lines(text: str) -> str:
    """Full-line `#` comments removed (only used once a job is allowlisted: a
    comment naming the scope must not out-count the one exempt grant).
    Inline trailing comments are NOT stripped: a scope named there still counts,
    which can only add power (fails closed)."""
    return "\n".join(ln for ln in text.split("\n") if not ln.lstrip().startswith("#"))


ACTIONS_DIR = ".github/actions/"
ACTION_FILES = ("action.yml", "action.yaml")
_HEAD_ROOT = None  # set by check(head_root=...) — the PR head checkout


# Bounded reads: no workflow, action or gate script is anywhere near this size.
# A larger file (or an endless device such as /dev/zero reached some other way)
# is never slurped: reading stops at MAX_READ_BYTES + 1 and the file counts as
# unreadable → power / fail closed (2026-11-26 host OOM from an unbounded read).
MAX_READ_BYTES = 1 << 20


def _read(path: str):
    """File text, or None on ANY read failure (OSError, bad UTF-8, or a file
    larger than MAX_READ_BYTES — read is bounded, never the whole file)."""
    try:
        with open(path, "rb") as fh:
            data = fh.read(MAX_READ_BYTES + 1)
    except OSError:
        return None
    if len(data) > MAX_READ_BYTES:
        return None
    try:
        return data.decode("utf-8")
    except UnicodeDecodeError:
        return None


_PY_IDENT_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")


def _module_files(root: str, parts: list) -> set:
    """r20: the `scripts/` files importing the dotted module `parts` (relative
    to scripts/) executes: every enclosing package's __init__.py plus the
    module itself as `….py` or `…/__init__.py` — whichever exist."""
    out: set = set()
    d = "scripts"
    for i, part in enumerate(parts):
        if not _PY_IDENT_RE.fullmatch(part):
            return out
        d = f"{d}/{part}"
        init = f"{d}/__init__.py"
        if os.path.isfile(os.path.join(root, init)):
            out.add(init)
        if i == len(parts) - 1 and os.path.isfile(os.path.join(root, d + ".py")):
            out.add(d + ".py")
    return out


def _module_roots(parts: list) -> list:
    """The ways a dotted name can land under scripts/: with scripts/ itself
    on sys.path (`python3 scripts/x.py` → `import pk.sub`), or from the repo
    root as the `scripts` package (`import scripts.t`)."""
    roots = [parts]
    if parts and parts[0] == "scripts":
        roots.append(parts[1:])
    return roots


def _script_imports(text: str, root: str, path=None):
    """`scripts/` files a script's imports execute, or None if unparseable
    (r20: a too-deep / too-large tree — RecursionError, MemoryError — too).
    r20 (code review B5-B8): full dotted names (`import scripts.t`,
    `import pk.sub`), `from M import n` as module M and as submodule M.n, and
    relative imports (`from . import t`) resolved against `path`'s package.
    A name resolving to nothing under scripts/ is not a scripts import."""
    try:
        tree = ast.parse(text)
    except (SyntaxError, ValueError, RecursionError, MemoryError):
        return None
    pkg = posixpath.dirname(path).split("/")[1:] if path else None
    out: set = set()
    for node in ast.walk(tree):
        targets = []  # dotted parts relative to a module root
        if isinstance(node, ast.Import):
            targets = [a.name.split(".") for a in node.names]
        elif isinstance(node, ast.ImportFrom):
            mod = node.module.split(".") if node.module else []
            if node.level:
                if pkg is None or node.level - 1 > len(pkg):
                    continue  # no anchor, or climbs above scripts/: not ours
                base = pkg[: len(pkg) - (node.level - 1)]
                parts = base + mod
                targets = [parts] + [parts + [a.name] for a in node.names]
                for t in targets:
                    out |= _module_files(root, t)
                continue
            targets = [mod] + [mod + [a.name] for a in node.names if mod]
        for t in targets:
            for r in _module_roots(t):
                out |= _module_files(root, r)
                if r is not t and os.path.isfile(
                    os.path.join(root, "scripts/__init__.py")
                ):
                    out.add("scripts/__init__.py")
    return out


def _yaml_strings(node, out=None) -> list:
    """Every key and scalar value under `node`, as text (comments are gone)."""
    out = [] if out is None else out
    if isinstance(node, dict):
        for k, v in node.items():
            out.append(str(k))
            _yaml_strings(v, out)
    elif isinstance(node, list):
        for x in node:
            _yaml_strings(x, out)
    elif node is not None:
        out.append(str(node))
    return out


def _json_text(node) -> str:
    """A parsed sub-tree as text `_permissions_power` can re-read (JSON is YAML;
    no YAML emitter, so every yaml call in the gate stays a SafeLoader parse)."""
    return json.dumps(node, default=str)


def _uses_lines(node, out=None) -> list:
    """`uses: <value>` / `working-directory: <value>` for every such key under
    `node` (for `_LOCAL_USES_RE` and `_runs_from_scripts_dir`)."""
    out = [] if out is None else out
    if isinstance(node, dict):
        for k, v in node.items():
            if str(k) in ("uses", "working-directory") and isinstance(v, str):
                out.append(f"{k}: {v}")
            _uses_lines(v, out)
    elif isinstance(node, list):
        for x in node:
            _uses_lines(x, out)
    return out


def _frag_text(node) -> str:
    """A followed fragment as text: its raw strings (for `scripts/` refs) plus
    one `uses: …` / `working-directory: …` line per such key; a `_Frag`, so
    the glob / task-runner checks see its parsed strings and `run:` values."""
    strs = _yaml_strings(node)
    f = _Frag("\n".join(strs + _uses_lines(node)) + "\n")
    f.strings = strs
    f.runs = _run_values(node)
    f.shells = _run_values(node, "shell")
    return f


def _node_power(node, exempt_jobs=frozenset()) -> bool:
    """The ONE power test on a parsed sub-tree: `_WF_POWER_RE` over its strings,
    `_permissions_power` over its JSON text (a non-mapping node → power)."""
    if not isinstance(node, dict):
        return True
    if _WF_POWER_RE.search("\n".join(_yaml_strings(node))):
        return True
    return _permissions_power(_json_text(node), exempt_jobs)


# r6: a step that can hand what it holds to LATER steps / downstream jobs
_LEAK_RE = re.compile(r"GITHUB_(?:ENV|OUTPUT|PATH|STATE)\b", re.IGNORECASE)
# r9 (Red Team F1): credential persistence by a shell step or the scripts it
# runs — named forms (gh auth, git config, credential files, registry logins,
# ssh/gpg agents, the home directory, printenv) …
_PERSIST_RE = re.compile(
    r"\bgh[ \t]+auth\b|\bgit[ \t]+config\b|\binsteadof\b|credential\.helper"
    r"|extraheader|\.netrc\b|\.npmrc\b|\.pypirc\b|\.git-credentials\b"
    r"|\.docker/config|\b(?:docker|podman|buildah|skopeo|helm|npm|oras)[ \t]+login\b"
    r"|\b(?:npm|yarn|pnpm|pip|poetry)[ \t]+config\b|\bssh-add\b|\bssh-agent\b"
    r"|\bgpg\b|~/|\$\{?HOME\b|\bprintenv\b|\bsetx?[ \t]+-a\b",
    re.IGNORECASE,
)
# … and any redirection or tee in a power step's `run:` (or a shell script it
# runs): the line may write a secret, or an env var holding one, to a file.
_REDIRECT_RE = re.compile(r">|\btee\b")
# … and any file write in a Python script a power step runs.
_PY_WRITE_RE = re.compile(
    r"\.write(?:_text|_bytes)?[ \t]*\(|\bos\.(?:system|putenv)\b|\bshutil\.copy"
)


def _step_leaks(step, root: str) -> bool:
    """#877 r6: True if a (power) step can pass its power on (fail closed):
    - its text names GITHUB_ENV / GITHUB_OUTPUT / GITHUB_PATH / GITHUB_STATE;
    - it `uses:` anything but `actions/checkout@…` with `persist-credentials`
      literally false (bool false or 'false'): checkout persists its token in
      .git/config by default, and any other action can export (core.
      exportVariable / setOutput write those files without naming them);
    - r9 (F1): its text names a credential-persistence form (`_PERSIST_RE`),
      or its `run:` redirects / tees (`_REDIRECT_RE`);
    - a `scripts/…` file it runs (judging copy; transitively through refs and
      `scripts/` imports) names one of those files or a persistence form,
      redirects / tees (shell) or writes a file (Python), runs a glob, or
      is refused by the deny-by-default run scan (`_run_denied`: a
      quote-stripped runner token anywhere, or a shell outside the one safe
      `sh file.sh args` form), or cannot be read/parsed;
    - its shape is not the expected one."""
    if not isinstance(step, dict):
        return True
    strs = "\n".join(_yaml_strings(step))
    if _LEAK_RE.search(strs) or _PERSIST_RE.search(strs):
        return True
    run = step.get("run")
    if run is not None and (not isinstance(run, str) or _REDIRECT_RE.search(run)):
        return True
    uses = step.get("uses")
    if uses is not None:
        if not isinstance(uses, str):
            return True
        if not uses.strip().lower().startswith("actions/checkout@"):
            return True
        w = step.get("with")
        w = {} if w is None else w
        if not isinstance(w, dict):
            return True
        pc = w.get("persist-credentials", True)
        if not (pc is False or pc == "false"):
            return True
    seen: set = set()
    refs = _script_refs(_frag_text(step))
    if refs is None:
        return True
    todo = set(refs)
    while todo:
        ref = todo.pop()
        if ref in seen:
            continue
        seen.add(ref)
        full = os.path.join(root, ref)
        if not os.path.isfile(full):
            continue  # not a file (fragment / prose), as in workflow_scripts
        t = _read(full)
        if t is None or _LEAK_RE.search(t):
            return True
        kind = "py" if ref.endswith(".py") else "sh"
        body = _drop_comment_lines(t)
        if _PERSIST_RE.search(body):
            return True
        if (_PY_WRITE_RE if kind == "py" else _REDIRECT_RE).search(body):
            return True
        more = _script_refs(t, file_kind=kind)
        if more is None:
            return True
        todo.update(more)
        if ref.endswith(".py"):
            imps = _script_imports(t, root, ref)
            if imps is None:
                return True
            todo.update(imps)
    return False


def _power_fragments(
    path: str, text: str, is_action: bool = False, root: str = REPO_ROOT
) -> list:
    """#877 r5: the parts of a POWER workflow (or composite action) that run
    with that power, as texts to follow for `scripts/…` refs and local
    `uses:`.  `[text]` (the whole file) whenever attribution is not certain.

    - workflow level: power anywhere outside `jobs` (permissions, env,
      defaults, `on`) → every job, every step: whole file.
    - job level: workflow power, or power in the job outside `steps` (its
      permissions — minus the allowlisted-job exemption — env, container,
      services, a reusable call's uses/with/secrets) → the whole job.
    - step level: job power, or power in the step itself.  A step is also
      followed when ANY LATER step of its job is power: an earlier step can
      steer a later one (GITHUB_ENV / GITHUB_PATH / BASH_ENV / the workspace).
    - r6: after a power step that LEAKS (`_step_leaks`: GITHUB_ENV/OUTPUT/
      PATH/STATE, a persisted checkout token, any other action), every later
      step of its job is power, and every job that (transitively) `needs` that
      job is power, whole.
    - a power job pulls in, whole, every job it `needs` (transitively): their
      outputs and artifacts feed it.
    - job-level text of a job with any followed step is followed (its env and
      defaults reach those steps); workflow-level text minus `on` likewise.
    Fails closed to the whole file on: no strict parse (`_strict_doc`), any
    unexpected shape, a `scripts/…` ref in the comment-stripped text that no
    parsed node carries, or no power source found at all."""
    whole = [text]
    doc = _strict_doc(text)
    if doc is None:
        return whole
    try:
        refs_text = _plain_refs(_drop_comment_lines(text))
        refs_doc = _plain_refs("\n".join(_yaml_strings(doc)))
        if refs_text is None or refs_doc is None or not refs_text <= refs_doc:
            return whole  # a ref the parser does not carry: cannot attribute
        if is_action:
            runs = doc.get("runs")
            if not isinstance(runs, dict) or not isinstance(runs.get("steps"), list):
                return whole  # docker / node action, or odd shape
            top = {k: v for k, v in doc.items() if k != "runs"}
            top["runs"] = {k: v for k, v in runs.items() if k != "steps"}
            jobs = {"<action>": {"steps": runs["steps"]}}
            exempt: frozenset = frozenset()
            follow_top = top
        else:
            jobs = doc.get("jobs")
            if not isinstance(jobs, dict) or not jobs:
                return whole
            top = {k: v for k, v in doc.items() if k != "jobs"}
            follow_top = {k: v for k, v in top.items() if k not in ("on", True)}
            exempt = frozenset(_allowlisted_jobs(path, text))
        if _node_power(top):
            return whole
        job_power, direct, needs_of = {}, {}, {}
        for jid, job in jobs.items():
            if not isinstance(job, dict):
                return whole
            steps = job.get("steps", [])
            if not isinstance(steps, list) or not all(
                isinstance(x, dict) for x in steps
            ):
                return whole
            needs = job.get("needs", [])
            needs = [needs] if isinstance(needs, str) else needs
            if not isinstance(needs, list) or any(n not in jobs for n in needs):
                return whole
            needs_of[jid] = needs
            jtop = {k: v for k, v in job.items() if k != "steps"}
            job_power[jid] = _node_power({"jobs": {jid: jtop}}, exempt)
            direct[jid] = [_node_power(x) for x in steps]
        leaks: dict = {}

        def leak(jid, i):
            if (jid, i) not in leaks:
                leaks[(jid, i)] = _step_leaks(jobs[jid]["steps"][i], root)
            return leaks[(jid, i)]

        step_eff: dict = {}
        tainted = {j: False for j in jobs}  # a leaking power step in this job
        changed = True
        while changed:
            changed = False
            for jid in jobs:
                fwd, leaked = [], False
                for i, d in enumerate(direct[jid]):
                    p = job_power[jid] or d or leaked
                    fwd.append(p)
                    if p and not leaked and leak(jid, i):
                        leaked = True
                eff, later = [], False
                for x in reversed(fwd):
                    later = later or x
                    eff.append(later)
                eff.reverse()
                step_eff[jid] = eff
                upstream_taint = any(tainted[n] for n in needs_of[jid])
                if (leaked or upstream_taint) and not tainted[jid]:
                    tainted[jid] = changed = True  # transitive downstream
                if upstream_taint and not job_power[jid]:
                    job_power[jid] = changed = True
                if job_power[jid] or any(eff):
                    # a job with any power pulls in every job it needs, whole
                    for n in needs_of[jid]:
                        if not job_power[n]:
                            job_power[n] = changed = True
        if not any(job_power[j] or any(step_eff[j]) for j in jobs):
            return whole  # power detected but not located: fail closed
        out = []
        for jid, job in jobs.items():
            if job_power[jid]:
                out.append(_frag_text(job))
            elif any(step_eff[jid]):
                out.append(_frag_text({k: v for k, v in job.items() if k != "steps"}))
                out.extend(
                    _frag_text(x)
                    for x, e in zip(job.get("steps", []), step_eff[jid])
                    if e
                )
        out.append(_frag_text(follow_top))
        return out
    except Exception:
        return whole


def _power_action_scripts(root: str, texts=None):
    """#877: `scripts/…` paths referenced by every composite action
    (`.github/actions/**/action.yml|yaml`) in the JUDGING copy that has power by
    `_text_has_power`.  No actions directory → empty set (not an error).  A
    directory that exists but cannot be walked, or an action file that cannot
    be read → None (fail closed).  A symlinked action file is power.  Each
    power action's text is appended to `texts` (if given) so its own local
    `uses:` can be followed."""
    top = os.path.join(root, ACTIONS_DIR.rstrip("/"))
    if not os.path.lexists(top):
        return set()
    if os.path.islink(top) or not os.path.isdir(top):
        return None
    errors: list = []
    found = set()
    for d, dirs, files in os.walk(top, onerror=errors.append):
        if any(os.path.islink(os.path.join(d, x)) for x in dirs):
            return None  # os.walk does not follow it: an unseen action, fail closed
        for n in files:
            if n not in ACTION_FILES:
                continue
            full = os.path.join(d, n)
            rel = os.path.relpath(full, root).replace(os.sep, "/")
            text = _read(full)
            if text is None:
                return None
            if os.path.islink(full) or _text_has_power(rel, text):
                frags = (
                    [text]
                    if os.path.islink(full)
                    else _power_fragments(rel, text, is_action=True, root=root)
                )
                for f in frags:
                    refs = _script_refs(f)
                    if refs is None:
                        return None
                    found.update(refs)
                if texts is not None:
                    texts.extend(frags)
    if errors:
        return None
    return found


# A local action / reusable-workflow call: `uses: ./<path>` (optionally quoted).
# `,` `]` `}` end the path too, so flow style (`- {uses: ./x}`) yields `x`.
_LOCAL_USES_RE = re.compile(r"(?<![\w.-])uses\s*:\s*[\"']?\./([^\s\"'#,\]}]*)")


def _local_action_scripts(root: str, texts):
    """#877: `scripts/…` paths referenced by every LOCAL action (`uses: ./<dir>`,
    its `action.yml|yaml`) or local reusable workflow (`uses: ./<file>.yml`)
    that one of `texts` (lane / power workflows, power actions) calls — and,
    transitively, every local `uses:` inside those.  A called action runs with
    the caller's token, so its OWN power is not consulted.  A visited set stops
    cycles.  Full-line comments are ignored.  None (fail closed) if a reference
    escapes the repo (by path or by a symlink resolving outside it), or its
    action file / workflow is missing or unreadable."""
    found: set = set()
    seen: set = set()
    todo = list(texts)
    real_root = os.path.realpath(root)
    while todo:
        # G1 (PR #878 Gemini t2): full-line comments dropped first, so a
        # commented-out `# uses: ./gone` cannot void the derivation.  The regex
        # stays unanchored: flow style `- {uses: ./x}` is still followed.  An
        # inline trailing comment naming a missing action still fails closed.
        for ref in _LOCAL_USES_RE.findall(_drop_comment_lines(todo.pop())):
            rel = os.path.normpath(ref.rstrip("/") or ".")
            if rel in seen:
                continue
            seen.add(rel)
            if os.path.isabs(rel) or rel == ".." or rel.startswith(".." + os.sep):
                return None
            full = os.path.join(root, rel)
            if rel.endswith((".yml", ".yaml")):
                cands = [full]
            else:
                cands = [os.path.join(full, n) for n in ACTION_FILES]
            hits = [x for x in cands if os.path.lexists(x)]
            if not hits:
                return None
            for x in hits:
                # G2: a symlink (anywhere on the path) resolving outside the
                # judging copy is never read — fail closed
                rx = os.path.realpath(x)
                if os.path.commonpath([rx, real_root]) != real_root:
                    return None
                text = _read(x)
                if text is None:
                    return None
                refs = _script_refs(text)
                if refs is None:
                    return None
                found.update(refs)
                todo.append(text)
    return found


# r20 (code review): a followed file that is neither .py nor .sh is read by its
# shebang; with none it is data (allow-listed extension), a Python script when
# something runs it as `python… scripts/<it>`, and otherwise fails closed.
_DATA_EXTS = frozenset({".json", ".yml", ".yaml", ".toml", ".txt", ".md", ".csv"})
_PY_INVOKE_RE = re.compile(
    r"(?<![\w.-])python[0-9.]*(?:[ \t]+-[A-Za-z]+)*[ \t]+[\"']?(?:\./)?"
    r"(scripts/[A-Za-z0-9_./-]*[A-Za-z0-9_])"
)


def _py_invoked(text: str) -> set:
    """Normalised `scripts/` paths `text` runs with a python interpreter."""
    out = set()
    for ref in _PY_INVOKE_RE.findall(text):
        n = _norm_ref(ref)
        if n is not None:
            out.add(n)
    return out


def _follow_kind(path: str, text: str) -> str:
    """ "py" / "sh" / "data" / "unknown" (no shebang, not data) / "deny" (a
    shebang naming an interpreter the follow cannot read)."""
    ext = posixpath.splitext(path)[1].lower()
    if ext == ".py":
        return "py"
    if ext == ".sh":
        return "sh"
    first = text.split("\n", 1)[0]
    if first.startswith("#!"):
        toks = first[2:].split()
        if not toks:
            return "deny"
        name = posixpath.basename(toks[0])
        if name == "env":
            rest = [t for t in toks[1:] if not t.startswith("-") and "=" not in t]
            if not rest:
                return "deny"
            name = posixpath.basename(rest[0])
        if name.startswith("python"):
            return "py"
        if name in _SHELL_NAMES:
            return "sh"
        return "deny"
    if ext in _DATA_EXTS:
        return "data"
    return "unknown"


def workflow_scripts(root: str = REPO_ROOT):
    """`scripts/…` paths the lane workflows, the power workflows AND the power
    composite actions (`_power_action_scripts`) reference, plus those of every
    local action / reusable workflow they call (`_local_action_scripts`),
    plus their transitive `scripts/` imports.  A power workflow (#877) is any
    other `.github/workflows/*.yml|yaml` whose JUDGING copy (`root`) has power
    by the backstop's own test (`_text_has_power`): a PR editing only a script a
    write-holding workflow runs changes what that power executes, so it is lane.
    None (callers fail closed) if the workflow directory cannot be listed, or any
    lane workflow, any other workflow file, or any referenced .py script cannot
    be read or parsed — a partial read fails open.  Within a power workflow or
    action only the parts that hold the power are followed (`_power_fragments`,
    fail closed to the whole file)."""
    found = set()
    power_texts: list = []  # lane + power callers whose local `uses:` are followed
    for n in LANE_WORKFLOWS:
        text = _read(os.path.join(root, WF_DIR, n))
        if text is None:
            return None
        refs = _script_refs(text)
        if refs is None:
            return None
        found.update(refs)
        power_texts.append(text)
    try:
        names = sorted(os.listdir(os.path.join(root, WF_DIR)))
    except OSError:
        return None
    for n in names:
        if n in LANE_WORKFLOWS or not n.endswith((".yml", ".yaml")):
            continue
        full = os.path.join(root, WF_DIR, n)
        if os.path.isdir(full) and not os.path.islink(full):
            continue  # GitHub runs top-level workflow files only
        text = _read(full)  # bounded: a link to /dev/zero → None, never a hang
        if text is None:
            return None
        # a symlinked workflow is power without judging what it points at
        if os.path.islink(full) or _text_has_power(WF_DIR + n, text):
            # r5: only the jobs / steps that hold the power (else the whole file)
            frags = (
                [text]
                if os.path.islink(full)
                else _power_fragments(WF_DIR + n, text, root=root)
            )
            for f in frags:
                refs = _script_refs(f)
                if refs is None:
                    return None
                found.update(refs)
            power_texts.extend(frags)
    acts = _power_action_scripts(root, power_texts)
    if acts is None:
        return None
    found.update(acts)
    local = _local_action_scripts(root, power_texts)
    if local is None:
        return None
    found.update(local)
    # Transitive follow (r17, Red Team F1): a `.py` adds its `scripts/` imports
    # AND the literal `scripts/` refs inside its subprocess / os / runpy spawn
    # calls (`_follow_py_refs`, an AST walk); a `.sh` adds the refs its
    # source names, under the same deny-by-default run scan and glob check as a
    # run: (`_script_refs(…, file_kind="sh")`).  Any unreadable / unparseable /
    # refused file, or a ref escaping scripts/ → None (fail closed).
    # r20 (code review): every file in `found` is followed by its kind
    # (`_follow_kind`: extension, else shebang, else data / python-invoked /
    # fail closed); a file inside scripts/ whose real path leaves scripts/ (a
    # symlink escape) fails closed, and one pointing elsewhere inside scripts/
    # adds its target too (an edit to the target is the same execution).
    real_scripts = os.path.realpath(os.path.join(root, "scripts"))
    py_invoked: set = set()
    for t in power_texts:
        py_invoked |= _py_invoked(t)
    todo = sorted(found)
    deferred: list = []
    done: set = set()
    while todo or deferred:
        if not todo:
            # a no-shebang, non-data file: python only if something runs it so
            ready = [d for d in deferred if d in py_invoked]
            if not ready:
                return None
            deferred = [d for d in deferred if d not in py_invoked]
            todo.extend(ready)
            for r in ready:
                done.discard(r)
        p = todo.pop()
        if p in done:
            continue
        done.add(p)
        full = os.path.join(root, p)
        if not os.path.isfile(full):
            continue  # a referenced path that is not a file (fragment / prose)
        rp = os.path.realpath(full)
        if os.path.commonpath([rp, real_scripts]) != real_scripts:
            return None  # resolves outside scripts/ (symlink escape)
        target = "scripts/" + os.path.relpath(rp, real_scripts).replace(os.sep, "/")
        if target != p and target not in found:
            found.add(target)
            todo.append(target)
        text = _read(full)
        if text is None:
            return None
        kind = _follow_kind(p, text)
        if kind == "unknown" and p in py_invoked:
            kind = "py"
        if kind == "deny":
            return None
        if kind == "data":
            continue
        if kind == "unknown":
            deferred.append(p)
            continue
        if kind == "py":
            imports = _script_imports(text, root, p)
            literal = _follow_py_refs(text)
            spawn_texts = _spawn_call_texts(text)
            if imports is None or literal is None or spawn_texts is None:
                return None
            for t in spawn_texts:
                py_invoked |= _py_invoked(t)
            new = imports | literal
        else:
            new = _follow_sh_refs(text)
            if new is None:
                return None
            py_invoked |= _py_invoked(_drop_comment_lines(text))
        for m in new - found:
            found.add(m)
            todo.append(m)
    return found


# r17 (Red Team F1, option 2), r18 (Gemini r10): the calls through which a
# Python script runs another file.  Only string constants INSIDE these calls'
# arguments are read (never prose, docstrings or test fixtures).
_SPAWN_CALLS = {
    "subprocess": frozenset(
        {
            "run",
            "call",
            "check_call",
            "check_output",
            "Popen",
            "getoutput",
            "getstatusoutput",
        }
    ),
    "os": frozenset({"system", "popen"}),
    "runpy": frozenset({"run_path", "run_module"}),
    "asyncio": frozenset({"create_subprocess_exec", "create_subprocess_shell"}),
    "pty": frozenset({"spawn"}),
}
_OS_SPAWN_PREFIXES = ("exec", "spawn", "posix_spawn")
_RUN_MODULE = ("runpy", "run_module")  # its first constant is a module name
_PARTIAL = ("functools", "partial")  # partial(<spawn fn>, args…)
_ALIASED_MODULES = frozenset(_SPAWN_CALLS) | {"functools"}


def _is_spawn_call(mod: str, name: str) -> bool:
    if name in _SPAWN_CALLS.get(mod, ()):
        return True
    return mod == "os" and name.startswith(_OS_SPAWN_PREFIXES)


def _fold_str(node):
    """A str constant, or a `+` chain of them folded into one string; else None
    (r18: `"scripts/" + "x.py"` is one ref, not two words)."""
    if isinstance(node, ast.Constant) and isinstance(node.value, str):
        return node.value
    if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Add):
        left, right = _fold_str(node.left), _fold_str(node.right)
        if left is not None and right is not None:
            return left + right
    return None


def _call_strs(nodes) -> list:
    """Every (folded) str constant anywhere inside `nodes`, in source order
    (so `["python3", "-m", "scripts.x"]` joins as `python3 -m scripts.x`)."""
    out: list = []
    todo = list(reversed(list(nodes)))
    while todo:
        n = todo.pop()
        folded = _fold_str(n)
        if folded is not None:
            out.append(folded)
            continue
        todo.extend(reversed(list(ast.iter_child_nodes(n))))
    return out


def _run_module_text(pos: list, kws: list) -> str:
    """r19 (Gemini r11): runpy.run_module's module name — the `mod_name=`
    keyword wherever it sits, else the first positional — read as `-m <name>`;
    every other argument's constants are space-joined after it as usual."""
    mod = next((k.value for k in kws if k.arg == "mod_name"), None)
    if mod is None and pos:
        mod = pos[0]
    rest = [a for a in pos + [k.value for k in kws] if a is not mod]
    name = _fold_str(mod) if mod is not None else None
    head = "-m " + name if name is not None else ""
    return " ".join([head] + _call_strs(rest))


def _follow_py_refs(text: str):
    """r17/r18: `scripts/` refs a followed Python script passes to a spawn call
    (see `_spawn_call_texts`); None (fail closed) on a SyntaxError / too-deep
    tree, or a ref in such a call escaping scripts/."""
    texts = _spawn_call_texts(text)
    if texts is None:
        return None
    out: set = set()
    for joined in texts:
        refs = _plain_refs(joined)
        if refs is None:
            return None
        out |= refs
    return out


def _spawn_call_texts(text: str):
    """r17/r18: the text each spawn call in a Python script passes
    (`_SPAWN_CALLS`, os.exec* / os.spawn* / os.posix_spawn*), matched by
    `mod.fn(...)` (module aliases followed) or a direct `from mod import fn
    [as x]`; also `functools.partial(<spawn fn>, …)`.  The (folded) string
    constants in a call's arguments are space-joined and read with
    `_plain_refs` (so `["python3", "-m", "scripts.x"]` maps too); for
    `runpy.run_module` they are read as `-m <name>`.  A list of those joined
    texts, or None on a SyntaxError / too-deep tree."""
    try:
        tree = ast.parse(text)
        mod_alias: dict = {}
        direct: dict = {}
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                for a in node.names:
                    if a.name in _ALIASED_MODULES:
                        mod_alias[a.asname or a.name] = a.name
            elif isinstance(node, ast.ImportFrom) and not node.level:
                if node.module in _ALIASED_MODULES:
                    for a in node.names:
                        direct[a.asname or a.name] = (node.module, a.name)

        def resolve(f):
            if isinstance(f, ast.Attribute) and isinstance(f.value, ast.Name):
                if f.value.id in mod_alias:
                    return (mod_alias[f.value.id], f.attr)
            elif isinstance(f, ast.Name) and f.id in direct:
                return direct[f.id]
            return None

        out: list = []
        for node in ast.walk(tree):
            if not isinstance(node, ast.Call):
                continue
            target = resolve(node.func)
            pos, kws = list(node.args), list(node.keywords)
            if target == _PARTIAL and node.args:
                target = resolve(node.args[0])
                pos = pos[1:]
            if target is None or not _is_spawn_call(*target):
                continue
            if target == _RUN_MODULE:
                joined = _run_module_text(pos, kws)
            else:
                joined = " ".join(_call_strs(pos + [k.value for k in kws]))
            out.append(joined)
        return out
    except (SyntaxError, ValueError, RecursionError, MemoryError):
        return None


def _follow_sh_refs(text: str):
    """r17: refs a followed shell script names (deny-by-default scan)."""
    return _script_refs(text, file_kind="sh")


def _workflow_has_power(path: str) -> bool:
    """Backstop (4): True if the changed workflow / composite action's head copy
    can write or merge.  No head checkout → True (fail closed); a symlink → True
    WITHOUT reading it (F4: a link to /dev/zero must not hang the judge);
    unreadable / non-UTF-8 → True; a deleted file → False."""
    if _HEAD_ROOT is None:
        return True
    full = os.path.join(_HEAD_ROOT, path)
    if os.path.islink(full):
        return True
    if not os.path.exists(full):
        return False
    text = _read(full)
    if text is None:
        return True
    return _text_has_power(path, text)


def _text_has_power(path: str, text: str) -> bool:
    """The one power test, on a workflow / action file's text (`path` is its
    repo-relative path: it selects the YAML walk and the allowlist entries).
    Shared by the changed-file backstop and the power-workflow script follow."""
    if _WF_POWER_RE.search(text):
        return True
    exempt = {}
    if path.startswith(WF_DIR) and path.endswith((".yml", ".yaml")):
        exempt = _allowlisted_jobs(path, text)
    if path.endswith((".yml", ".yaml")) and _permissions_power(text, frozenset(exempt)):
        return True
    # text second line: every `<scope>: write` beyond the allowlisted grants
    # (one per cleared scope) is power — a duplicate key or a second grant the
    # parser dropped still out-counts the exemption.  r11: an exempt grant the
    # text line does NOT see (e.g. a YAML-escaped key) means parser and text
    # disagree → the whole workflow is power; an exemption never becomes credit.
    left = {}
    scan = _drop_comment_lines(text) if exempt else text
    for m in _WF_WRITE_SCOPE_RE.finditer(scan):
        if m.group(1) not in NON_MERGE_WRITE_SCOPES:
            left[m.group(1)] = left.get(m.group(1), 0) + 1
    need = {}
    for scopes in exempt.values():
        for s in scopes:
            need[s] = need.get(s, 0) + 1
    for s, n in need.items():
        if left.get(s, 0) < n:
            return True
        left[s] -= n
    return any(n > 0 for n in left.values())


def _action_dir_has_power(path: str) -> bool:
    """G5: a changed file under .github/actions/ is power if it, or the nearest
    enclosing action.yml / action.yaml in the head copy, is power.  No enclosing
    action file, or no head copy → power (fail closed)."""
    if _HEAD_ROOT is None:
        return True
    if _workflow_has_power(path):
        return True
    d = os.path.dirname(path)
    while d.startswith(ACTIONS_DIR.rstrip("/")) and len(d) > len(
        ACTIONS_DIR.rstrip("/")
    ):
        for name in ACTION_FILES:
            cand = f"{d}/{name}"
            full = os.path.join(_HEAD_ROOT, cand)
            if os.path.islink(full) or os.path.exists(full):
                return _workflow_has_power(cand)
        d = os.path.dirname(d)
    return True


def _labels(labels) -> set:
    return {x.strip().casefold() for x in labels}


def is_theory_bearing(labels, changed) -> bool:
    """Paths decide; the `tier-3-review` label (case-folded) can only add."""
    if THEORY_LABEL in _labels(labels):
        return True
    return any(p.startswith(THEORY_PATHS) for p in changed)


def touches_lane(changed, root: str = REPO_ROOT) -> bool:
    try:
        derived = workflow_scripts(root)
    except (RecursionError, MemoryError):
        derived = None  # r20 backstop: never crash the judge; fail closed
    for raw in changed:
        # r15/r16: normalise once; EVERY check below sees the normal path
        # (`./.github/workflows/x.yml` is `.github/workflows/x.yml`)
        p = posixpath.normpath(raw)
        if any(p == lp or (lp.endswith("/") and p.startswith(lp)) for lp in LANE_PATHS):
            return True
        if os.path.basename(p) == "CODEOWNERS":
            return True
        if p.startswith(WF_DIR) and p[len(WF_DIR) :] in LANE_WORKFLOWS:
            return True
        if derived is None and p.startswith(("scripts/", WF_DIR, ACTIONS_DIR)):
            return True
        if derived is not None and p in derived:
            return True
        is_wf = p.startswith(WF_DIR) and p.endswith((".yml", ".yaml"))
        if is_wf and _workflow_has_power(p):
            return True
        if p.startswith(ACTIONS_DIR) and _action_dir_has_power(p):
            return True
    return False


def pure_housekeeping(labels, changed) -> bool:
    """True iff the PR is pure housekeeping per the 2026-11-24 ruling (#835).

    The `housekeeping` label match is exact (after strip): a near-miss fails closed.
    """
    return (
        HOUSEKEEPING_LABEL in {x.strip() for x in labels}
        and not is_theory_bearing(labels, changed)
        and not touches_lane(changed)
    )


def needs_beekeeper_boxes(labels, changed) -> bool:
    """Tier 2+ and not pure housekeeping → HVR + merge authorized must be ticked."""
    if pure_housekeeping(labels, changed):
        return False
    plain_tier1 = (
        TIER1_LABEL in _labels(labels)
        and not is_theory_bearing(labels, changed)
        and not touches_lane(changed)
    )
    return not plain_tier1


def _why_not_pure(labels, changed) -> str:
    if is_theory_bearing(labels, changed):
        return (
            "PR is theory-bearing (tier-3-review label or a path under "
            + ", ".join(THEORY_PATHS)
            + ")"
        )
    if touches_lane(changed):
        return "PR touches merge-lane / governance files (beekeeper-merged)"
    return "no `housekeeping` label"


DOC_URL = (
    "https://github.com/JamesPagetButler/inter/blob/main/github-best-practices.md"
    "#22-body"
)
LOCAL_DOC = "docs/workflows/review_tiers.md (Evidence-first discipline, item 8)"
FIX_HINT = (
    "tick the box, or ⊘-nil it with a reason (`- [ ] ~~option~~ ⊘ reason`) — "
    "the hand that owns the box ticks it; nothing auto-ticks"
)
ABSENT_FIX = (
    "add a `Sign-off required (merge-blocking):` list (or the "
    "`<!-- merge-blocking -->` sentinel) to the PR body per github-best-practices "
    "§2.2 so the sign-off state is assessable; the notifier shows 🟡 not-assessable "
    "until then"
)


def _annot(level: str, msg: str) -> None:
    """Emit a GitHub workflow command on one line.

    The message part is percent-escaped per the Actions toolkit (`%`→`%25`,
    `\r`→`%0D`, `\n`→`%0A`): a box text containing `%` or a line break must
    neither truncate the annotation nor start a second command.
    """
    esc = msg.replace("%", "%25").replace("\r", "%0D").replace("\n", "%0A")
    print(f"::{level}::{esc}")


def check(
    body: str, absent_blocks: bool = False, labels=None, changed=None, head_root=None
) -> int:
    """Return the exit code for `body` and print the actionable report.

    `labels`/`changed` are the PR's label names and changed paths; `None`
    means "not supplied", which fails closed for a nil'd beekeeper box.
    """
    global _HEAD_ROOT
    _HEAD_ROOT = head_root
    res = parse(body)
    n_un, n_t, n_nil = len(res["unticked"]), len(res["ticked"]), len(res["nil"])
    n_ev = len(res.get("evidence", []))
    # `evidence=` (the notifier-owned CI-green box, #815) is appended AFTER
    # `region=` so the stable `unticked=<n> …` prefix is unchanged.
    print(
        f"unticked={n_un} ticked={n_t} nil={n_nil} region={res['region']} "
        f"evidence={n_ev}"
    )
    scoped = labels is not None and changed is not None
    if (
        res["region"] == "absent"
        and scoped
        and (is_theory_bearing(labels, changed) or touches_lane(changed))
    ):
        # R1 on PR #838: deleting the region must not switch the #835 rules off.
        why = _why_not_pure(labels, changed)
        _annot(
            "error",
            f"Merge-blocking boxes: no §2.2 region on a theory / merge-lane PR ({why}) — "
            f"it must carry the region with ticked Human Visual Review and `merge "
            f"authorized` boxes (#835). {ABSENT_FIX}.",
        )
        return 1
    if res["region"] == "absent":
        msg = f"Merge-blocking boxes: no §2.2 region in the PR body — {ABSENT_FIX}."
        if absent_blocks:
            _annot("error", msg + f" (absence is BLOCKING here) See {DOC_URL}")
            return 1
        _annot("warning", msg + f" (not blocking in this configuration) See {DOC_URL}")
        return 0
    bk_nil = [t for t in res["nil"] if BEEKEEPER_NIL_RE.search(_norm(t))]
    if bk_nil:
        if not scoped:
            ok, why = False, "PR labels/changed files not supplied (fail closed)"
        else:
            ok = pure_housekeeping(labels, changed)
            why = "" if ok else _why_not_pure(labels, changed)
        if not ok:
            print(
                f"\nFAIL — {len(bk_nil)} beekeeper box(es) ⊘-nil'd on a PR that is "
                f"not pure housekeeping ({why}):"
            )
            for t in bk_nil:
                print(f"  - [ ] {t}")
                _annot(
                    "error",
                    f"⊘-nil'd beekeeper box on a non-housekeeping PR: {t} — HVR and "
                    f"`merge authorized` may be nil'd only on pure housekeeping "
                    f"({why}); when in doubt, treat it as theory (#835)",
                )
            print(f"Contract: {LOCAL_DOC}")
            return 1
    # #875: computed once (touches_lane derives the lane set from the repo).
    needs_bk = scoped and needs_beekeeper_boxes(labels, changed)
    if needs_bk:
        ticked_n = [_norm(t) for t in res["ticked"]]
        missing = [
            name
            for name, rx in (
                ("Human Visual Review (beekeeper)", HVR_BOX_RE),
                ("Merge authorized (beekeeper; QBP lane)", MA_BOX_RE),
            )
            if not any(rx.search(t) for t in ticked_n)
            and not any(rx.search(_norm(t)) for t in res["unticked"])
        ]
        if missing:
            why = _why_not_pure(labels, changed)
            print(
                f"\nFAIL — required beekeeper box(es) missing from the §2.2 region "
                f"on a Tier 2+ PR that is not pure housekeeping ({why}):"
            )
            for name in missing:
                print(f"  - [ ] {name}")
                _annot(
                    "error",
                    f"required beekeeper box missing: {name} — Tier 2+ PRs keep HVR and "
                    f"`merge authorized` except pure housekeeping ({why}); add the box "
                    f"to the merge-blocking region (#835)",
                )
            print(f"Contract: {LOCAL_DOC}")
            return 1
    # #875 AC1: on a PR that needs the beekeeper's boxes, the `merge authorized`
    # box is judged by the separate `Beekeeper: merge authorized` check, so this
    # verdict can go green BEFORE his last tick.  It must still be PRESENT (the
    # positive requirement above); HVR still has to be TICKED here.  A combined
    # "HVR + merge authorized" box is not split out (is_merge_authorized_box).
    # Pure housekeeping / plain Tier 1 / unscoped: today's behaviour (counted).
    unticked = res["unticked"]
    ma_pending = []
    if needs_bk:
        ma_pending = [t for t in unticked if is_merge_authorized_box(t)]
        unticked = [t for t in unticked if not is_merge_authorized_box(t)]
        for t in ma_pending:
            print(f"SPLIT (judged by `{MA_CHECK}`, not here): - [ ] {t}")
    n_un = len(unticked)
    if n_un > 0:
        print(
            f"\nFAIL — {n_un} merge-blocking sign-off box(es) unticked "
            f"(github-best-practices §2.2 region present):"
        )
        for t in unticked:
            print(f"  - [ ] {t}")
            _annot("error", f"unticked merge-blocking box: {t} — {FIX_HINT}")
        print(f"\nFix: {FIX_HINT}.")
        print(f"Contract: {DOC_URL}  ·  {LOCAL_DOC}")
        print("Edit the PR body; this check re-runs on `pull_request: edited`.")
        return 1
    split = (
        f"; {len(ma_pending)} `merge authorized` box(es) left to the "
        f"`{MA_CHECK}` check"
        if ma_pending
        else ""
    )
    _annot(
        "notice",
        f"Merge-blocking boxes: all clear ({n_t} ticked, {n_nil} ⊘-nil'd, "
        f"{n_ev} notifier-owned CI-green evidence, 0 unticked in the §2.2 "
        f"region{split}).",
    )
    return 0


def check_merge_authorized(
    body: str, absent_blocks: bool = False, labels=None, changed=None, head_root=None
) -> int:
    """#875 AC2: the `Beekeeper: merge authorized` verdict.  Exit 0 green, 1 red.

    Red until EVERY box in the §2.2 region naming `merge authorized` (MA_BOX_RE
    on normalised text — a combined "HVR + merge authorized" box included) is
    `- [x]`, and at least one is.  A ⊘-nil'd or ~~struck~~ box is NOT an
    authorization.  Every box `Merge-blocking boxes` leaves out (#875 AC1) is
    therefore required here: the two checks together block exactly what the one
    check blocked before.

    Not required → green with a notice: the PR is pure housekeeping (#835 ruling)
    or plain Tier 1 — `needs_beekeeper_boxes` is False, so `Merge-blocking boxes`
    still judges any merge-authorized box there exactly as before.  Labels /
    changed files not supplied → required (fail closed).  No §2.2 region → the
    same verdict as `Merge-blocking boxes` (red on a theory / merge-lane PR or
    with `--absent-blocks`; else a warning, the #781 warn-only policy).
    """
    global _HEAD_ROOT
    _HEAD_ROOT = head_root
    res = parse(body)
    scoped = labels is not None and changed is not None
    print(f"{MA_CHECK}: region={res['region']} scoped={'yes' if scoped else 'no'}")
    if res["region"] == "absent":
        if scoped and (is_theory_bearing(labels, changed) or touches_lane(changed)):
            _annot(
                "error",
                f"{MA_CHECK}: no §2.2 region on a theory / merge-lane PR "
                f"({_why_not_pure(labels, changed)}) — no `merge authorized` box to "
                f"tick. {ABSENT_FIX}.",
            )
            return 1
        msg = f"{MA_CHECK}: no §2.2 region in the PR body — {ABSENT_FIX}."
        if absent_blocks:
            _annot("error", msg + f" (absence is BLOCKING here) See {DOC_URL}")
            return 1
        _annot("warning", msg + f" (not blocking in this configuration) See {DOC_URL}")
        return 0
    if scoped and not needs_beekeeper_boxes(labels, changed):
        why = (
            "pure housekeeping (#835 ruling)"
            if pure_housekeeping(labels, changed)
            else "plain Tier 1 (no theory, no merge-lane file)"
        )
        _annot(
            "notice",
            f"{MA_CHECK}: not required on this PR — {why}. Any `merge authorized` "
            f"box here is judged by `Merge-blocking boxes` as before.",
        )
        return 0
    ticked = [t for t in res["ticked"] if MA_BOX_RE.search(_norm(t))]
    unticked = [t for t in res["unticked"] if MA_BOX_RE.search(_norm(t))]
    nil = [t for t in res["nil"] if MA_BOX_RE.search(_norm(t))]
    if unticked or nil or not ticked:
        print("\nFAIL — the beekeeper has not authorized the merge:")
        for t in unticked:
            print(f"  - [ ] {t}")
            _annot("error", f"{MA_CHECK}: box unticked: {t} — the beekeeper ticks it")
        for t in nil:
            print(f"  - [ ] {t}  (⊘-nil'd)")
            _annot(
                "error",
                f"{MA_CHECK}: box ⊘-nil'd / struck: {t} — a nil'd box is not an "
                f"authorization; restore it as `- [ ]` for the beekeeper to tick",
            )
        if not (unticked or nil):
            print("  - [ ] Merge authorized (beekeeper; QBP lane)  (missing)")
            _annot(
                "error",
                f"{MA_CHECK}: no `Merge authorized (beekeeper; QBP lane)` box in the "
                f"§2.2 region — add it for the beekeeper to tick (#875)",
            )
        print(f"Contract: {LOCAL_DOC}")
        return 1
    _annot(
        "notice",
        f"{MA_CHECK}: authorized ({len(ticked)} `merge authorized` box(es) ticked).",
    )
    return 0


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--body-file", help="PR body file (default: stdin)")
    ap.add_argument(
        "--absent-blocks",
        action="store_true",
        help="also fail when the body has no §2.2 region (beekeeper's flip)",
    )
    ap.add_argument(
        "--labels",
        default=None,
        help="comma-separated PR label names (enables the #835 beekeeper-box guard; pass as --labels=VALUE)",
    )
    ap.add_argument(
        "--changed-file",
        default=None,
        help="file listing the PR's changed paths, one per line (#835 guard)",
    )
    ap.add_argument(
        "--merge-authorized",
        action="store_true",
        help=f"(#875) judge the `{MA_CHECK}` verdict instead of `Merge-blocking boxes`",
    )
    ap.add_argument(
        "--head-root",
        default=None,
        help="PR head checkout, read for the changed-workflow backstop (#835)",
    )
    args = ap.parse_args(argv)
    labels = changed = None
    if args.labels is not None:
        labels = [x.strip() for x in args.labels.split(",") if x.strip()]
    if args.changed_file is not None:
        try:
            with open(args.changed_file, encoding="utf-8") as fh:
                changed = [ln.strip() for ln in fh if ln.strip()]
        except OSError as e:
            _annot("error", f"Merge-blocking boxes: cannot read changed files: {e}")
            return 2
    try:
        if args.body_file:
            with open(args.body_file, encoding="utf-8") as fh:
                body = fh.read()
        else:
            body = sys.stdin.read()
    except OSError as e:
        _annot("error", f"Merge-blocking boxes: cannot read PR body: {e}")
        return 2
    verdict = check_merge_authorized if args.merge_authorized else check
    return verdict(
        body,
        absent_blocks=args.absent_blocks,
        labels=labels,
        changed=changed,
        head_root=args.head_root,
    )


if __name__ == "__main__":
    sys.exit(main())
