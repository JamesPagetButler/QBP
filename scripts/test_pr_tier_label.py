#!/usr/bin/env python3
"""Tests for scripts/pr_tier_label.py (issue #822: re-classify upward on synchronize).

AC1  tier-2 PR (auto-labelled) + a ledger-path push -> tier-3 on synchronize
AC2  tier-3 PR + a .py-only push stays tier-3 (never downgrades)
AC3  a human-set tier-2 label + a ledger push is unchanged
Plus: classification parity with the old inline bash `case` (run through real bash),
the opened/reopened behaviour (unchanged), and the fail-closed timeline-error path
through the CLI (gh stubbed on PATH).

Run: python3 scripts/test_pr_tier_label.py
"""

import importlib.util
import os
import stat
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
SCRIPT = os.path.join(HERE, "pr_tier_label.py")
_spec = importlib.util.spec_from_file_location("pr_tier_label", SCRIPT)
assert _spec is not None and _spec.loader is not None
ptl = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(ptl)

BOT = "github-actions[bot]"
LEDGER = "archive/cth-inventory/qbp_anchors.json"

# The pre-#822 inline bash classifier from pr-check-status.yml, verbatim.
OLD_BASH = r"""
FILES=$(cat)
TIER="tier-1-review"
while IFS= read -r f; do
  case "$f" in
    proofs/*.lean|archive/cth-inventory/*.json|paper/*|docs/foundations/*)
      TIER="tier-3-review"; break ;;
    *.py|*.lean|*.yml|*.yaml|*.json|*.sh|*.toml|tests/*|scripts/*|proofs/*|src/*)
      TIER="tier-2-review" ;;
  esac
done <<< "$FILES"
echo "$TIER"
"""

PARITY_CASES = [
    [],
    ["README.md"],
    ["docs/notes.md"],
    ["scripts/foo.py"],
    ["scripts/README"],
    ["tests/fixture.txt"],
    ["src/x.c"],
    ["proofs/README.md"],
    ["proofs/QBP/Foundations/Octonion.lean"],
    ["proofs/X.lean"],
    ["lakefile.lean"],
    ["experiments/a/b.lean"],
    [LEDGER],
    ["archive/cth-inventory/sub/deep.json"],
    ["archive/cth-inventory/notes.md"],
    ["archive/other.json"],
    ["paper/main.tex"],
    ["paper/figs/a.png"],
    ["docs/foundations/axioms.md"],
    ["docs/foundations/sub/x.md"],
    ["docs/foundationsX.md"],
    ["Docs/Foundations/axioms.md"],
    [".github/workflows/ci.yml"],
    [".hidden.py"],
    ["config.TOML"],
    ["pyproject.toml"],
    ["a.sh", "README.md"],
    ["README.md", "scripts/foo.py", "paper/x.tex"],
    ["paper/x.tex", "README.md"],
    ["dir with space/file.yaml"],
    ["notes/paper/x.md"],
]


def old_bash_tier(paths):
    r = subprocess.run(
        ["bash", "-c", OLD_BASH],
        input="\n".join(paths),
        capture_output=True,
        text=True,
        check=True,
    )
    return r.stdout.strip()


def expected_label(paths):
    """The old bash result, except that a path under a merge-guard theory prefix is tier-3
    (issue #839: the labeler also uses the guard's THEORY_PATHS)."""
    if any(p.startswith(ptl.GUARD_THEORY_PATHS) for p in paths):
        return "tier-3-review"
    return old_bash_tier(paths)


def test_classification_parity_with_old_bash():
    for paths in PARITY_CASES:
        want = expected_label(paths)
        got = ptl.TIER_LABELS[ptl.classify(paths)]
        assert got == want, f"{paths}: python {got} != bash {want}"


def test_theory_globs_single_sourced():
    spec = importlib.util.spec_from_file_location(
        "c3", os.path.join(HERE, "check_tier3_label.py")
    )
    assert spec is not None and spec.loader is not None
    c3 = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(c3)
    assert ptl.THEORY_GLOBS == c3.THEORY_GLOBS
    for p in [LEDGER, "proofs/A.lean", "paper/x", "docs/foundations/y.md"]:
        assert c3.is_theory(p) and ptl.classify([p]) == 3, p


# ── AC fixtures ──────────────────────────────────────────────────────────────


def test_ac1_auto_tier2_plus_ledger_push_upgrades_to_tier3():
    tier = ptl.classify(["scripts/writer.py", LEDGER])
    assert tier == 3
    add, remove, _ = ptl.decide(
        ["housekeeping", "tier-2-review"], BOT, tier, "synchronize"
    )
    assert add == ["tier-3-review"] and remove == ["tier-2-review"], (add, remove)


def test_ac1_auto_tier1_plus_py_push_upgrades_to_tier2():
    tier = ptl.classify(["README.md", "scripts/a.py"])
    add, remove, _ = ptl.decide(["tier-1-review"], BOT, tier, "synchronize")
    assert add == ["tier-2-review"] and remove == ["tier-1-review"], (add, remove)


def test_ac2_tier3_plus_py_only_push_stays_tier3():
    tier = ptl.classify(["scripts/writer.py"])
    assert tier == 2
    add, remove, _ = ptl.decide(["tier-3-review"], BOT, tier, "synchronize")
    assert add == [] and remove == [], (add, remove)


def test_ac2_tier2_plus_docs_only_push_stays_tier2():
    add, remove, _ = ptl.decide(["tier-2-review"], BOT, 1, "synchronize")
    assert add == [] and remove == [], (add, remove)


def test_ac2_same_tier_push_by_bot_changes_nothing():
    # Red Team on PR #868: with `>` mutated to `>=`, a same-tier push would send
    # add+remove of the SAME label, which can strip it. Equal tier must be a no-op.
    for t in (1, 2, 3):
        lbl = ptl.TIER_LABELS[t]
        add, remove, _ = ptl.decide([lbl], BOT, t, "synchronize")
        assert add == [] and remove == [], (lbl, add, remove)


def test_ac3_human_tier2_plus_ledger_push_unchanged():
    tier = ptl.classify(["scripts/writer.py", LEDGER])
    for actor in ["JamesPagetButler", "some-orchestrator", "dependabot[bot]"]:
        add, remove, _ = ptl.decide(["tier-2-review"], actor, tier, "synchronize")
        assert add == [] and remove == [], (actor, add, remove)


# ── other decide() branches ──────────────────────────────────────────────────


def test_no_label_applies_computed_on_every_event():
    for ev in ["opened", "reopened", "synchronize"]:
        add, remove, _ = ptl.decide(["housekeeping"], None, 2, ev)
        assert add == ["tier-2-review"] and remove == [], (ev, add, remove)


def test_opened_reopened_with_label_unchanged_even_if_bot():
    for ev in ["opened", "reopened"]:
        add, remove, _ = ptl.decide(["tier-1-review"], BOT, 3, ev)
        assert add == [] and remove == [], (ev, add, remove)


def test_unknown_actor_fails_closed():
    add, remove, _ = ptl.decide(["tier-2-review"], None, 3, "synchronize")
    assert add == [] and remove == []


def test_multiple_tier_labels_unchanged():
    add, remove, _ = ptl.decide(
        ["tier-1-review", "tier-2-review"], BOT, 3, "synchronize"
    )
    assert add == [] and remove == []


def test_last_label_actor_takes_most_recent_for_that_label():
    events = [
        {
            "event": "labeled",
            "label": {"name": "tier-2-review"},
            "actor": {"login": BOT},
        },
        {
            "event": "unlabeled",
            "label": {"name": "tier-2-review"},
            "actor": {"login": "h"},
        },
        {
            "event": "labeled",
            "label": {"name": "tier-2-review"},
            "actor": {"login": "human"},
        },
        {
            "event": "labeled",
            "label": {"name": "housekeeping"},
            "actor": {"login": BOT},
        },
        {"event": "committed", "sha": "abc"},
    ]
    assert ptl.last_label_actor(events, "tier-2-review") == "human"
    assert ptl.last_label_actor(events, "tier-3-review") is None
    assert ptl.last_label_actor(events[:1], "tier-2-review") == BOT


# ── workflow wiring (AC1 mutation: drop the `synchronize` trigger) ───────────

WORKFLOW = os.path.join(HERE, "..", ".github", "workflows", "pr-check-status.yml")


def test_workflow_runs_script_on_synchronize():
    import yaml

    with open(WORKFLOW, encoding="utf-8") as fh:
        doc = yaml.safe_load(fh)
    on = doc.get("on", doc.get(True))
    assert "synchronize" in on["pull_request"]["types"], on["pull_request"]
    job = doc["jobs"]["tier-label"]
    assert "pull_request" in job["if"], job["if"]
    steps = [st for st in job["steps"] if "pr_tier_label.py" in st.get("run", "")]
    assert len(steps) == 1, "tier-label job must run scripts/pr_tier_label.py once"
    st = steps[0]
    assert "/usr/bin/python3 -I scripts/pr_tier_label.py" in st["run"], st["run"]
    assert '--event "$EVENT"' in st["run"], st["run"]
    assert st["env"]["EVENT"] == "${{ github.event.action }}", st["env"]
    perms = doc.get("permissions") or {}
    assert perms.get("pull-requests") == "write", perms
    assert perms.get("issues") in ("read", "write"), perms


# ── CLI with a stubbed gh ────────────────────────────────────────────────────

GH_STUB = r"""#!/bin/sh
echo "$*" >> "$GH_LOG"
case "$*" in
  "pr view"*"labels"*) printf '%s\n' $STUB_LABELS ;;
  "api repos/o/r/pulls/7/files?per_page=100 --paginate --jq"*"previous_filename"*)
    if [ -n "$STUB_FILES_FAIL" ]; then echo "HTTP 502" >&2; exit 1; fi
    printf '%s\n' "$STUB_TSV" ;;
  "api repos/o/r/pulls/7 --jq .changed_files") printf '%s\n' "$STUB_N" ;;
  "api"*"timeline"*)
    if [ -n "$STUB_TIMELINE_FAIL" ]; then echo "HTTP 502" >&2; exit 1; fi
    printf '%s\n' "$STUB_TIMELINE" ;;
  "pr edit"*) ;;
  *) echo "unexpected gh call: $*" >&2; exit 2 ;;
esac
"""


def run_cli(
    labels,
    files,
    event,
    timeline="",
    timeline_fail=False,
    previous=(),
    files_fail=False,
    n_changed=None,
):
    with tempfile.TemporaryDirectory() as d:
        gh = os.path.join(d, "gh")
        with open(gh, "w", encoding="utf-8") as fh:
            fh.write(GH_STUB)
        os.chmod(gh, os.stat(gh).st_mode | stat.S_IEXEC)
        log = os.path.join(d, "gh.log")
        open(log, "w").close()
        env = dict(os.environ)
        env.update(
            PATH=d + os.pathsep + env.get("PATH", ""),
            GH_LOG=log,
            STUB_LABELS=" ".join(labels),
            STUB_TSV="\n".join(
                f + "\t" + (previous[i] if i < len(previous) else "")
                for i, f in enumerate(files)
            ),
            STUB_N=str(len(files) if n_changed is None else n_changed),
            STUB_FILES_FAIL="1" if files_fail else "",
            STUB_TIMELINE=timeline,
            STUB_TIMELINE_FAIL="1" if timeline_fail else "",
        )
        r = subprocess.run(
            [
                sys.executable,
                "-I",
                SCRIPT,
                "--repo",
                "o/r",
                "--pr",
                "7",
                "--event",
                event,
            ],
            capture_output=True,
            text=True,
            env=env,
        )
        with open(log, encoding="utf-8") as fh:
            calls = fh.read().splitlines()
        return r, calls


def _edits(calls):
    return [c for c in calls if c.startswith("pr edit")]


def test_cli_timeline_error_fails_closed():
    r, calls = run_cli(
        ["tier-2-review"], ["scripts/w.py", LEDGER], "synchronize", timeline_fail=True
    )
    assert r.returncode == 0, r.stderr
    assert "::warning::timeline read failed" in r.stdout, r.stdout
    assert _edits(calls) == [], calls


def test_cli_ac1_upgrade_edits_pr():
    tl = '{"event":"labeled","label":{"name":"tier-2-review"},"actor":{"login":"github-actions[bot]"}}'
    r, calls = run_cli(
        ["tier-2-review"], ["scripts/w.py", LEDGER], "synchronize", timeline=tl
    )
    assert r.returncode == 0, r.stderr
    assert _edits(calls) == [
        "pr edit 7 --repo o/r --add-label tier-3-review --remove-label tier-2-review"
    ], calls


def test_cli_ac3_human_label_no_edit():
    tl = '{"event":"labeled","label":{"name":"tier-2-review"},"actor":{"login":"JamesPagetButler"}}'
    r, calls = run_cli(
        ["tier-2-review"], ["scripts/w.py", LEDGER], "synchronize", timeline=tl
    )
    assert r.returncode == 0, r.stderr
    assert _edits(calls) == [], calls


def test_cli_same_tier_bot_label_no_edit():
    tl = '{"event":"labeled","label":{"name":"tier-2-review"},"actor":{"login":"github-actions[bot]"}}'
    r, calls = run_cli(["tier-2-review"], ["scripts/w.py"], "synchronize", timeline=tl)
    assert r.returncode == 0, r.stderr
    assert _edits(calls) == [], calls


def test_cli_no_labeled_event_warns_no_edit():
    r, calls = run_cli(
        ["tier-2-review"], [LEDGER], "synchronize", timeline='{"event":"committed"}'
    )
    assert r.returncode == 0, r.stderr
    assert "::warning::no `labeled` timeline event" in r.stdout, r.stdout
    assert _edits(calls) == [], calls


def test_cli_opened_no_label_applies_without_timeline_read():
    r, calls = run_cli([], ["scripts/w.py"], "opened")
    assert r.returncode == 0, r.stderr
    assert _edits(calls) == ["pr edit 7 --repo o/r --add-label tier-2-review"], calls
    assert not any("timeline" in c for c in calls), calls


# ── issue #839: renames are classified from the OLD path too ─────────────────

THEORY_RENAME_SOURCES = [
    "proofs/QBP/Foundations/A.lean",
    "proofs/A.lean",
    LEDGER,
    "paper/main.tex",
    "docs/foundations/axioms.md",
    "docs/theory/x.md",  # guard-only prefixes (issue #839 AC1 widening)
    "proofs/README.md",
    "archive/cth-inventory/notes.md",
]


def test_ac2_rename_out_of_theory_gets_the_theory_label():
    """AC2: new path outside every theory glob, previous_filename under proofs/."""
    r, calls = run_cli([], ["misc/A.lean"], "opened", previous=["proofs/A.lean"])
    assert r.returncode == 0, r.stderr
    assert _edits(calls) == ["pr edit 7 --repo o/r --add-label tier-3-review"], calls
    # the read is the pulls API with previous_filename, not `pr view --json files`
    assert any(
        c.startswith("api repos/o/r/pulls/7/files?per_page=100 --paginate --jq")
        and "previous_filename" in c
        for c in calls
    ), calls
    assert not any(c.startswith("pr view") and "files" in c for c in calls), calls


def test_rename_out_of_every_theory_source_is_tier3():
    for old in THEORY_RENAME_SOURCES:
        r, calls = run_cli([], ["misc/moved.txt"], "opened", previous=[old])
        assert r.returncode == 0, (old, r.stderr)
        assert _edits(calls) == ["pr edit 7 --repo o/r --add-label tier-3-review"], (
            old,
            calls,
        )


def test_rename_wholly_outside_theory_is_unchanged():
    r, calls = run_cli([], ["a/b.md"], "opened", previous=["c/d.md"])
    assert _edits(calls) == ["pr edit 7 --repo o/r --add-label tier-1-review"], calls
    r, calls = run_cli([], ["scripts/b.py"], "opened", previous=["scripts/a.py"])
    assert _edits(calls) == ["pr edit 7 --repo o/r --add-label tier-2-review"], calls


def test_rename_upgrades_an_auto_label_on_synchronize():
    tl = (
        '{"event":"labeled","label":{"name":"tier-2-review"},"actor":{"login":"%s"}}'
        % BOT
    )
    r, calls = run_cli(
        ["tier-2-review"],
        ["misc/A.lean"],
        "synchronize",
        timeline=tl,
        previous=["proofs/A.lean"],
    )
    assert r.returncode == 0, r.stderr
    assert _edits(calls) == [
        "pr edit 7 --repo o/r --add-label tier-3-review --remove-label tier-2-review"
    ], calls


def test_new_path_only_reading_would_miss_the_rename():
    """The mutant #839 removes: classifying the new path alone is blind to the rename."""
    assert ptl.classify(["misc/A.lean"]) != 3
    assert ptl.classify(["misc/A.lean", "proofs/A.lean"]) == 3


def test_failed_files_read_changes_nothing():
    r, calls = run_cli(
        [], ["misc/A.lean"], "opened", previous=["proofs/A.lean"], files_fail=True
    )
    assert r.returncode == 1, (r.returncode, r.stderr)
    # it is the files read that failed (its CalledProcessError names the call)
    assert "CalledProcessError" in r.stderr and "pulls/7/files" in r.stderr, r.stderr
    assert any("pulls/7/files" in c for c in calls), calls
    assert _edits(calls) == [], calls


def test_enumeration_mismatch_fails_closed_with_no_label_change():
    r, calls = run_cli([], ["a/b.md"], "opened", n_changed=2)
    assert r.returncode != 0
    assert "enumeration mismatch (api=1, pr=2)" in (r.stdout + r.stderr), r
    assert _edits(calls) == [], calls


def test_over_the_files_api_cap_is_treated_as_theory():
    r, calls = run_cli([], ["a/b.md"], "opened", n_changed=3001)
    assert r.returncode == 0, r.stderr
    assert "caps at 3000" in r.stdout, r.stdout
    assert _edits(calls) == ["pr edit 7 --repo o/r --add-label tier-3-review"], calls


def test_jq_filter_emits_a_tsv_row_per_file_with_previous_filename():
    """The jq expression the reader passes, run by real jq on a pulls-API-shaped payload,
    then parsed by the reader itself (paths with spaces survive: split on TAB only)."""
    import json
    import shutil

    jq = shutil.which("jq")
    assert jq, "jq is required for this test (present on the CI runner)"
    api = [
        {
            "filename": "misc/A file.lean",
            "previous_filename": "proofs/A file.lean",
            "status": "renamed",
        },
        {"filename": "scripts/x.py", "status": "modified"},
    ]
    seen = []

    def fake_gh(args):
        seen.append(args)
        if args[-1] == ".changed_files":
            return "2\n"
        expr = args[args.index("--jq") + 1]
        return subprocess.run(
            [jq, "-r", expr],
            input=json.dumps(api),
            capture_output=True,
            text=True,
            check=True,
        ).stdout

    orig = ptl._gh
    ptl._gh = fake_gh
    try:
        paths = ptl.read_changed_paths("o/r", "7")
    finally:
        ptl._gh = orig
    assert paths == ["misc/A file.lean", "proofs/A file.lean", "scripts/x.py"], paths
    assert (
        seen[0][1] == "repos/o/r/pulls/7/files?per_page=100" and "--paginate" in seen[0]
    )


def _guard_theory_paths():
    """THEORY_PATHS read from scripts/merge_blocking_check.py by ast (no import: that
    module pulls in the box parser; the labeler tests need only the literal)."""
    import ast

    tree = ast.parse(
        open(os.path.join(HERE, "merge_blocking_check.py"), encoding="utf-8").read()
    )
    for node in tree.body:
        if isinstance(node, ast.Assign) and any(
            getattr(t, "id", "") == "THEORY_PATHS" for t in node.targets
        ):
            return tuple(ast.literal_eval(node.value))
    raise AssertionError("THEORY_PATHS not found in merge_blocking_check.py")


def test_labeler_uses_the_guards_own_theory_paths():
    """AC1 sync test: the labeler's prefix list IS the guard's THEORY_PATHS (read from the
    same file by ast, not a copy) and the gap is EMPTY: every guard prefix classifies tier 3
    for any file under it, and every labeler glob lives under a guard prefix."""
    guard = _guard_theory_paths()
    assert ptl.GUARD_THEORY_PATHS == guard
    for p in guard:
        assert ptl.classify([p + "x_file.md"]) == 3, p
    for g in ptl.THEORY_GLOBS:
        assert g.split("*")[0].startswith(guard), g
    gap = sorted(p for p in guard if ptl.classify([p + "x_file.md"]) != 3)
    assert gap == [], gap


def test_guard_only_prefixes_are_tier3_and_near_misses_are_not():
    assert ptl.classify(["docs/theory/x.md"]) == 3
    assert ptl.classify(["proofs/README.md"]) == 3
    assert ptl.classify(["archive/cth-inventory/notes.md"]) == 3
    assert ptl.classify(["docs/theoryX.md"]) != 3
    assert ptl.classify(["notes/docs/theory/x.md"]) != 3


def test_widening_is_what_the_guard_prefixes_add():
    """Mutant: the globs alone miss these; only the guard prefixes make them tier 3."""
    for p in ["docs/theory/x.md", "proofs/README.md", "archive/cth-inventory/notes.md"]:
        assert not ptl._matches(p, ptl.THEORY_GLOBS), p
        assert ptl.classify([p]) == 3, p


def test_guard_paths_loader_fails_loudly_on_a_bad_source():
    """No pytest fixtures: the standalone `python3 scripts/test_pr_tier_label.py` runner
    calls every test with zero arguments."""
    orig = ptl.HERE
    with tempfile.TemporaryDirectory() as d:
        f = os.path.join(d, "merge_blocking_check.py")
        ptl.HERE = d
        try:
            for text in (
                "X = 1\n",  # no THEORY_PATHS
                'THEORY_PATHS = ["proofs/"]\n',  # a list, not a tuple
                "THEORY_PATHS = ()\n",  # empty
                "THEORY_PATHS = (1,)\n",  # not strings
                "THEORY_PATHS = (os.sep,)\n",  # not a literal
            ):
                with open(f, "w", encoding="utf-8") as fh:
                    fh.write(text)
                try:
                    ptl._load_guard_theory_paths()
                except (SystemExit, ValueError):
                    continue
                raise AssertionError(f"loader accepted {text!r}")
            with open(f, "w", encoding="utf-8") as fh:
                fh.write('THEORY_PATHS = ("a/", "b/")\n')
            assert ptl._load_guard_theory_paths() == ("a/", "b/")
        finally:
            ptl.HERE = orig


if __name__ == "__main__":
    failures = 0
    for name, fn in sorted(globals().items()):
        if name.startswith("test_") and callable(fn):
            try:
                fn()
                print(f"PASS {name}")
            except AssertionError as exc:
                failures += 1
                print(f"FAIL {name}: {exc}")
    print(
        f"\n{failures} test(s) FAILED"
        if failures
        else "\nAll pr_tier_label tests passed."
    )
    sys.exit(1 if failures else 0)
