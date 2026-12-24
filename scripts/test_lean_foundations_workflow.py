#!/usr/bin/env python3
"""Structure tests for .github/workflows/lean-foundations.yml (issue #849).

Master must get its own UNFILTERED Lean build: on push to master, the nightly
schedule and workflow_dispatch the `changes` job outputs lean='true' without
consulting dorny/paths-filter, so `lake build (compile)` and `lake build (zero
errors)` always run there.  PR behaviour stays path-filtered and fail-closed
(#674).  A red non-PR run opens or comments on one tracking issue.

The `${{ }}` conditions are not string-matched only: a small evaluator renders
each one for every event and job-result combination that matters, so a
rewording that keeps the meaning passes and a change of meaning fails.

Run: python3 scripts/test_lean_foundations_workflow.py   (or under pytest)
Optional: --workflow PATH to test another copy of the file.
"""

import os
import re
import sys

import yaml

HERE = os.path.dirname(os.path.abspath(__file__))
WORKFLOW = os.path.join(HERE, "..", ".github", "workflows", "lean-foundations.yml")

NON_PR_EVENTS = ("push", "schedule", "workflow_dispatch")
GATED_JOBS = ("foundations-standard", "build-exec-gate", "lake-build", "axiom-audit")
FAIL_CLOSED_IF = (
    "${{ !cancelled() && (needs.changes.result != 'success' || "
    "needs.changes.outputs.lean == 'true') }}"
)
REPORT_JOB = "report-master-red"
ISSUE_TITLE = "CI: Lean build/axiom audit red on master"


def load():
    with open(WORKFLOW, encoding="utf-8") as fh:
        doc = yaml.safe_load(fh)
    # PyYAML (YAML 1.1) parses a bare `on:` key as the boolean True.
    if "on" in doc:
        doc["_on"] = doc["on"]
    else:
        doc["_on"] = doc.get(True)
    return doc


# --- a tiny GitHub-expression evaluator (only the forms this workflow uses) ---

_ALLOWED = re.compile(
    r"^(?:\s+|'[^']*'|\(|\)|==|!=|&&|\|\||!|,|"
    r"github\.event_name|github\.ref|steps\.filter\.outputs\.lean|needs\.changes\.result|"
    r"needs\.changes\.outputs\.lean|needs\.\*\.result|cancelled|contains|true|false)"
)


def evaluate(expr, ctx):
    """Evaluate a `${{ ... }}` expression against ctx; return GitHub's string form.

    ctx keys: event, filter_lean, changes_result, changes_lean, needs (dict of
    job -> result), cancelled (bool).  Unknown tokens raise, so a mutant that
    introduces a construct this evaluator cannot read fails loudly.
    """
    m = re.fullmatch(r"\s*\$\{\{(.*)\}\}\s*", expr, re.S)
    body = m.group(1) if m else expr
    out, i = [], 0
    while i < len(body):
        t = _ALLOWED.match(body[i:])
        if not t:
            raise ValueError(f"unsupported expression token at: {body[i:]!r}")
        tok = t.group(0)
        i += len(tok)
        out.append(
            {
                "&&": " and ",
                "||": " or ",
                "!": " not ",
                "github.event_name": "ctx_event",
                "github.ref": "ctx_ref",
                "steps.filter.outputs.lean": "ctx_filter_lean",
                "needs.changes.result": "ctx_changes_result",
                "needs.changes.outputs.lean": "ctx_changes_lean",
                "needs.*.result": "ctx_needs_results",
                "cancelled": "ctx_cancelled",
                "contains": "ctx_contains",
                "true": "True",
                "false": "False",
            }.get(tok, tok)
        )
    ns = {
        "ctx_event": ctx.get("event", ""),
        "ctx_ref": ctx.get("ref", "refs/heads/master"),
        "ctx_filter_lean": ctx.get("filter_lean", ""),
        "ctx_changes_result": ctx.get("changes_result", ""),
        "ctx_changes_lean": ctx.get("changes_lean", ""),
        "ctx_needs_results": list(ctx.get("needs", {}).values()),
        "ctx_cancelled": lambda: ctx.get("cancelled", False),
        "ctx_contains": lambda hay, needle: needle in hay,
    }
    # GitHub's `||` / `&&` return an operand, like Python's or/and.
    v = eval("".join(out), {"__builtins__": {}}, ns)  # noqa: S307 (whitelisted tokens)
    if isinstance(v, bool):
        return "true" if v else "false"
    return str(v)


def truthy(s):
    return s not in ("", "false", "0")


# --- tests ---


def test_evaluator_sanity():
    assert evaluate("${{ 'a' == 'a' && !cancelled() }}", {}) == "true"
    assert (
        evaluate(
            "${{ github.event_name != 'pull_request' }}", {"event": "pull_request"}
        )
        == "false"
    )
    try:
        evaluate("${{ always() }}", {})
    except ValueError:
        pass
    else:
        raise AssertionError("evaluator accepted an unsupported token")


def test_triggers():
    on = load()["_on"]
    assert isinstance(on, dict), f"`on:` must be a mapping, got {on!r}"
    assert "pull_request" in on, "pull_request trigger missing"
    pr = on["pull_request"] or {}
    assert (
        "paths" not in pr and "paths-ignore" not in pr
    ), "pull_request must stay unfiltered at workflow level (the required check would hang at Expected)"
    assert "push" in on, "push trigger missing (#849 AC1)"
    push = on["push"] or {}
    assert push.get("branches") == [
        "master"
    ], f"push must target master only, got {push!r}"
    assert (
        "paths" not in push and "paths-ignore" not in push
    ), "push to master must be unfiltered (#849 AC1)"
    assert "workflow_dispatch" in on, "workflow_dispatch trigger missing"


def test_nightly_schedule_off_the_hour():
    on = load()["_on"]
    sched = on.get("schedule")
    assert (
        isinstance(sched, list) and len(sched) == 1
    ), f"one nightly schedule expected (#849 AC2), got {sched!r}"
    fields = sched[0]["cron"].split()
    assert len(fields) == 5, sched
    minute, hour, dom, mon, dow = fields
    assert (
        minute.isdigit() and int(minute) != 0
    ), f"cron minute must be off the hour, got {minute!r}"
    assert hour.isdigit(), f"cron must run once a day, got hour {hour!r}"
    assert (dom, mon, dow) == ("*", "*", "*"), f"cron must be daily, got {fields!r}"


def _changes_job():
    return load()["jobs"]["changes"]


def _filter_step():
    steps = [s for s in _changes_job()["steps"] if s.get("id") == "filter"]
    assert len(steps) == 1, "exactly one step with id: filter expected"
    return steps[0]


def test_changes_output_forced_true_on_non_pr_events():
    expr = _changes_job()["outputs"]["lean"]
    for ev in NON_PR_EVENTS:
        for f in ("", "false", "true"):
            got = evaluate(expr, {"event": ev, "filter_lean": f})
            assert (
                got == "true"
            ), f"on {ev} with filter output {f!r} the changes job outputs lean={got!r}; must be the string 'true' (#849)"


def test_changes_output_follows_filter_on_pull_request():
    expr = _changes_job()["outputs"]["lean"]
    assert evaluate(expr, {"event": "pull_request", "filter_lean": "true"}) == "true"
    for f in ("false", ""):
        got = evaluate(expr, {"event": "pull_request", "filter_lean": f})
        assert not truthy(
            got
        ), f"on pull_request with filter {f!r} lean must not be true, got {got!r}"


def test_filter_step_runs_only_on_pull_request():
    step = _filter_step()
    assert step["uses"].startswith("dorny/paths-filter@"), step
    cond = step.get("if")
    assert cond is not None, "paths-filter must be skipped on non-PR events"
    assert truthy(
        evaluate(cond, {"event": "pull_request"})
    ), "paths-filter must run on pull_request"
    for ev in NON_PR_EVENTS:
        assert not truthy(
            evaluate(cond, {"event": ev})
        ), f"paths-filter must not run on {ev}"


def test_gated_jobs_keep_fail_closed_pattern():
    jobs = load()["jobs"]
    for j in GATED_JOBS:
        assert (
            jobs[j]["if"] == FAIL_CLOSED_IF
        ), f"{j}: fail-closed `if:` changed: {jobs[j]['if']!r}"
    # End to end: on every non-PR event, with any filter answer, each gated job runs.
    out = jobs["changes"]["outputs"]["lean"]
    for ev in NON_PR_EVENTS:
        lean = evaluate(out, {"event": ev, "filter_lean": "false"})
        for j in GATED_JOBS:
            ctx = {"changes_result": "success", "changes_lean": lean}
            assert truthy(evaluate(jobs[j]["if"], ctx)), f"{j} would be skipped on {ev}"
    # A broken filter still runs the gate (#674).
    for j in GATED_JOBS:
        assert truthy(
            evaluate(jobs[j]["if"], {"changes_result": "failure", "changes_lean": ""})
        )
    assert (
        jobs["axiom-audit"]["name"] == "lake build (zero errors)"
    ), "required check name changed"
    assert "lake-build" in jobs["axiom-audit"]["needs"]
    # QBP#836: lake build (which runs project code) may start only after the source gate
    assert "build-exec-gate" in jobs["lake-build"]["needs"]
    first = jobs["lake-build"]["steps"][0]
    assert "build-exec-gate.result" in first["run"] and '!= "success"' in first["run"]


def _report_job():
    jobs = load()["jobs"]
    assert REPORT_JOB in jobs, f"job {REPORT_JOB} missing (#849 AC3)"
    return jobs[REPORT_JOB]


def test_report_job_condition():
    job = _report_job()
    needs = job["needs"]
    assert set(needs) == {
        "changes",
        *GATED_JOBS,
    }, f"report job must need every gate job, got {needs!r}"
    cond = job["if"]
    ok = {n: "success" for n in needs}

    def run(event, results, cancelled=False, ref="refs/heads/master"):
        return truthy(
            evaluate(
                cond,
                {"event": event, "needs": results, "cancelled": cancelled, "ref": ref},
            )
        )

    for j in needs:
        for bad in ("failure", "skipped"):
            r = dict(ok, **{j: bad})
            for ev in NON_PR_EVENTS:
                assert run(ev, r), f"{ev} with {j}={bad} must report"
            assert not run(
                "pull_request", r
            ), f"pull_request with {j}={bad} must NOT report"
    for ev in NON_PR_EVENTS + ("pull_request",):
        assert not run(ev, ok), f"all-green {ev} must not report"
    assert not run(
        "push", dict(ok, **{"lake-build": "failure"}), cancelled=True
    ), "cancelled run must not report"
    # Red Team B1 (PR #864): a red run on any ref other than master never files the
    # red-master issue (e.g. workflow_dispatch on a feature branch).
    for ev in NON_PR_EVENTS:
        assert not run(
            ev, dict(ok, **{"lake-build": "failure"}), ref="refs/heads/feature-x"
        ), f"red {ev} on a feature branch must NOT report on the master issue"


def test_report_job_permissions_and_dedupe():
    job = _report_job()
    assert job.get("permissions") == {
        "issues": "write"
    }, f"report job permissions: {job.get('permissions')!r}"
    env = job.get("env", {})
    assert env.get("TITLE") == ISSUE_TITLE, env.get("TITLE")
    assert env.get("LABEL") == "ci-master-red", env.get("LABEL")
    assert env.get("GH_TOKEN") == "${{ github.token }}"
    script = "\n".join(s.get("run", "") for s in job["steps"])
    for needle in (
        "gh issue list",
        "--state open",
        "gh issue comment",
        "gh issue create",
        "gh label create",
        "$GITHUB_SHA",
        "$GITHUB_RUN_ID",
    ):
        assert needle in script, f"report script lacks {needle!r}"
    assert (
        "--search" not in script
    ), "dedupe must not use the lagging search index (PR #864 Gemini F2)"
    assert re.search(r"gh label create[^\n]*\\\n[^\n]*\|\| true", script) or re.search(
        r"gh label create.*\|\| true", script, re.S
    ), "label creation must tolerate failure"
    # Only the report job may write; the workflow default stays read-only.
    perms = load()["permissions"]
    assert perms == {"contents": "read", "pull-requests": "read"}, perms
    for jid, j in load()["jobs"].items():
        if jid != REPORT_JOB:
            assert "permissions" not in j, f"{jid} must not widen permissions"


def test_this_test_is_wired_and_filtered():
    doc = load()
    filt = _filter_step()["with"]["filters"]
    assert (
        "'scripts/test_lean_foundations_workflow.py'" in filt
    ), "add this test to the lean paths-filter"
    runs = "\n".join(
        s.get("run", "") for s in doc["jobs"]["foundations-standard"]["steps"]
    )
    assert (
        "scripts/test_lean_foundations_workflow.py" in runs
    ), "foundations-standard must run this test"


if __name__ == "__main__":
    args = sys.argv[1:]
    if args[:1] == ["--workflow"] and len(args) == 2:
        WORKFLOW = args[1]
    tests = [v for k, v in sorted(globals().items()) if k.startswith("test_")]
    failed = 0
    for t in tests:
        try:
            t()
            print(f"PASS {t.__name__}")
        except AssertionError as e:
            failed += 1
            print(f"FAIL {t.__name__}: {e}")
    print(f"{len(tests) - failed}/{len(tests)} passed")
    sys.exit(1 if failed else 0)
