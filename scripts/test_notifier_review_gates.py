#!/usr/bin/env python3
"""Guard (#507 §6/§7): every merge-blocking / review-completeness check is listed in the
notifier's REVIEW_GATES, so it is excluded from TECH-GREEN and included in ALL-GREEN.

Live failure this guards against (PR #785, 2026-10-29): `Merge-blocking boxes` landed
(PR #780) in the notifier's workflow_run list but not in REVIEW_GATES, so an open HVR
box made the notifier post "Checks FAILED — review-ready revoked" and the CI-green
evidence box could never tick. Runs under pytest or as a plain script.
"""

from __future__ import annotations

import json
import os
import re
import sys

import yaml

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
NOTIFIER = os.path.join(ROOT, ".github", "workflows", "pr-check-status.yml")
MERGE_BLOCKING_WF = os.path.join(
    ROOT, ".github", "workflows", "merge-blocking-boxes.yml"
)
TIER3_GATE_NAME = "Tier-3 review-label required on theory-bearing diffs"


def review_gates(notifier_text: str) -> list[str]:
    m = re.search(r"^\s*REVIEW_GATES='(\[.*?\])'\s*$", notifier_text, re.M)
    assert m, "REVIEW_GATES assignment not found in the notifier"
    return json.loads(m.group(1))


def merge_blocking_check_names(wf_text: str) -> set[str]:
    doc = yaml.safe_load(wf_text)
    names = set()
    for job_id, job in (doc.get("jobs") or {}).items():
        names.add(job.get("name") or job_id)
    return names


def test_review_gates_is_valid_json_list():
    with open(NOTIFIER, encoding="utf-8") as fh:
        gates = review_gates(fh.read())
    assert isinstance(gates, list) and all(isinstance(g, str) for g in gates)


def test_tier3_gate_listed():
    with open(NOTIFIER, encoding="utf-8") as fh:
        assert TIER3_GATE_NAME in review_gates(fh.read())


def test_every_merge_blocking_check_listed():
    with open(NOTIFIER, encoding="utf-8") as fh:
        gates = set(review_gates(fh.read()))
    with open(MERGE_BLOCKING_WF, encoding="utf-8") as fh:
        names = merge_blocking_check_names(fh.read())
    assert names, "merge-blocking-boxes.yml defines no jobs"
    missing = names - gates
    assert (
        not missing
    ), f"merge-blocking check(s) not in REVIEW_GATES: {sorted(missing)}"


def test_merge_blocking_check_also_in_workflow_run_list():
    with open(NOTIFIER, encoding="utf-8") as fh:
        doc = yaml.safe_load(fh.read())
    on = doc.get("on", doc.get(True))
    listed = set(on["workflow_run"]["workflows"])
    with open(MERGE_BLOCKING_WF, encoding="utf-8") as fh:
        wf_name = yaml.safe_load(fh.read())["name"]
    assert (
        wf_name in listed
    ), f"{wf_name!r} missing from the notifier's workflow_run list"


# ── #875 AC3: ALL-GREEN fires when every check except `Beekeeper: merge authorized`
# is green, and asks the beekeeper for the merge-authorized tick. The REAL bash/jq
# blocks are extracted from the notifier and run (bash + jq, as on the runner).
import subprocess  # noqa: E402

BK_GATE = "Beekeeper: merge authorized"


def _notifier_text():
    with open(NOTIFIER, encoding="utf-8") as fh:
        return fh.read()


def _classify_block(text=None):
    text = text or _notifier_text()
    a = text.index("# BEGIN verdict-classify")
    b = text.index("# END verdict-classify")
    return text[a:b]


def _bk_gate_value(text):
    m = re.search(r"^\s*BK_GATE='([^']*)'\s*$", text, re.M)
    assert m, "BK_GATE assignment not found in the notifier"
    return m.group(1)


def _classify(runs, block=None):
    text = _notifier_text()
    script = (
        f"set -euo pipefail\nREVIEW_GATES='{json.dumps(review_gates(text))}'\n"
        f"BK_GATE='{_bk_gate_value(text)}'\nRUNS='{json.dumps(runs)}'\n"
        + (block if block is not None else _classify_block(text))
        + '\necho "$NTECHFAIL $GATES_NFAIL $BK_NFAIL"\n'
    )
    r = subprocess.run(["bash", "-c", script], capture_output=True, text=True)
    assert r.returncode == 0, r.stderr
    return tuple(int(x) for x in r.stdout.split())


def _run(name, conclusion):
    return {"name": name, "status": "completed", "conclusion": conclusion}


GREEN_TECH = [_run("CI", "success"), _run("Lint", "success")]
GREEN_GATES = [
    _run("Merge-blocking boxes", "success"),
    _run("Merge-blocking boxes (head self-test)", "success"),
    _run(TIER3_GATE_NAME, "success"),
]


def _ac3_rows_hold(block=None):
    rows = (
        (GREEN_TECH + GREEN_GATES + [_run(BK_GATE, "success")], (0, 0, 0)),
        # the AC3 state: only the beekeeper's gate red → ALL-GREEN branch, BK flagged
        (GREEN_TECH + GREEN_GATES + [_run(BK_GATE, "failure")], (0, 0, 1)),
        # another review gate red too → still TECH-GREEN (reviews owed)
        (
            GREEN_TECH
            + [_run("Merge-blocking boxes", "failure")]
            + GREEN_GATES[1:]
            + [_run(BK_GATE, "failure")],
            (0, 1, 1),
        ),
        # a technical check red → RED; the beekeeper's gate never counts as tech
        ([_run("CI", "failure")] + GREEN_GATES + [_run(BK_GATE, "failure")], (1, 0, 1)),
    )
    for runs, want in rows:
        got = _classify(runs, block)
        assert got == want, (runs, got, want)


def test_875_bk_gate_is_a_review_gate_and_matches_the_job_name():
    text = _notifier_text()
    assert _bk_gate_value(text) == BK_GATE
    assert BK_GATE in review_gates(text)
    with open(MERGE_BLOCKING_WF, encoding="utf-8") as fh:
        assert BK_GATE in merge_blocking_check_names(fh.read())


def test_875_ac3_only_the_bk_gate_red_reaches_all_green():
    _ac3_rows_hold()


def test_875_ac3_mutant_bk_gate_counted_with_the_other_gates_is_killed():
    block = _classify_block()
    cut = "map(select(.name != \\$bk)) | "
    assert block.count(cut) == 1, block
    mutant = block.replace(cut, "")
    try:
        _ac3_rows_hold(mutant)
        killed = False
    except AssertionError:
        killed = True
    assert killed, "AC3 mutant (BK gate holds ALL-GREEN back) survived"


def _bk_branch(text=None):
    text = text or _notifier_text()
    a = text.index('            elif [ "$BK_NFAIL" -gt 0 ]; then')
    b = text.index("\n            else\n", a)
    return text[a:b]


def _render_bk_nudge(gates):
    branch = _bk_branch()
    body_cmd = branch.split("then\n", 1)[1]
    body_cmd = "\n".join(
        ln for ln in body_cmd.splitlines() if not ln.strip().startswith("#")
    )
    script = (
        "set -euo pipefail\nMARKER='<!-- m -->'; TOTAL=31; TS=now; SHA=abc;"
        " FRESH=fresh; MERGEABLE=MERGEABLE\n"
        f"BK_GATE='{BK_GATE}'\nGATES='{json.dumps(gates)}'\n"
        + body_cmd
        + '\nprintf "%s" "$BODY"\n'
    )
    r = subprocess.run(["bash", "-c", script], capture_output=True, text=True)
    assert r.returncode == 0, r.stderr
    return r.stdout


BK_RUN_URL = "https://github.com/o/r/actions/runs/1/job/2"


def test_875_ac3_nudge_asks_the_beekeeper_for_the_tick():
    text = _notifier_text()
    branch = _bk_branch(text)
    # the branch sits in the ALL-GREEN chain, after the generic nudges, before ✅
    allg = text.index("# ── ALL-GREEN:")
    assert allg < text.index(branch) < text.index("## ✅ ALL GREEN — merge-ready")
    gates = GREEN_GATES + [dict(_run(BK_GATE, "failure"), html_url=BK_RUN_URL)]
    out = _render_bk_nudge(gates)
    heading = [ln for ln in out.splitlines() if ln.startswith("## ")]
    assert len(heading) == 1, out
    # F6: never "✅ ALL GREEN" while a required check is red
    assert heading[0].startswith("## 🟢 READY FOR YOUR TICK"), heading
    assert "ALL GREEN" not in heading[0], heading
    assert "every check is green except `Beekeeper: merge authorized`" in heading[0]
    assert "**Beekeeper: tick Merge authorized**" in out, out
    # F3: does not assume the box is unticked; links the failed run
    assert "If it is already ticked, re-run that check: " + BK_RUN_URL in out, out
    assert "(last run: `failure`)" in out, out
    assert re.search(r"(?i)merge\s+authori[sz]ed", out), out  # gh-events _AUTH_RE
    assert "abc" in out and "MERGEABLE" in out and "fresh" in out, out


def test_875_f3_infra_failure_nudge_names_the_conclusion_and_has_a_fallback():
    out = _render_bk_nudge([_run(BK_GATE, "cancelled")])  # no html_url in the run
    assert "re-run that check: the check on this head (last run: `cancelled`)" in out


def test_875_ac3_parser_flag_only_while_the_bk_gate_is_red():
    text = _notifier_text()
    assert (
        'if [ "$BK_NFAIL" -gt 0 ]; then MAFLAG="--exclude-merge-authorized"; fi' in text
    )
    assert 'scripts/pr_merge_blocking_boxes.py --body-file "$BODYFILE" $MAFLAG' in text


# ── #875 F4: the #721 AC1 latest-run-per-name reduction, by BEHAVIOUR. The real jq
# program is extracted and run on paginated check-run pages, then fed through the
# real verdict-classify block.
def _latest_per_name_prog(text=None):
    text = text or _notifier_text()
    a = text.index("# BEGIN latest-per-name")
    b = text.index("# END latest-per-name")
    m = re.search(r"LATEST_PER_NAME='(.*?)'\s*$", text[a:b], re.S | re.M)
    assert m, "LATEST_PER_NAME not found between the markers"
    assert 'jq -s --arg self "$SELF" "$LATEST_PER_NAME"' in text
    return m.group(1)


def _reduce(pages, prog=None):
    prog = prog if prog is not None else _latest_per_name_prog()
    r = subprocess.run(
        ["jq", "-s", "--arg", "self", "pr-check-status-notify", prog],
        input="\n".join(json.dumps(p) for p in pages),
        capture_output=True,
        text=True,
    )
    assert r.returncode == 0, r.stderr
    return json.loads(r.stdout)


def _bk(conclusion, started, rid):
    return dict(
        _run(BK_GATE, conclusion), id=rid, started_at=started, app=15368, html_url=""
    )


def _f4_rows_hold(prog=None):
    old_cancel = _bk("cancelled", "2026-12-22T01:11:00Z", 10)
    new_ok = _bk("success", "2026-12-22T01:12:20Z", 11)
    old_ok = _bk("success", "2026-12-22T01:11:00Z", 10)
    new_fail = _bk("failure", "2026-12-22T01:12:20Z", 11)
    others = [
        dict(r, id=i, started_at="x", app=15368) for i, r in enumerate(GREEN_GATES)
    ]
    self_run = dict(
        _run("pr-check-status-notify", "failure"), id=99, started_at="z", app=1
    )
    for pages, want in (
        # older cancelled BK run + newer success on the same sha → BK green
        ([others + [old_cancel], [new_ok, self_run]], 0),
        ([[new_ok], others + [old_cancel]], 0),  # page order does not matter
        # the reverse: older success, newer failure → BK red
        ([others + [old_ok], [new_fail]], 1),
    ):
        runs = _reduce(pages, prog)
        assert [r["name"] for r in runs].count(BK_GATE) == 1, runs
        assert "pr-check-status-notify" not in [r["name"] for r in runs], runs
        got = _classify(GREEN_TECH + runs)
        assert got == (0, 0, want), (pages, got, want)


def test_875_f4_latest_run_per_name_decides_the_bk_gate():
    _f4_rows_hold()


def test_875_f4_mutant_no_latest_reduction_is_killed():
    prog = _latest_per_name_prog()
    cut = '\n                          | group_by([.name, .app]) | map(max_by([(.started_at // ""), .id]))'
    assert prog.count(cut) == 1, prog
    try:
        _f4_rows_hold(prog.replace(cut, ""))
        killed = False
    except AssertionError:
        killed = True
    assert killed, "F4 mutant (every historical run counted) survived"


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
    sys.exit(1 if failures else 0)
