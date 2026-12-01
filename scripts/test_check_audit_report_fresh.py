#!/usr/bin/env python3
"""Tests for scripts/check_audit_report_fresh.py (#818 audit-report drift gate).

Run: python3 -m pytest scripts/test_check_audit_report_fresh.py -v

Covers: in-sync pass; a changed / missing / extra stat in the JSON fails; the
markdown summary table is checked too (drift there alone fails); fail-closed on a
missing file, bad JSON, missing/empty `stats`, and a markdown with no summary table;
and an end-to-end run of the real audit tool, whose own output must pass the gate.
"""

import json
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import check_audit_report_fresh as C  # noqa: E402

STATS = {
    "theorems_total": 2002,
    "anchors_total": 349,
    "anchors_with_theorems_list": 73,
    "lean_side_orphans": 35,
}


def md_for(stats):
    rows = "\n".join(f"| {k.replace('_', ' ')} | {v} |" for k, v in stats.items())
    return (
        "# Foundations Inverse Anchor Audit (#464)\n\n"
        "## 1. Summary\n\n| Metric | Count |\n|---|---|\n"
        f"{rows}\n\n## 2. Lean-side orphans by directory\n\n"
        "| Directory | Orphan theorems |\n|---|---|\n| `proofs/x` | 9 |\n"
    )


def write(tmp_path, name, content):
    p = tmp_path / name
    p.write_text(content if isinstance(content, str) else json.dumps(content))
    return str(p)


def run(tmp_path, committed, fresh, md=None):
    cj = write(tmp_path, "committed.json", committed)
    fj = write(tmp_path, "fresh.json", fresh)
    cm = write(tmp_path, "committed.md", md if md is not None else md_for(STATS))
    return C.check(cj, cm, fj)


def test_in_sync_passes(tmp_path):
    ok, msgs = run(tmp_path, {"stats": STATS}, {"stats": STATS})
    assert ok and msgs == []


def test_changed_stat_fails(tmp_path):
    stale = dict(STATS, anchors_total=347, anchors_with_theorems_list=70)
    ok, msgs = run(tmp_path, {"stats": stale}, {"stats": STATS}, md=md_for(stale))
    assert not ok
    joined = "\n".join(msgs)
    assert "`anchors_total` committed=347 fresh=349" in joined
    assert "`anchors_with_theorems_list` committed=70 fresh=73" in joined


def test_missing_and_extra_keys_fail():
    fresh = dict(STATS, new_metric=1)
    committed = dict(STATS, retired_metric=4)
    diffs = C.compare_stats(committed, fresh)
    assert any("`new_metric` missing" in d for d in diffs)
    assert any("`retired_metric`=4 not produced" in d for d in diffs)


def test_md_drift_alone_fails(tmp_path):
    ok, msgs = run(
        tmp_path,
        {"stats": STATS},
        {"stats": STATS},
        md=md_for(dict(STATS, lean_side_orphans=42)),
    )
    assert not ok
    assert any("committed.md" in m and "lean_side_orphans" in m for m in msgs)


def test_md_parser_reads_only_summary_table():
    parsed = C.md_summary_stats(md_for(STATS))
    assert parsed == STATS  # the section-2 directory row is not picked up


def test_missing_committed_file_fails_closed(tmp_path):
    fj = write(tmp_path, "fresh.json", {"stats": STATS})
    cm = write(tmp_path, "committed.md", md_for(STATS))
    ok, msgs = C.check(str(tmp_path / "nope.json"), cm, fj)
    assert not ok and "file not found" in msgs[0]


def test_missing_md_fails_closed(tmp_path):
    cj = write(tmp_path, "committed.json", {"stats": STATS})
    fj = write(tmp_path, "fresh.json", {"stats": STATS})
    ok, msgs = C.check(cj, str(tmp_path / "nope.md"), fj)
    assert not ok and "cannot read" in msgs[-1]


def test_bad_json_fails_closed(tmp_path):
    ok, msgs = run(tmp_path, "{not json", {"stats": STATS})
    assert not ok and "cannot read/parse JSON" in msgs[0]


def test_missing_or_empty_stats_fails_closed(tmp_path):
    ok, msgs = run(tmp_path, {"orphans": []}, {"stats": STATS})
    assert not ok and "no `stats` object" in msgs[0]
    ok, msgs = run(tmp_path, {"stats": {}}, {"stats": STATS})
    assert not ok and "`stats` is empty" in msgs[0]
    ok, msgs = run(tmp_path, {"stats": STATS}, {"stats": []})
    assert not ok and "no `stats` object" in msgs[0]


def test_md_without_summary_table_fails_closed(tmp_path):
    ok, msgs = run(tmp_path, {"stats": STATS}, {"stats": STATS}, md="# nothing\n")
    assert not ok and "no `## 1. Summary` table" in msgs[0]


def test_main_exit_codes(tmp_path):
    cj = write(tmp_path, "committed.json", {"stats": STATS})
    cm = write(tmp_path, "committed.md", md_for(STATS))
    fj = write(tmp_path, "fresh.json", {"stats": STATS})
    argv = ["--committed-json", cj, "--committed-md", cm, "--fresh-json", fj]
    assert C.main(argv) == 0
    write(tmp_path, "fresh.json", {"stats": dict(STATS, anchors_total=350)})
    assert C.main(argv) == 1


def test_real_tool_output_passes_gate(tmp_path):
    """The audit tool's own JSON + markdown must round-trip through the gate."""
    repo = os.path.dirname(HERE)
    out_md, out_json = str(tmp_path / "a.md"), str(tmp_path / "a.json")
    subprocess.run(
        [
            sys.executable,
            os.path.join(HERE, "anchor_inverse_audit.py"),
            "--out-md",
            out_md,
            "--out-json",
            out_json,
            "--stamp",
            "test",
        ],
        cwd=repo,
        check=True,
        capture_output=True,
    )
    ok, msgs = C.check(out_json, out_md, out_json)
    assert ok, msgs
