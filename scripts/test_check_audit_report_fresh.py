#!/usr/bin/env python3
"""Tests for scripts/check_audit_report_fresh.py (#818 audit-report drift gate).

Run: python3 -m pytest scripts/test_check_audit_report_fresh.py -v

Covers: in-sync pass; a changed / missing / extra stat in the JSON fails; non-int
stats (bool / float / str) fail closed; the markdown summary table is checked too
(drift there alone fails; aligned separators skipped; a second `## 1. Summary` is
not re-read; markup values like `**348**` fail with a "not a bare integer" message);
full comparison of the non-stats keys (a 1-for-1 orphan swap with equal counts
fails); fail-closed on a missing file, bad JSON, missing/empty `stats`, and a
markdown with no summary table; and two end-to-end runs of the real audit tool
(its own output passes; the same output with one stat mutated fails).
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
    "lean_side_orphans": 2,
}
ORPHANS = [
    {"file": "proofs/A.lean", "line": 3, "name": "foo"},
    {"file": "proofs/B.lean", "line": 9, "name": "bar"},
]


def report(stats=None, orphans=None):
    return {
        "stats": dict(STATS if stats is None else stats),
        "orphans": list(ORPHANS if orphans is None else orphans),
        "phantoms": [],
        "stale": [],
    }


def md_for(stats, sep="|---|---|"):
    rows = "\n".join(f"| {k.replace('_', ' ')} | {v} |" for k, v in stats.items())
    return (
        "# Foundations Inverse Anchor Audit (#464)\n\n"
        f"## 1. Summary\n\n| Metric | Count |\n{sep}\n"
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


def run_real_tool(tmp_path, stem="a", stamp="test"):
    repo = os.path.dirname(HERE)
    out_md, out_json = str(tmp_path / f"{stem}.md"), str(tmp_path / f"{stem}.json")
    subprocess.run(
        [
            sys.executable,
            os.path.join(HERE, "anchor_inverse_audit.py"),
            "--out-md",
            out_md,
            "--out-json",
            out_json,
            "--stamp",
            stamp,
        ],
        cwd=repo,
        check=True,
        capture_output=True,
    )
    return out_json, out_md


# ----------------------------------------------------------------------- stats


def test_in_sync_passes(tmp_path):
    ok, msgs = run(tmp_path, report(), report())
    assert ok and msgs == []


def test_changed_stat_fails(tmp_path):
    stale = dict(STATS, anchors_total=347, anchors_with_theorems_list=70)
    ok, msgs = run(tmp_path, report(stale), report(), md=md_for(stale))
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


def test_non_int_stats_fail_closed(tmp_path):
    for bad in (True, 349.0, "349"):
        ok, msgs = run(tmp_path, report(dict(STATS, anchors_total=bad)), report())
        assert not ok, bad
        assert "stat `anchors_total`" in msgs[0] and "is not an integer" in msgs[0]


# ----------------------------------------------------------------------- markdown


def test_md_drift_alone_fails(tmp_path):
    ok, msgs = run(
        tmp_path, report(), report(), md=md_for(dict(STATS, lean_side_orphans=42))
    )
    assert not ok
    assert any("committed.md" in m and "lean_side_orphans" in m for m in msgs)


def test_md_parser_reads_only_summary_table():
    parsed = C.md_summary_stats(md_for(STATS))
    assert parsed == {k: str(v) for k, v in STATS.items()}  # no section-2 row


def test_md_aligned_separator_skipped(tmp_path):
    md = md_for(STATS, sep="|:---|---:|")
    assert C.md_summary_stats(md) == {k: str(v) for k, v in STATS.items()}
    ok, msgs = run(tmp_path, report(), report(), md=md)
    assert ok, msgs


def test_md_second_summary_section_not_reread():
    md = md_for(STATS) + "\n## 1. Summary\n\n| sneaky extra | 7 |\n"
    parsed = C.md_summary_stats(md)
    assert "sneaky_extra" not in parsed and len(parsed) == len(STATS)


def test_md_markup_value_fails_with_bare_integer_message(tmp_path):
    md = md_for(dict(STATS, anchors_total="**349**"))
    ok, msgs = run(tmp_path, report(), report(), md=md)
    assert not ok
    assert any(
        "`anchors_total` value `**349**` is not a bare integer" in m for m in msgs
    )


# ----------------------------------------------------------------------- full body


def test_orphan_swap_same_count_fails(tmp_path):
    swapped = [ORPHANS[0], {"file": "proofs/C.lean", "line": 9, "name": "baz"}]
    ok, msgs = run(tmp_path, report(orphans=swapped), report())
    assert not ok
    assert len(msgs) == 1  # stats identical; only the list differs
    assert "`orphans` differs (committed 2 items, fresh 2)" in msgs[0]
    assert "baz" in msgs[0] and "bar" in msgs[0]


def test_missing_top_level_key_fails(tmp_path):
    committed = report()
    del committed["stale"]
    ok, msgs = run(tmp_path, committed, report())
    assert not ok and "top-level `stale` missing" in msgs[0]


def test_no_json_key_excluded_as_stamp():
    # the tool's --stamp reaches only the markdown; nothing in the JSON is exempt
    assert C.STAMP_KEYS == frozenset()


# ----------------------------------------------------------------------- fail closed


def test_missing_committed_file_fails_closed(tmp_path):
    fj = write(tmp_path, "fresh.json", report())
    cm = write(tmp_path, "committed.md", md_for(STATS))
    ok, msgs = C.check(str(tmp_path / "nope.json"), cm, fj)
    assert not ok and "file not found" in msgs[0]


def test_missing_md_fails_closed(tmp_path):
    cj = write(tmp_path, "committed.json", report())
    fj = write(tmp_path, "fresh.json", report())
    ok, msgs = C.check(cj, str(tmp_path / "nope.md"), fj)
    assert not ok and "nope.md: file not found" in msgs[-1]


def test_bad_json_fails_closed(tmp_path):
    ok, msgs = run(tmp_path, "{not json", report())
    assert not ok and "cannot read/parse JSON" in msgs[0]


def test_missing_or_empty_stats_fails_closed(tmp_path):
    ok, msgs = run(tmp_path, {"orphans": []}, report())
    assert not ok and "no `stats` object" in msgs[0]
    ok, msgs = run(tmp_path, {"stats": {}}, report())
    assert not ok and "`stats` is empty" in msgs[0]
    ok, msgs = run(tmp_path, report(), {"stats": []})
    assert not ok and "no `stats` object" in msgs[0]


def test_md_without_summary_table_fails_closed(tmp_path):
    ok, msgs = run(tmp_path, report(), report(), md="# nothing\n")
    assert not ok and "no `## 1. Summary` table" in msgs[0]


def test_main_exit_codes(tmp_path):
    cj = write(tmp_path, "committed.json", report())
    cm = write(tmp_path, "committed.md", md_for(STATS))
    fj = write(tmp_path, "fresh.json", report())
    fm = write(tmp_path, "fresh.md", md_for(STATS))
    argv = ["--committed-json", cj, "--committed-md", cm, "--fresh-json", fj]
    argv += ["--fresh-md", fm]
    assert C.main(argv) == 0
    write(tmp_path, "fresh.json", report(dict(STATS, anchors_total=350)))
    assert C.main(argv) == 1


# ----------------------------------------------------------------------- real tool


def test_real_tool_output_passes_gate(tmp_path):
    """The audit tool's own JSON + markdown must round-trip through the gate."""
    out_json, out_md = run_real_tool(tmp_path)
    ok, msgs = C.check(out_json, out_md, out_json)
    assert ok, msgs


def test_real_tool_output_with_mutated_stat_fails(tmp_path):
    """A one-stat edit to a copy of the real tool's JSON must be caught."""
    out_json, out_md = run_real_tool(tmp_path)
    doc = json.load(open(out_json, encoding="utf-8"))
    doc["stats"]["anchors_total"] += 1
    mutated = write(tmp_path, "mutated.json", doc)
    ok, msgs = C.check(mutated, out_md, out_json)
    assert not ok
    assert any("`anchors_total` committed=" in m for m in msgs)


def test_duplicate_summary_row_fails_closed(tmp_path):
    """Gemini r2 NIT: a stale row followed by a correct duplicate must not pass."""
    md = md_for(STATS).replace(
        "| anchors total | 349 |", "| anchors total | 347 |\n| anchors total | 349 |"
    )
    ok, msgs = run(tmp_path, {"stats": STATS}, {"stats": STATS}, md=md)
    assert not ok
    assert any("DUPLICATE ROW (347 / 349)" in m for m in msgs)


def test_non_ascii_digits_rejected(tmp_path):
    """Gemini r2 NIT: Unicode digits are not a bare integer in the committed report."""
    md = md_for(STATS).replace("| anchors total | 349 |", "| anchors total | ٣٤٩ |")
    ok, msgs = run(tmp_path, {"stats": STATS}, {"stats": STATS}, md=md)
    assert not ok and any("not a bare integer" in m for m in msgs)


# ------------------------------------------------- Red Team (qbp-architecture) F1-F5


def _dup_stats_json():
    """A stat key twice, stale value FIRST: plain json.load would keep the fresh 349."""
    body = json.dumps(report())
    return body.replace(
        '"anchors_total": 349', '"anchors_total": 347, "anchors_total": 349'
    )


def test_duplicate_stat_key_fails_closed(tmp_path):
    """F2: a repeated JSON stat key must fail, not resolve last-wins."""
    ok, msgs = run(tmp_path, _dup_stats_json(), report())
    assert not ok and any("duplicate JSON key `anchors_total`" in m for m in msgs)


def test_duplicate_top_level_key_fails_closed(tmp_path):
    """F2: a duplicated `orphans` key with a swapped list first must fail."""
    swapped = [dict(ORPHANS[0], name="zzz"), ORPHANS[1]]
    body = json.dumps(report())
    body = body.replace(
        '"orphans": ', '"orphans": ' + json.dumps(swapped) + ', "orphans": ', 1
    )
    ok, msgs = run(tmp_path, body, report())
    assert not ok and any("duplicate JSON key `orphans`" in m for m in msgs)


def test_body_float_vs_int_fails(tmp_path):
    """F3: an orphan `line` of 120.0 is not 120 (canonical-JSON comparison)."""
    floaty = [dict(ORPHANS[0], line=3.0), ORPHANS[1]]
    ok, msgs = run(tmp_path, report(orphans=floaty), report())
    assert not ok and any("`orphans` differs" in m for m in msgs)


def test_leading_zero_value_rejected(tmp_path):
    """F4: `0349` is not a bare integer."""
    md = md_for(STATS).replace("| anchors total | 349 |", "| anchors total | 0349 |")
    ok, msgs = run(tmp_path, report(), report(), md=md)
    assert not ok and any("`0349` is not a bare integer" in m for m in msgs)


def test_extra_metric_row_not_skipped(tmp_path):
    """F4: only the table's own `| Metric | Count |` header is skipped."""
    md = md_for(STATS).replace(
        "| anchors total | 349 |", "| anchors total | 349 |\n| Metric | 999 |"
    )
    ok, msgs = run(tmp_path, report(), report(), md=md)
    assert not ok and any("Metric" in m for m in msgs)


def test_fenced_decoy_summary_ignored():
    """F4: a `## 1. Summary` inside a code fence is not the summary section."""
    decoy = "```\n## 1. Summary\n\n| Metric | Count |\n|---|---|\n| anchors total | 1 |\n```\n"
    parsed = C.md_summary_stats(decoy + md_for(STATS))
    assert parsed["anchors_total"] == "349"


def test_invalid_utf8_md_fails_with_message(tmp_path):
    """F5: a non-UTF-8 markdown fails closed with a message, not a traceback."""
    cj = write(tmp_path, "committed.json", report())
    fj = write(tmp_path, "fresh.json", report())
    cm = tmp_path / "committed.md"
    cm.write_bytes(b"## 1. Summary\n\xff\xfe\n")
    ok, msgs = C.check(cj, str(cm), fj)
    assert not ok and "cannot read" in msgs[0]


def test_full_md_section2_drift_fails(tmp_path):
    """F1: a wrong per-directory count in md section 2 must fail."""
    cj = write(tmp_path, "committed.json", report())
    fj = write(tmp_path, "fresh.json", report())
    cm = write(tmp_path, "committed.md", md_for(STATS).replace("| 9 |", "| 8 |"))
    fm = write(tmp_path, "fresh.md", md_for(STATS))
    ok, msgs = C.check(cj, cm, fj, fm)
    assert not ok and any("markdown differs" in m and "| 8 |" in m for m in msgs)


def test_full_md_ignores_only_stamp_and_json_path():
    """F1: the two normalised spots differ freely; anything else on those lines does not."""
    a = "**Generated:** 2026-11-25 x · **Tool:** `t`\nSee `analysis/a.json` for the machine-readable list"
    b = "**Generated:** CI · **Tool:** `t`\nSee `/tmp/audit.json` for the machine-readable list"
    assert C.compare_md_full(a, b) == []
    assert C.compare_md_full(a, b.replace("`t`", "`u`")) != []
    assert C.compare_md_full(a, b.replace("list", "LIST")) != []


def test_real_tool_two_runs_full_md_in_sync(tmp_path):
    """F1 end to end: two real runs with different stamps and out-json paths agree."""
    cj, cm = run_real_tool(tmp_path, stem="committed", stamp="2026-12-01 reason")
    fj, fm = run_real_tool(tmp_path, stem="fresh", stamp="CI")
    ok, msgs = C.check(cj, cm, fj, fm)
    assert ok, msgs


def test_real_tool_full_md_phantom_line_fails(tmp_path):
    """F1 end to end: a fake phantom added to md section 3 only must fail."""
    cj, cm = run_real_tool(tmp_path, stem="committed", stamp="x")
    fj, fm = run_real_tool(tmp_path, stem="fresh", stamp="CI")
    text = open(cm, encoding="utf-8").read()
    text = text.replace(
        "## 3. Anchor-side phantoms",
        "## 3. Anchor-side phantoms\n\n- `FAKE` → `x.lean`",
        1,
    )
    open(cm, "w", encoding="utf-8").write(text)
    ok, msgs = C.check(cj, cm, fj, fm)
    assert not ok and any("FAKE" in m for m in msgs)


def test_main_requires_fresh_md(tmp_path):
    """F1: the CLI cannot silently skip the whole-markdown comparison."""
    import pytest

    with pytest.raises(SystemExit):
        C.main(["--fresh-json", "x.json"])
