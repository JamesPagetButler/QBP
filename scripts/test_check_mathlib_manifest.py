"""Tests for check_mathlib_manifest.py and the gen_lean_axiom_audit.py CLI guards (QBP#837)."""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

import check_mathlib_manifest as cm

HERE = Path(__file__).resolve().parent
REV = "c5ea003"


def pkg(name: str, rev: str) -> dict:
    return {"name": name, "rev": rev}


def test_one_entry_right_rev_passes():
    assert cm.check({"packages": [pkg("batteries", "x"), pkg("mathlib", REV)]}, REV)[0]


def test_two_entries_fail_even_if_first_matches():
    ok, msg = cm.check(
        {"packages": [pkg("mathlib", REV), pkg("mathlib", "other")]}, REV
    )
    assert not ok and "found 2" in msg


def test_zero_entries_fail():
    ok, msg = cm.check({"packages": [pkg("batteries", "x")]}, REV)
    assert not ok and "found 0" in msg


def test_wrong_rev_fails():
    assert not cm.check({"packages": [pkg("mathlib", "other")]}, REV)[0]


def test_malformed_manifest_fails_closed():
    for bad in (None, [], {}, {"packages": "x"}, {"packages": [1, None]}):
        assert not cm.check(bad, REV)[0]


def test_cli_exit_codes(tmp_path):
    good = tmp_path / "g.json"
    good.write_text(json.dumps({"packages": [pkg("mathlib", REV)]}))
    two = tmp_path / "t.json"
    two.write_text(json.dumps({"packages": [pkg("mathlib", REV), pkg("mathlib", "z")]}))
    bad = tmp_path / "b.json"
    bad.write_text("{not json")
    script = str(HERE / "check_mathlib_manifest.py")

    def run(*a):
        return subprocess.run(
            [sys.executable, script, *a], capture_output=True, text=True
        )

    assert run(str(good), REV).returncode == 0
    assert run(str(two), REV).returncode == 1
    assert run(str(bad), REV).returncode == 2
    assert run(str(tmp_path / "missing.json"), REV).returncode == 2
    assert run(str(good)).returncode == 2


GEN = str(HERE / "gen_lean_axiom_audit.py")


def gen(*a):
    return subprocess.run([sys.executable, GEN, *a], capture_output=True, text=True)


def test_gen_missing_out_dir_is_clear_error():
    r = gen("--modules", "A")
    assert r.returncode == 2 and "--out-dir is required" in r.stderr
    assert "Traceback" not in r.stderr


def test_gen_missing_allowlist_is_clear_error(tmp_path):
    r = gen(
        "--modules",
        "A",
        "--out-dir",
        str(tmp_path / "o"),
        "--allowlist",
        str(tmp_path / "nope.json"),
    )
    assert (
        r.returncode == 2 and "--allowlist" in r.stderr and "Traceback" not in r.stderr
    )


def test_gen_bad_json_allowlist_is_clear_error(tmp_path):
    bad = tmp_path / "a.json"
    bad.write_text("{oops")
    r = gen("--modules", "A", "--out-dir", str(tmp_path / "o"), "--allowlist", str(bad))
    assert r.returncode == 2 and "Traceback" not in r.stderr


def test_gen_missing_vacuity_allowlist_is_clear_error(tmp_path):
    r = gen(
        "--modules",
        "A",
        "--out-dir",
        str(tmp_path / "o"),
        "--allowlist",
        "",
        "--vacuity-allowlist",
        str(tmp_path / "nope.json"),
    )
    assert (
        r.returncode == 2
        and "--vacuity-allowlist" in r.stderr
        and "Traceback" not in r.stderr
    )


def test_gen_bad_json_vacuity_allowlist_is_clear_error(tmp_path):
    bad = tmp_path / "v.json"
    bad.write_text("{oops")
    r = gen(
        "--modules",
        "A",
        "--out-dir",
        str(tmp_path / "o"),
        "--allowlist",
        "",
        "--vacuity-allowlist",
        str(bad),
    )
    assert (
        r.returncode == 2
        and "--vacuity-allowlist" in r.stderr
        and "Traceback" not in r.stderr
    )


def test_gen_unwritable_out_dir_is_clear_error(tmp_path):
    blocker = tmp_path / "file"
    blocker.write_text("x")
    r = gen("--modules", "A", "--out-dir", str(blocker / "sub"), "--allowlist", "")
    assert (
        r.returncode == 2 and "not writable" in r.stderr and "Traceback" not in r.stderr
    )


def test_gen_empty_allowlist_string_still_means_none(tmp_path):
    r = gen(
        "--modules",
        "A",
        "--out-dir",
        str(tmp_path / "o"),
        "--allowlist",
        "",
        "--vacuity-allowlist",
        "",
    )
    assert r.returncode == 0, r.stderr


def test_empty_or_non_string_rev_fails_closed():
    ok, _ = cm.check({"packages": [{"name": "mathlib", "rev": ""}]}, "")
    assert not ok
    for bad in (None, 123, ["x"]):
        assert not cm.check({"packages": [{"name": "mathlib", "rev": bad}]}, REV)[0]
        assert not cm.check({"packages": [pkg("mathlib", REV)]}, bad)[0]
    assert not cm.check({"packages": [{"name": "mathlib"}]}, REV)[0]


def test_name_case_and_whitespace_do_not_match():
    assert not cm.check({"packages": [pkg("Mathlib", REV)]}, REV)[0]
    assert not cm.check({"packages": [pkg("mathlib ", REV)]}, REV)[0]


def test_gen_leaves_no_probe_file_and_valid_run_still_works(tmp_path):
    out = tmp_path / "o"
    r = gen(
        "--modules",
        "A",
        "--out-dir",
        str(out),
        "--allowlist",
        "",
        "--vacuity-allowlist",
        "",
    )
    assert r.returncode == 0, r.stderr
    assert not [p for p in out.iterdir() if p.name.startswith(".") or "probe" in p.name]


def test_gen_topo_without_out_dir_is_not_an_error():
    r = gen("--proofs", str(HERE.parent / "proofs"), "--topo")
    assert r.returncode == 0, r.stderr
    assert "--out-dir is required" not in r.stderr
