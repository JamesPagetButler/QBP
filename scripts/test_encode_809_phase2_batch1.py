"""Tests for scripts/encode_809_phase2_batch1.py (QBP#809 phase 2, batch 1).

Each test runs the encoder on a temp COPY of the real ledger, rebuilt into the PRE-edit
state (so the suite still passes after the committed ledger has been edited).
"""

import json
import shutil
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import encode_809_phase2_batch1 as enc  # noqa: E402

REAL = enc.LEDGER
ERR = enc.ERR_KEYS

PINNED = {  # id -> (value, errors) exactly as pins809.md
    "MEAS-alpha": (127.930, {"measured_error": 0.008}),
    "MEAS-sin2tw": (0.23129, {"measured_error": 0.00004}),
    "MEAS-alphas": (0.1180, {"measured_error": 0.0009}),
    "OBS-desi-4thirds": (
        -0.55,
        {"measured_error_plus": 0.39, "measured_error_minus": 0.21},
    ),
    "PRED-wolfenstein-A-sqrt-Q": (
        0.826,
        {"measured_error_plus": 0.016, "measured_error_minus": 0.015},
    ),
    "PRED-ckm-cp-phase-arctan-sqrt7": (65.72, {"measured_error": 1.49}),
}


def _by_id(data):
    return {a["id"]: a for a in data["anchors"]}


def _write(path, data):
    path.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n")


@pytest.fixture()
def pristine(tmp_path):
    """A ledger copy with the 12 anchors reset to their pre-edit measured fields."""
    path = tmp_path / "ledger.json"
    shutil.copy(REAL, path)
    data = json.loads(path.read_text())
    ids = _by_id(data)
    for rid, (old, _) in enc.VALUE_CHANGES.items():
        val, errs, src = old
        a = ids[rid]
        a["measured_value"] = val
        for k in ERR:
            a.pop(k, None)
        a.update(errs)
        a["measured_source"] = src
    for rid, (old_src, _) in enc.SOURCE_ONLY.items():
        ids[rid]["measured_source"] = old_src
    _write(path, data)
    return path


def _run(path, *extra):
    enc.main(["--ledger", str(path), *extra])


def assert_pinned(ids):
    for rid, (val, errs) in PINNED.items():
        a = ids[rid]
        assert a["measured_value"] == val, rid
        assert {k: a[k] for k in ERR if k in a} == errs, rid


def test_value_changes_land_exactly_pinned(pristine):
    _run(pristine)
    assert_pinned(_by_id(json.loads(pristine.read_text())))


def test_source_only_rows_keep_value_and_error(pristine):
    before = _by_id(json.loads(pristine.read_text()))
    _run(pristine)
    after = _by_id(json.loads(pristine.read_text()))
    for rid, (_, new_src) in enc.SOURCE_ONLY.items():
        assert after[rid]["measured_source"] == new_src
        for k in ("measured_value", "measured_error", "predicted_value", "status"):
            assert after[rid].get(k) == before[rid].get(k), (rid, k)


def test_only_declared_records_change(pristine):
    before = json.loads(pristine.read_text())
    _run(pristine)
    after = json.loads(pristine.read_text())
    assert {k: v for k, v in after.items() if k != "anchors"} == {
        k: v for k, v in before.items() if k != "anchors"
    }
    b, a = _by_id(before), _by_id(after)
    assert list(b) == list(a)
    changed = {rid for rid in b if b[rid] != a[rid]}
    assert changed == set(enc.IDS) and len(changed) == 12
    # and within those, only the measured_* fields moved
    for rid in changed:
        diff = {k for k in set(b[rid]) | set(a[rid]) if b[rid].get(k) != a[rid].get(k)}
        assert diff <= {"measured_value", "measured_source", *ERR}, (rid, diff)


def test_fragment_written_next_to_ledger(pristine):
    _run(pristine, "--pr", "862")
    frag = json.loads(
        (pristine.parent / "changes.d" / "809-phase2-batch1-pins.json").read_text()
    )
    assert frag["pr"] == 862 and sorted(frag["touched_ids"]) == sorted(enc.IDS)


@pytest.mark.parametrize(
    "rid,field,bad",
    [
        ("MEAS-alpha", "measured_error", 0.05),  # stale error
        ("MEAS-sin2tw", "measured_value", 0.2313),  # stale value
        ("REF-efimov-huang-2014", "measured_source", "something else"),  # stale source
        (
            "PRED-cosmic-birefringence",
            "measured_error",
            0.15,
        ),  # source-only: error moved
    ],
)
def test_stale_ledger_refused_and_nothing_written(pristine, rid, field, bad):
    data = json.loads(pristine.read_text())
    _by_id(data)[rid][field] = bad
    _write(pristine, data)
    text = pristine.read_text()
    with pytest.raises(SystemExit, match="pre-edit state"):
        _run(pristine)
    assert pristine.read_text() == text
    assert not (pristine.parent / "changes.d").exists()


def test_rerun_is_refused(pristine):
    _run(pristine)
    text = pristine.read_text()
    with pytest.raises(SystemExit, match="pre-edit state"):
        _run(pristine, "--pr", "862")
    assert pristine.read_text() == text


def test_dry_run_writes_nothing(pristine):
    text = pristine.read_text()
    _run(pristine, "--dry-run")
    assert pristine.read_text() == text
    assert not (pristine.parent / "changes.d").exists()


def test_mutant_wrong_value_is_killed(pristine, monkeypatch):
    """Mutant: a wrong pinned value (0.23129 -> 0.23128) must be caught by the pin check."""
    old, (_, errs, src) = enc.VALUE_CHANGES["MEAS-sin2tw"]
    monkeypatch.setitem(enc.VALUE_CHANGES, "MEAS-sin2tw", (old, (0.23128, errs, src)))
    _run(pristine)
    with pytest.raises(AssertionError, match="MEAS-sin2tw"):
        assert_pinned(_by_id(json.loads(pristine.read_text())))
