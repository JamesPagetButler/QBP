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
    """A ledger copy with the 11 anchors reset to their pre-edit measured fields."""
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
    # undo the fit / cap / discrepancy parts too (back to the master state)
    for rid in enc.OLD_DISCREPANCY:
        ids[rid]["discrepancy_pct"] = enc.OLD_DISCREPANCY[rid]
    for rid, (old_status, _) in enc.CAPS.items():
        ids[rid]["status"] = old_status
    for rid in enc.IDS:
        a = ids[rid]
        a["fit_history"] = [
            h for h in a["fit_history"] if h["ledger_version"] != enc.FRAGMENT_ID
        ]
        a["fit_sigma"] = a["fit_history"][-1]["fit_sigma"]
    _write(path, data)
    return path


DATE = "2026-12-02T18:00:00Z"


def _run(path, *extra):
    enc.main(["--ledger", str(path), "--date", DATE, *extra])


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
        keys = ["measured_value", "measured_error", "predicted_value"]
        if rid not in enc.CAPS:
            keys.append("status")  # the 4 ruled caps may move status
        for k in keys:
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
    assert changed == set(enc.IDS) and len(changed) == 11
    # and within those, only the pinned measurement fields and what the encoder derives from them moved
    # (value/error/source, discrepancy_pct, fit_sigma, fit_history, and status for the 4 caps)
    for rid in changed:
        diff = {k for k in set(b[rid]) | set(a[rid]) if b[rid].get(k) != a[rid].get(k)}
        assert diff <= {
            "measured_value",
            "measured_source",
            "discrepancy_pct",
            "fit_sigma",
            "fit_history",
            "status",
            *ERR,
        }, (rid, diff)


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
    with pytest.raises(SystemExit, match="already exists"):  # fragment guard first
        _run(pristine, "--pr", "862")
    assert pristine.read_text() == text
    # even with the fragment gone, the stale-ledger check refuses a second application
    (pristine.parent / "changes.d" / f"{enc.FRAGMENT_ID}.json").unlink()
    with pytest.raises(SystemExit, match="pre-edit state"):
        _run(pristine, "--pr", "862")
    assert pristine.read_text() == text


def test_dry_run_writes_nothing(pristine):
    text = pristine.read_text()
    _run(pristine, "--dry-run")
    assert pristine.read_text() == text
    assert not (pristine.parent / "changes.d").exists()


def test_mutant_wrong_value_is_killed(pristine, monkeypatch):
    """Mutant: a wrong pinned value (0.23129 -> 0.23128). First line of defence: the
    encoder's own fit_sigma assertion; second: the pin check, if that is disabled."""
    old, (_, errs, src) = enc.VALUE_CHANGES["MEAS-sin2tw"]
    monkeypatch.setitem(enc.VALUE_CHANGES, "MEAS-sin2tw", (old, (0.23128, errs, src)))
    with pytest.raises(SystemExit, match="unexpected fit_sigma"):
        _run(pristine)
    monkeypatch.setitem(enc.EXPECTED_FIT_SIGMA, "MEAS-sin2tw", 85.5)  # disable guard
    _run(pristine)
    with pytest.raises(AssertionError, match="MEAS-sin2tw"):
        assert_pinned(_by_id(json.loads(pristine.read_text())))


def test_only_the_four_ruled_caps_change_status(pristine):
    before = _by_id(json.loads(pristine.read_text()))
    _run(pristine)
    after = _by_id(json.loads(pristine.read_text()))
    moved = {
        r: after[r]["status"]
        for r in after
        if after[r]["status"] != before[r]["status"]
    }
    assert moved == {
        "MEAS-alpha": "incoherent",
        "MEAS-sin2tw": "incoherent",
        "MEAS-alphas": "marginal",
        "REF-efimov-ulmanis-2016": "marginal",
    }


def test_discrepancy_pct_follows_the_convention_on_value_rows(pristine):
    _run(pristine)
    ids = _by_id(json.loads(pristine.read_text()))
    assert ids["MEAS-alpha"]["discrepancy_pct"] == 0.0938
    assert ids["MEAS-alphas"]["discrepancy_pct"] == -3.39
    assert ids["OBS-desi-4thirds"]["discrepancy_pct"] == 1.09
    for rid in enc.OLD_DISCREPANCY:
        a = ids[rid]
        want = (a["predicted_value"] - a["measured_value"]) / a["measured_value"] * 100
        assert a["discrepancy_pct"] == pytest.approx(want, rel=5e-3)
    # rows that did not carry the field do not gain one
    assert "discrepancy_pct" not in ids["PRED-wolfenstein-A-sqrt-Q"]


def test_fit_history_entries_cite_the_batch_pin_and_fragment(pristine):
    _run(pristine)
    ids = _by_id(json.loads(pristine.read_text()))
    for rid, fs in enc.EXPECTED_FIT_SIGMA.items():
        last = ids[rid]["fit_history"][-1]
        assert last["fit_sigma"] == fs == ids[rid]["fit_sigma"]
        assert (
            last["source"] == enc.HISTORY_SOURCE and "unresolved" not in last["source"]
        )
        assert last["ledger_version"] == enc.FRAGMENT_ID and last["date"] == DATE
    # idempotent rows get no new entry
    assert all(
        h["ledger_version"] != enc.FRAGMENT_ID
        for h in ids["REF-efimov-ulmanis-2016"]["fit_history"]
    )


def test_replay_from_the_master_state_reproduces_the_committed_records(pristine):
    """Replaying the encoder alone (no hand edit, no second tool) lands the 11 records
    byte-for-byte on the committed ledger's (same --date as the committed fit_history).
    """
    committed = _by_id(json.loads(REAL.read_text()))
    stamps = {
        h["date"]
        for r in enc.IDS
        for h in committed[r]["fit_history"]
        if h["ledger_version"] == enc.FRAGMENT_ID
    }
    if len(stamps) != 1:
        pytest.skip("committed ledger does not carry this batch's fit_history")
    enc.main(["--ledger", str(pristine), "--date", stamps.pop()])
    replay = _by_id(json.loads(pristine.read_text()))
    for rid in enc.IDS:
        assert json.dumps(replay[rid]) == json.dumps(committed[rid]), rid


def test_alignment_stays_the_last_key_of_every_anchor(pristine):
    """PR #863's frozen-bytes invariant (test_encode_479_forced_selected.py): `alignment`
    is the last key of each anchor that carries it. Both the encoder's output and the
    committed ledger must keep it last, on every record this batch touches (the
    INST-f0-style SELECTED records gain measured_error*/fit_* keys that must land
    BEFORE it). Reverting the encoder's move-to-end makes the first assert fail."""
    _run(pristine)
    for label, path in (("replay", pristine), ("committed", REAL)):
        ids = _by_id(json.loads(path.read_text()))
        with_alignment = [r for r in enc.IDS if "alignment" in ids[r]]
        assert with_alignment, label
        for rid in with_alignment:
            assert list(ids[rid])[-1] == "alignment", (label, rid, list(ids[rid])[-4:])


def test_existing_fragment_refused_before_any_ledger_write(pristine):
    changes = pristine.parent / "changes.d"
    changes.mkdir()
    (changes / f"{enc.FRAGMENT_ID}.json").write_text("{}")
    before = pristine.read_bytes()
    with pytest.raises(SystemExit, match="already exists"):
        _run(pristine)
    assert pristine.read_bytes() == before


def test_wrong_cap_ruling_is_refused(pristine, monkeypatch):
    monkeypatch.setitem(enc.CAPS, "MEAS-alphas", ("coherent", "incoherent"))
    with pytest.raises(SystemExit, match="ruling says"):
        _run(pristine)
