"""Tests for scripts/encode_656_chain_repoints.py (QBP#656 section B, part 1).

Each test runs the encoder on temp COPIES of the real ledger and register, rebuilt into the
PRE-edit state (so the suite still passes after the committed files have been edited).
"""

import json
import shutil
import subprocess
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import encode_656_chain_repoints as enc  # noqa: E402

SCRIPTS = Path(__file__).resolve().parent
ROOTDIR = SCRIPTS.parent

EXPECTED_NEW = {
    "PRED-conformal-sound-speed-1-over-3": ["PROOF-3gen"],
    "PRED-magnetar-energy-fraction-1-over-3": ["PROOF-3gen"],
    "DERIV-sterngerlach-qbp": ["DERIV-born"],
    "DERIV-angle-dependent-qbp": ["DERIV-born"],
    "DERIV-general3d-qbp": ["DERIV-born"],
    "DERIV-measurement-ansatz-basic": ["DERIV-born"],
    "PRED-cosmic-birefringence": ["PROOF-g2", "PROOF-fano-genesis", "PROOF-3gen"],
    "PRED-a0-saturating-Fmax-7": [
        "PRED-a0-redshift-linear",
        "DERIV-sedenion",
        "PROOF-fano-genesis",
    ],
    "PROOF-iron-56-double-octet": [
        "PROOF-alpha-particle-quaternion",
        "PROOF-cd-algebra-finrank-2n",
    ],
    "PROOF-silicon-28-fano-ladder": [
        "PROOF-alpha-particle-quaternion",
        "PROOF-cd-algebra-finrank-2n",
    ],
}
CASCADE = {
    "PRED-tov-mass-at-bump-peak",
    "INSIGHT-eos-integration-shifts-tov-by-30pct",
}


def _by_id(data):
    return {a["id"]: a for a in data["anchors"]}


def _w(path, data):
    path.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n")


@pytest.fixture()
def pristine(tmp_path):
    """(ledger, register) copies reset to the pre-edit state of the 10 owners + 12 entries."""
    led, reg = tmp_path / "ledger.json", tmp_path / "register.json"
    shutil.copy(enc.LEDGER, led)
    shutil.copy(enc.REGISTER, reg)
    data = json.loads(led.read_text())
    ids = _by_id(data)
    for rid, old, _ in enc.ROWS.values():
        ids[rid]["prediction_chain"] = list(old)
    _w(led, data)
    r = json.loads(reg.read_text())
    have = {e["id"] for e in r["chain_debt"]}
    template = r["chain_debt"][0]
    for rid in enc.REGISTER_REMOVE:
        if rid not in have:  # committed register already edited: re-add a stub entry
            r["chain_debt"].append({**template, "id": rid})
    _w(reg, r)
    return led, reg


def _run(led, reg, *extra):
    enc.main(["--ledger", str(led), "--register", str(reg), *extra])


def _audit(led, reg):
    return subprocess.run(
        [
            sys.executable,
            str(SCRIPTS / "root_audit.py"),
            "--ledger",
            str(led),
            "--register",
            str(reg),
        ],
        capture_output=True,
        text=True,
    )


def test_table_matches_spec():
    assert set(enc.IDS) == set(EXPECTED_NEW) and len(enc.IDS) == 10
    assert {o: n for o, _, n in enc.ROWS.values()} == EXPECTED_NEW
    assert set(enc.REGISTER_REMOVE) == set(EXPECTED_NEW) | CASCADE


def test_each_edit_exact(pristine):
    led, reg = pristine
    _run(led, reg)
    ids = _by_id(json.loads(led.read_text()))
    for rid, new in EXPECTED_NEW.items():
        assert ids[rid]["prediction_chain"] == new, rid


def test_only_declared_records_change(pristine):
    led, reg = pristine
    before = json.loads(led.read_text())
    _run(led, reg)
    after = json.loads(led.read_text())
    assert {k: v for k, v in after.items() if k != "anchors"} == {
        k: v for k, v in before.items() if k != "anchors"
    }
    b, a = _by_id(before), _by_id(after)
    assert list(b) == list(a)
    assert {r for r in b if b[r] != a[r]} == set(EXPECTED_NEW)
    for rid in EXPECTED_NEW:
        diff = {k for k in set(b[rid]) | set(a[rid]) if b[rid].get(k) != a[rid].get(k)}
        assert diff == {"prediction_chain"}, (rid, diff)


def test_register_removal_exact_and_nothing_else(pristine):
    led, reg = pristine
    before_text = reg.read_text()
    before = json.loads(before_text)
    _run(led, reg)
    after = json.loads(reg.read_text())
    assert {k: v for k, v in after.items() if k != "chain_debt"} == {
        k: v for k, v in before.items() if k != "chain_debt"
    }
    gone = {e["id"] for e in before["chain_debt"]} - {
        e["id"] for e in after["chain_debt"]
    }
    assert gone == set(EXPECTED_NEW) | CASCADE and len(gone) == 12
    assert after["chain_debt"] == [
        e for e in before["chain_debt"] if e["id"] not in gone
    ]
    # byte-level: the new file is the old file minus whole entries (pure deletions)
    old_lines, new_lines = before_text.splitlines(), reg.read_text().splitlines()
    it = iter(old_lines)
    assert all(line in it for line in new_lines)


def test_audit_passes_after_edit_on_real_files(pristine):
    led, reg = pristine
    _run(led, reg)
    p = _audit(led, reg)
    assert p.returncode == 0 and "warnings=0" in p.stdout, p.stdout + p.stderr


def test_fragment_written(pristine):
    led, reg = pristine
    _run(led, reg, "--pr", "863")
    frag = json.loads(
        (led.parent / "changes.d" / "656-chain-repoints-part1.json").read_text()
    )
    assert frag["pr"] == 863 and sorted(frag["touched_ids"]) == sorted(enc.IDS)


@pytest.mark.parametrize("rid", ["PRED-cosmic-birefringence", "DERIV-sterngerlach-qbp"])
def test_stale_ledger_refused_and_nothing_written(pristine, rid):
    led, reg = pristine
    data = json.loads(led.read_text())
    _by_id(data)[rid]["prediction_chain"] = ["PROOF-something-else"]
    _w(led, data)
    lt, rt = led.read_text(), reg.read_text()
    with pytest.raises(SystemExit, match="pre-edit state"):
        _run(led, reg)
    assert led.read_text() == lt and reg.read_text() == rt
    assert not (led.parent / "changes.d").exists()


def test_stale_register_refused_and_nothing_written(pristine):
    led, reg = pristine
    r = json.loads(reg.read_text())
    r["chain_debt"] = [e for e in r["chain_debt"] if e["id"] != "DERIV-general3d-qbp"]
    _w(reg, r)
    lt, rt = led.read_text(), reg.read_text()
    with pytest.raises(SystemExit, match="pre-edit state"):
        _run(led, reg)
    assert led.read_text() == lt and reg.read_text() == rt


def test_missing_target_refused(pristine, monkeypatch):
    led, reg = pristine
    old = enc.ROWS[1]
    monkeypatch.setitem(enc.ROWS, 1, (old[0], old[1], ["PROOF-no-such-id"]))
    lt = led.read_text()
    with pytest.raises(SystemExit, match="not in the ledger"):
        _run(led, reg)
    assert led.read_text() == lt


def test_rerun_is_refused(pristine):
    led, reg = pristine
    _run(led, reg)
    lt, rt = led.read_text(), reg.read_text()
    with pytest.raises(SystemExit, match="pre-edit state"):
        _run(led, reg, "--pr", "863")
    assert led.read_text() == lt and reg.read_text() == rt


def test_dry_run_writes_nothing(pristine):
    led, reg = pristine
    lt, rt = led.read_text(), reg.read_text()
    _run(led, reg, "--dry-run")
    assert led.read_text() == lt and reg.read_text() == rt
    assert not (led.parent / "changes.d").exists()


def test_mutant_wrong_target_id_is_killed(pristine, monkeypatch):
    """Mutant: row 9 re-pointed to a wrong but existing id is caught by the exact check."""
    led, reg = pristine
    o, old, _ = enc.ROWS[9]
    monkeypatch.setitem(enc.ROWS, 9, (o, old, ["PROOF-g2", "PROOF-g2", "PROOF-3gen"]))
    _run(led, reg)
    ids = _by_id(json.loads(led.read_text()))
    with pytest.raises(AssertionError):
        assert ids[o]["prediction_chain"] == EXPECTED_NEW[o]


def test_mutant_one_register_entry_too_few_fails_audit(pristine, monkeypatch):
    """Mutant: leave one cascade entry registered -> the audit must fail STALE."""
    led, reg = pristine
    monkeypatch.setattr(
        enc,
        "REGISTER_REMOVE",
        tuple(i for i in enc.REGISTER_REMOVE if i != enc.CASCADE[0]),
    )
    _run(led, reg)
    p = _audit(led, reg)
    assert p.returncode != 0 and "STALE" in (p.stdout + p.stderr)
