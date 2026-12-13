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
    "DERIV-crystallisation-spectral-moments": [
        "PROOF-spectral-action-moment-scaling",
        "REF-spectral-action-principle",
    ],
    "INSIGHT-locale-condensed-chain": ["PROOF-spatial-first-link-condensed-locale"],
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
    """(ledger, register) copies reset to the pre-edit state of the 12 owners, the new REF and the 13 entries."""
    led, reg = tmp_path / "ledger.json", tmp_path / "register.json"
    shutil.copy(enc.LEDGER, led)
    shutil.copy(enc.REGISTER, reg)
    data = json.loads(led.read_text())
    ids = _by_id(data)
    data["anchors"] = [a for a in data["anchors"] if a["id"] not in enc.NEW_IDS]
    ids = _by_id(data)
    for rid, old, _ in enc.ROWS.values():
        ids[rid]["prediction_chain"] = list(old)
    for rid, path, old, new in reversed(enc.TEXT_EDITS):
        parent = ids[rid]
        for k in path[:-1]:
            parent = parent[k]
        if new in parent[path[-1]]:  # committed ledger already edited: undo
            parent[path[-1]] = parent[path[-1]].replace(new, old)
    _w(led, data)
    r = json.loads(reg.read_text())
    have = {e["id"] for e in r["chain_debt"]}
    template = r["chain_debt"][0]
    for e in r["chain_debt"]:  # committed register already rewritten: restore old text
        for f, (old_v, new_v) in enc.REGISTER_REWRITE.get(e["id"], {}).items():
            if e.get(f) == new_v:
                e[f] = old_v
    for rid in enc.REGISTER_REMOVE:
        if rid not in have:  # committed register already edited: re-add a stub entry
            r["chain_debt"].append({**template, "id": rid})
    missing_rw = [
        rid
        for rid in enc.REGISTER_REWRITE
        if rid not in {e["id"] for e in r["chain_debt"]}
    ]
    if missing_rw:
        # a later PR (issue #857) removed an entry this encoder rewrites because its record
        # now grounds: restore the entry EXACTLY as it was at the replay base, in place
        base = json.loads(
            subprocess.run(
                [
                    "git",
                    "-C",
                    str(ROOTDIR),
                    "show",
                    f"{BASE_SHA}:{enc.REGISTER.relative_to(ROOTDIR).as_posix()}",
                ],
                capture_output=True,
                text=True,
                check=True,
            ).stdout
        )
        order = {e["id"]: i for i, e in enumerate(base["chain_debt"])}
        r["chain_debt"] += [e for e in base["chain_debt"] if e["id"] in missing_rw]
        r["chain_debt"].sort(key=lambda e: order.get(e["id"], 10**6))
    _w(reg, r)
    return led, reg


def _run(led, reg, *extra):
    enc.main(["--ledger", str(led), "--register", str(reg), *extra])


def _without_stale_857(reg):
    """Issue #857: `DERIV-crystallisation-spectral-moments` now grounds (its REF terminator is
    pinned and not untested), so the audit calls its register entry STALE and the real
    register no longer carries it. This encoder still rewrites that entry when it is there;
    audit the result without it, as the committed register is."""
    r = json.loads(reg.read_text())
    r["chain_debt"] = [e for e in r["chain_debt"] if e["id"] != enc.ROW7]
    out = reg.parent / "register_audit.json"
    out.write_text(json.dumps(r))
    return out


def _audit(led, reg):
    reg = _without_stale_857(reg)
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
    assert set(enc.OWNERS) == set(EXPECTED_NEW) and len(enc.OWNERS) == 12
    assert {o: n for o, _, n in enc.ROWS.values()} == EXPECTED_NEW
    assert (
        set(enc.REGISTER_REMOVE)
        == (set(EXPECTED_NEW) - {"DERIV-crystallisation-spectral-moments"}) | CASCADE
        and len(enc.REGISTER_REMOVE) == 13
    )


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
    assert list(a) == list(b) + list(enc.NEW_IDS)  # minted anchors appended, no reorder
    assert {r for r in b if b[r] != a[r]} == set(enc.IDS) and len(enc.IDS) == 20
    allowed = {"prediction_chain", "notes", "verification", "name", "description"}
    for rid in enc.IDS:
        diff = {k for k in set(b[rid]) | set(a[rid]) if b[rid].get(k) != a[rid].get(k)}
        assert diff and diff <= allowed, (rid, diff)
    for rid in EXPECTED_NEW:
        assert b[rid]["prediction_chain"] != a[rid]["prediction_chain"]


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
    assert gone == set(enc.REGISTER_REMOVE) and len(gone) == 13
    survivors = [e for e in before["chain_debt"] if e["id"] not in gone]
    assert [e["id"] for e in after["chain_debt"]] == [e["id"] for e in survivors]
    for o, n in zip(survivors, after["chain_debt"]):
        if o["id"] in enc.REGISTER_REWRITE:  # only the declared fields differ
            diff = {k for k in set(o) | set(n) if o.get(k) != n.get(k)}
            assert diff == set(enc.REGISTER_REWRITE[o["id"]])
        else:
            assert o == n
    # byte-level: apart from the rewritten entry, pure whole-entry deletions
    keep = [l for l in reg.read_text().splitlines() if "REF-spectral" not in l]
    it = iter(before_text.splitlines())
    assert all(
        any(line == x for x in it)
        for line in keep
        if line.strip()
        not in (
            '"resolution": '
            + json.dumps(
                enc.REGISTER_REWRITE[enc.ROW7]["resolution"][1], ensure_ascii=False
            )
            + ",",
            '"added_by": '
            + json.dumps(
                enc.REGISTER_REWRITE[enc.ROW7]["added_by"][1], ensure_ascii=False
            ),
        )
    )


def test_surviving_register_entry_rewritten_exactly(pristine):
    led, reg = pristine
    _run(led, reg)
    e = {x["id"]: x for x in json.loads(reg.read_text())["chain_debt"]}[enc.ROW7]
    assert e["paths"] == [
        "DERIV-crystallisation-spectral-moments -> REF-spectral-action-principle "
        "(REF not terminal until issue #857)"
    ]
    assert e["added"] == "2026-09-11" and e["kind"] == "dangling-derived-chain"
    assert e["added_by"].startswith("#654 D6 first run; ")
    assert "stays registered until issue #857" in e["resolution"]


def test_stale_register_text_refused(pristine):
    led, reg = pristine
    r = json.loads(reg.read_text())
    for e in r["chain_debt"]:
        if e["id"] == enc.ROW7:
            e["paths"] = ["something else"]
    _w(reg, r)
    lt = led.read_text()
    with pytest.raises(SystemExit, match="pre-edit state"):
        _run(led, reg)
    assert led.read_text() == lt


def test_new_ref_anchor_exact(pristine):
    led, reg = pristine
    _run(led, reg)
    a = _by_id(json.loads(led.read_text()))["REF-spectral-action-principle"]
    assert a["provenance"] == "T" and a["provenance_kind"] == "theory-external"
    assert a["tier"] == 3 and a["status"] == "coherent" and a["prediction_chain"] == []
    assert not {k for k in a if k.startswith(("measured_v", "measured_e", "predicted"))}
    assert "measured_value" not in a and "fit_sigma" not in a
    assert "10.1007/s002200050126" in a["measured_source"]
    assert "Commun. Math. Phys. 186, 731-750 (1997)" in a["measured_source"]
    assert "Crossref metadata only" in a["notes"] and "not read" in a["notes"]
    assert "NOT a QBP derivation" in a["description"]


# The PR's merge base (git merge-base origin/master HEAD, re-pinned to 317ec8e after merging master for PR #862). Pinned, not
# origin/master: this test runs in CI on every later PR and on master, where "master" no
# longer means "the state before this change".
BASE_SHA = "317ec8ea3230d26ebf4beb7f983289b8786965ac"
FRAG_PATH = enc.LEDGER.parent / "changes.d" / "656-chain-repoints.json"


def _replay_from_base(tmp_path):
    """Run the encoder on BASE_SHA's ledger/register. Returns (ledger path, register path,
    fragment text, base ledger dict, base register dict). FAILS (never skips) if BASE_SHA is
    unavailable."""

    def show(path):
        r = subprocess.run(
            ["git", "-C", str(ROOTDIR), "show", f"{BASE_SHA}:{path}"],
            capture_output=True,
            text=True,
        )
        if r.returncode:
            pytest.fail(
                f"replay base commit {BASE_SHA} is not available in this checkout "
                f"({r.stderr.strip()}); this test needs full history (fetch-depth: 0)"
            )
        return r.stdout

    base_led = show(enc.LEDGER.relative_to(ROOTDIR).as_posix())
    base_reg = show(enc.REGISTER.relative_to(ROOTDIR).as_posix())
    d = tmp_path / "inv"
    d.mkdir()
    led, reg = d / "ledger.json", tmp_path / "register.json"
    led.write_text(base_led)
    reg.write_text(base_reg)
    _run(led, reg, "--pr", str(json.loads(FRAG_PATH.read_text())["pr"]))
    frag = (d / "changes.d" / "656-chain-repoints.json").read_text()
    return led, reg, frag, json.loads(base_led), json.loads(base_reg)


def _check_declared(have_led, have_reg, replay_led, replay_reg):
    """Declared records of the committed (parsed) ledger/register equal the replay's."""
    want, have = _by_id(replay_led), _by_id(have_led)
    for rid in enc.IDS + enc.NEW_IDS:
        assert rid in have, f"declared anchor {rid} missing from the committed ledger"
        assert have[rid] == want[rid], f"committed {rid} differs from the replay"
    want_reg = {e["id"]: e for e in replay_reg["chain_debt"]}
    have_r = {e["id"]: e for e in have_reg["chain_debt"]}
    for rid in enc.REGISTER_REMOVE:
        assert rid not in want_reg
        assert rid not in have_r, f"removed register entry {rid} reappeared"
    for rid in enc.REGISTER_REWRITE:  # may legitimately be gone later (issue #857)
        if rid in have_r:
            assert have_r[rid] == want_reg[rid], f"register entry {rid} differs"


def test_committed_state_matches_replay_of_declared_records(tmp_path):
    """Everything the encoder declares in the committed tree equals its output replayed from
    BASE_SHA (the PR's merge base, pinned: this test runs on master in CI forever, where
    origin/master no longer means the state before this change).

    Scope is deliberately only what the encoder DECLARES: each edited anchor (all fields),
    the minted anchor, the removed / rewritten register entries, and the fragment. A
    whole-file equality would break the first later ledger PR on master, so it is asserted
    only while it still holds (next test). Consequence, by design: a later PR that edits one
    of these declared anchors must update or retire this test in the same PR."""
    led, reg, frag, _bl, _br = _replay_from_base(tmp_path)
    _check_declared(
        json.loads(enc.LEDGER.read_text()),
        json.loads(enc.REGISTER.read_text()),
        json.loads(led.read_text()),
        json.loads(reg.read_text()),
    )
    assert json.loads(frag) == json.loads(FRAG_PATH.read_text())


def test_committed_files_equal_replay_while_pr_is_sole_change(tmp_path):
    """Strict whole-file equality, only while nothing outside the declared records has
    changed since BASE_SHA (this PR is the sole change); otherwise it skips on purpose and
    the declared-records test above carries the guarantee."""
    led, reg, frag, base_led, base_reg = _replay_from_base(tmp_path)
    declared = set(enc.IDS) | set(enc.NEW_IDS)
    have = json.loads(enc.LEDGER.read_text())

    def rest(data):
        return (
            {k: v for k, v in data.items() if k != "anchors"},
            [a for a in data["anchors"] if a["id"] not in declared],
        )

    if rest(have) != rest(base_led):
        pytest.skip("ledger changed outside the declared records since BASE_SHA")
    have_reg = json.loads(enc.REGISTER.read_text())
    gone = set(enc.REGISTER_REMOVE) | set(enc.REGISTER_REWRITE)

    def rest_reg(r):
        return (
            {k: v for k, v in r.items() if k != "chain_debt"},
            [e for e in r["chain_debt"] if e["id"] not in gone],
        )

    if rest_reg(have_reg) != rest_reg(base_reg):
        pytest.skip("register changed outside the declared entries since BASE_SHA")
    assert led.read_text() == enc.LEDGER.read_text()
    assert reg.read_text() == enc.REGISTER.read_text()
    assert frag == FRAG_PATH.read_text()


@pytest.mark.parametrize("mutant", ["anchor", "register_reappears"])
def test_declared_records_check_kills_record_level_mutants(tmp_path, mutant):
    """Mutants applied to the committed state must fail the declared-records comparison."""
    led, reg, _frag, _bl, _br = _replay_from_base(tmp_path)
    have_led = json.loads(enc.LEDGER.read_text())
    have_reg = json.loads(enc.REGISTER.read_text())
    if mutant == "anchor":
        _by_id(have_led)["PRED-cosmic-birefringence"]["prediction_chain"] = [
            "PROOF-g2",
            "PROOF-g2",
            "PROOF-3gen",
        ]
    else:
        have_reg["chain_debt"].append(
            {"id": enc.REGISTER_REMOVE[0], "kind": "dangling-derived-chain"}
        )
    with pytest.raises(AssertionError):
        _check_declared(
            have_led,
            have_reg,
            json.loads(led.read_text()),
            json.loads(reg.read_text()),
        )


def test_mutant_ref_dropped_from_row7_is_killed(pristine, monkeypatch):
    """Mutant: row 7 without the REF; the exact-chain and register checks must notice."""
    led, reg = pristine
    o, old, _ = enc.ROWS[7]
    monkeypatch.setitem(enc.ROWS, 7, (o, old, ["PROOF-spectral-action-moment-scaling"]))
    _run(led, reg)
    ids = _by_id(json.loads(led.read_text()))
    with pytest.raises(AssertionError):
        assert ids[o]["prediction_chain"] == EXPECTED_NEW[o]
    # (Before issue #857 the audit also noticed: with the REF absent the row-7 register entry
    # went STALE. Since #857 that entry is stale either way, because the REF now grounds, so
    # the exact-chain assertion above is the kill.)


def test_text_edits_exact(pristine):
    led, reg = pristine
    before = _by_id(json.loads(led.read_text()))
    _run(led, reg)
    after = _by_id(json.loads(led.read_text()))
    for rid, path, old, new in enc.TEXT_EDITS:
        b, a = before[rid], after[rid]
        for k in path:
            b, a = b[k], a[k]
        assert old in b and new in a and old not in a.replace(new, "")
    # every other character of each edited field is byte-identical
    for rid, path, _, _ in enc.TEXT_EDITS:
        b, a = before[rid], after[rid]
        for k in path[:-1]:
            b, a = b[k], a[k]
        f = path[-1]
        text = b[f]
        for r2, p2, old, new in enc.TEXT_EDITS:
            if r2 == rid and p2 == path:
                text = text.replace(old, new)
        assert a[f] == text
    v = after["PROOF-rule-descent-straight-ray"]["verification"]["verifier"]
    assert "build run 2026-09-24 (America/New_York); verified_at is the UTC date;" in v
    n = after["INSIGHT-locale-condensed-chain"]["notes"]
    assert n.endswith(
        "Open dependency (not ground): CONJ-condensed-math-for-transition-state, the pointless/transition case."
    )
    assert "14,400" not in after["PROOF-42zd"]["description"]
    assert "injective at finite time" not in after["FLAG-rule-flow-open"]["description"]


@pytest.mark.parametrize(
    "rid,path",
    [
        ("PROOF-rule-gram-invariants-ode", ("verification", "verifier")),
        ("PROOF-42zd", ("description",)),
        ("FLAG-rule-flow-open", ("description",)),
        ("INSIGHT-locale-condensed-chain", ("notes",)),
    ],
)
def test_stale_text_refused(pristine, rid, path):
    led, reg = pristine
    data = json.loads(led.read_text())
    parent = _by_id(data)[rid]
    for k in path[:-1]:
        parent = parent[k]
    parent[path[-1]] = parent[path[-1]] + " (edited)"
    for r2, p2, old, _ in enc.TEXT_EDITS:  # break the old substring
        if r2 == rid and p2 == path:
            parent[path[-1]] = parent[path[-1]].replace(old, "x" + old[1:])
    _w(led, data)
    lt, rt = led.read_text(), reg.read_text()
    with pytest.raises(SystemExit, match="pre-edit state|stale"):
        _run(led, reg)
    assert led.read_text() == lt and reg.read_text() == rt


def test_mutant_text_edit_missing_is_killed(pristine, monkeypatch):
    """Mutant: drop the AC10 edit; the text-exactness check must notice."""
    led, reg = pristine
    kept = [t for t in enc.TEXT_EDITS if t[0] != "FLAG-rule-flow-open"]
    monkeypatch.setattr(enc, "TEXT_EDITS", kept)
    monkeypatch.setattr(
        enc, "IDS", tuple(i for i in enc.IDS if i != "FLAG-rule-flow-open")
    )
    _run(led, reg)
    d = _by_id(json.loads(led.read_text()))["FLAG-rule-flow-open"]["description"]
    with pytest.raises(AssertionError):
        assert "injective at finite time" not in d


def test_audit_passes_after_edit_on_real_files(pristine):
    led, reg = pristine
    _run(led, reg)
    p = _audit(led, reg)
    assert p.returncode == 0 and "warnings=0" in p.stdout, p.stdout + p.stderr


def test_fragment_written(pristine):
    led, reg = pristine
    _run(led, reg, "--pr", "863")
    frag = json.loads(
        (led.parent / "changes.d" / "656-chain-repoints.json").read_text()
    )
    assert frag["pr"] == 863 and sorted(frag["touched_ids"]) == sorted(
        enc.IDS + enc.NEW_IDS
    )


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
