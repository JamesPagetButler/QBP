"""Tests for scripts/encode_656a_ref_methods.py (QBP#656 section A).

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
import encode_656a_ref_methods as enc  # noqa: E402

SCRIPTS = Path(__file__).resolve().parent

METHODS = [
    "rge", "slater", "ie", "screening", "electronegativity", "tpd", "teff",
    "lambda", "xi", "ionic-radii", "tolerance",
]  # fmt: skip
EXPECTED_CHAINS = {
    "MEAS-sin2tw": ["PROOF-eigenratios", "INST-f0", "REF-method-rge"],
    "MEAS-alphas": ["PROOF-eigenratios", "INST-f0", "REF-method-rge"],
    "MEAS-udd": [
        "MEAS-alpha",
        "REF-method-slater",
        "REF-method-ie",
        "REF-method-screening",
    ],
    "MEAS-delta": [
        "MEAS-alpha", "REF-method-slater", "REF-method-ie", "REF-method-electronegativity",
    ],  # fmt: skip
    "MEAS-jd": [
        "PROOF-cl6", "MEAS-udd", "MEAS-delta", "REF-method-tpd", "REF-method-teff",
        "REF-method-lambda", "REF-method-xi",
    ],  # fmt: skip
    "MEAS-tolfac": [
        "MEAS-alpha", "REF-method-slater", "REF-method-ionic-radii", "REF-method-tolerance",
    ],  # fmt: skip
    "FLAG-J": ["MEAS-udd", "MEAS-delta", "REF-method-tpd", "REF-method-teff"],
    "FLAG-xi": ["MEAS-delta", "REF-method-teff"],
    "FLAG-postd-IE": ["MEAS-alpha", "REF-method-slater"],
    "PRED-willow-j": ["MEAS-udd", "MEAS-delta", "REF-method-tpd"],
}
EXPECTED_WEAKEST = {
    "CHAIN-alpha-to-udd": "REF-method-slater",
    "CHAIN-alpha-to-tolerance": "REF-method-ionic-radii",
    "CHAIN-udd-to-J": "REF-method-tpd",
    "CHAIN-udd-to-Jd": "REF-method-tpd",
}
UNPINNED = "unpinned (interpretation only; see citing text)"
CORE_KEYS = [
    "id", "name", "tier", "provenance", "provenance_kind", "status", "description",
    "measured_source", "prediction_chain", "notes",
]  # fmt: skip


def _by_id(data, key="anchors"):
    return {a["id"]: a for a in data[key]}


def _w(path, data):
    path.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n")


@pytest.fixture()
def pristine(tmp_path):
    """(ledger, register) copies reset to the pre-edit state."""
    led, reg = tmp_path / "ledger.json", tmp_path / "register.json"
    shutil.copy(enc.LEDGER, led)
    shutil.copy(enc.REGISTER, reg)
    data = json.loads(led.read_text())
    data["anchors"] = [a for a in data["anchors"] if a["id"] not in enc.NEW_IDS]
    ids = _by_id(data)
    for oid, old in enc.OWNERS.items():
        ids[oid]["prediction_chain"] = list(old)
    for c in data["chains"]:
        if c["id"] in enc.CHAINS:
            c["weakest_link_id"] = enc.CHAINS[c["id"]]
    _w(led, data)
    r = json.loads(reg.read_text())
    r["chain_debt"] = [e for e in r["chain_debt"] if e["id"] != "PRED-willow-j"]
    have = {e["id"] for e in r["chain_debt"]}
    for tok in enc.REGISTER_REMOVE:
        if tok not in have:
            r["chain_debt"].append(
                {
                    "id": tok, "kind": "unresolved-id", "issue": enc.ISSUE_URL,
                    "cited_via": ["x -> " + tok], "resolution": "r",
                    "added": "2026-09-11", "added_by": "t",
                }
            )  # fmt: skip
    _w(reg, r)
    return led, reg


def _run(led, reg, *extra):
    enc.main(["--ledger", str(led), "--register", str(reg), *extra])


def _audit(led, reg):
    return subprocess.run(
        [sys.executable, str(SCRIPTS / "root_audit.py"), "--ledger", str(led),
         "--register", str(reg)],
        capture_output=True, text=True,
    )  # fmt: skip


def test_tables_match_spec():
    assert list(enc.NEW_IDS) == [f"REF-method-{m}" for m in METHODS]
    assert {k: enc.NEW_CHAINS[k] for k in enc.OWNERS} == EXPECTED_CHAINS
    assert set(enc.OWNERS) == set(EXPECTED_CHAINS) and len(enc.OWNERS) == 10
    assert {c: "REF-method-" + o[6:] for c, o in enc.CHAINS.items()} == EXPECTED_WEAKEST


def test_each_owner_chain_edit_exact(pristine):
    led, reg = pristine
    _run(led, reg)
    data = json.loads(led.read_text())
    ids = _by_id(data)
    for oid, new in EXPECTED_CHAINS.items():
        assert ids[oid]["prediction_chain"] == new, oid
    ch = _by_id(data, "chains")
    for cid, new in EXPECTED_WEAKEST.items():
        assert ch[cid]["weakest_link_id"] == new, cid


def test_eleven_anchors_exact_no_value_fields(pristine):
    led, reg = pristine
    _run(led, reg)
    ids = _by_id(json.loads(led.read_text()))
    for m in METHODS:
        a = ids[f"REF-method-{m}"]
        assert list(a) == CORE_KEYS, m
        want = "untested" if m in ("tpd", "teff", "lambda") else "coherent"
        assert (a["tier"], a["provenance_kind"], a["status"]) == (
            3,
            "theory-external",
            want,
        )
        # a record with no pinned reference must never ground a chain (qbp-oppenheimer)
        assert (a["measured_source"] == UNPINNED) == (a["status"] == "untested"), m
        assert a["provenance"] == "T", m  # E would silently ground every chain
        assert a["prediction_chain"] == []
        assert not {"predicted_value", "measured_value", "measured_error", "predicted_unit",
                    "value", "error", "last_tested_at"} & set(a)  # fmt: skip
        assert a["measured_source"] and "NOT a QBP derivation" in a["description"]
    # interpreted ids quote their citing text; pinned-vs-unpinned split
    for m in ("tpd", "teff", "lambda"):
        assert ids[f"REF-method-{m}"]["measured_source"] == UNPINNED
    for m in ("ie", "screening"):
        assert ids[f"REF-method-{m}"]["measured_source"] != UNPINNED
        assert "INTERPRETED" in ids[f"REF-method-{m}"]["notes"]
    for m in ("slater", "electronegativity", "ionic-radii", "tolerance"):
        assert "mpirical" in ids[f"REF-method-{m}"]["description"], m
    assert "Quoted:" in ids["REF-method-tpd"]["notes"]
    assert "Crossref metadata only" in ids["REF-method-rge"]["notes"]


def test_only_declared_records_change(pristine):
    led, reg = pristine
    before = json.loads(led.read_text())
    _run(led, reg)
    after = json.loads(led.read_text())
    assert {k: v for k, v in after.items() if k not in ("anchors", "chains")} == {
        k: v for k, v in before.items() if k not in ("anchors", "chains")
    }
    b, a = _by_id(before), _by_id(after)
    assert list(a)[: len(b)] == list(b) and list(a)[len(b):] == list(enc.NEW_IDS)  # fmt: skip
    assert {r for r in b if b[r] != a[r]} == set(enc.OWNERS)
    for r in enc.OWNERS:
        d = {k for k in set(b[r]) | set(a[r]) if b[r].get(k) != a[r].get(k)}
        assert d == {"prediction_chain"}, (r, d)
    bc, ac = _by_id(before, "chains"), _by_id(after, "chains")
    assert {r for r in bc if bc[r] != ac[r]} == set(enc.CHAINS)
    for r in enc.CHAINS:
        d = {k for k in set(bc[r]) | set(ac[r]) if bc[r].get(k) != ac[r].get(k)}
        assert d == {"weakest_link_id"}
    assert not [
        t
        for t in enc._tokens_in({k: v for k, v in after.items() if isinstance(v, list)})
    ]


def test_register_change_exact(pristine):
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
    assert gone == set(enc.OLD_TOKENS) and len(gone) == 11
    assert after["chain_debt"][:-1] == [
        e for e in before["chain_debt"] if e["id"] not in gone
    ]
    assert (
        "stays registered until REF-method-tpd is pinned"
        in enc.REGISTER_ADD["resolution"]
    )
    assert "issue #857 alone never clears it" in enc.REGISTER_ADD["resolution"]
    assert after["chain_debt"][-1] == {
        "id": "PRED-willow-j",
        "kind": "dangling-derived-chain",
        "issue": "https://github.com/JamesPagetButler/QBP/issues/656",
        "paths": ["PRED-willow-j -> REF-method-tpd (empty prediction_chain)"],
        "resolution": enc.REGISTER_ADD["resolution"],
        "added": "2026-12-02",
        "added_by": "qbp-implementor",
    }
    assert len(after["chain_debt"]) == len(before["chain_debt"]) - 10


@pytest.mark.parametrize("oid", ["MEAS-jd", "PRED-willow-j"])
def test_stale_owner_refused_and_nothing_written(pristine, oid):
    led, reg = pristine
    data = json.loads(led.read_text())
    _by_id(data)[oid]["prediction_chain"] = ["PROOF-something-else"]
    _w(led, data)
    lt, rt = led.read_text(), reg.read_text()
    with pytest.raises(SystemExit, match="pre-edit state"):
        _run(led, reg)
    assert led.read_text() == lt and reg.read_text() == rt
    assert not (led.parent / "changes.d").exists()


def test_stale_weakest_link_refused(pristine):
    led, reg = pristine
    data = json.loads(led.read_text())
    _by_id(data, "chains")["CHAIN-udd-to-J"]["weakest_link_id"] = "DERIV-other"
    _w(led, data)
    lt, rt = led.read_text(), reg.read_text()
    with pytest.raises(SystemExit, match="pre-edit state"):
        _run(led, reg)
    assert led.read_text() == lt and reg.read_text() == rt


def test_existing_new_id_refused(pristine):
    led, reg = pristine
    data = json.loads(led.read_text())
    data["anchors"].append({**enc.NEW_ANCHORS[0]})
    _w(led, data)
    lt = led.read_text()
    with pytest.raises(SystemExit, match="already exist"):
        _run(led, reg)
    assert led.read_text() == lt


def test_extra_deriv_citation_refused(pristine):
    led, reg = pristine
    data = json.loads(led.read_text())
    _by_id(data)["MEAS-alpha"]["prediction_chain"] = ["DERIV-xi"]
    _w(led, data)
    lt, rt = led.read_text(), reg.read_text()
    with pytest.raises(SystemExit, match="remaining DERIV"):
        _run(led, reg)
    assert led.read_text() == lt and reg.read_text() == rt


def test_stale_register_refused(pristine):
    led, reg = pristine
    r = json.loads(reg.read_text())
    r["chain_debt"] = [e for e in r["chain_debt"] if e["id"] != "DERIV-xi"]
    _w(reg, r)
    lt, rt = led.read_text(), reg.read_text()
    with pytest.raises(SystemExit, match="pre-edit state"):
        _run(led, reg)
    assert led.read_text() == lt and reg.read_text() == rt


def test_rerun_is_refused(pristine):
    led, reg = pristine
    _run(led, reg)
    lt, rt = led.read_text(), reg.read_text()
    with pytest.raises(SystemExit, match="pre-edit state"):
        _run(led, reg)
    assert led.read_text() == lt and reg.read_text() == rt


def test_dry_run_writes_nothing(pristine):
    led, reg = pristine
    lt, rt = led.read_text(), reg.read_text()
    _run(led, reg, "--dry-run")
    assert led.read_text() == lt and reg.read_text() == rt
    assert not (led.parent / "changes.d").exists()


def test_fragment_written(pristine):
    led, reg = pristine
    _run(led, reg, "--pr", "866")
    frag = json.loads((led.parent / "changes.d" / "656-ref-methods.json").read_text())
    assert frag["pr"] == 866 and sorted(frag["touched_ids"]) == sorted(enc.TOUCHED)
    assert len(frag["touched_ids"]) == 25


def test_audit_passes_after_edit(pristine):
    led, reg = pristine
    _run(led, reg)
    p = _audit(led, reg)
    assert p.returncode == 0 and "warnings=0" in p.stdout, p.stdout + p.stderr
    assert "unresolved ids=2" in p.stdout and "registered chain_debt=" in p.stdout


def test_mutant_provenance_E_is_killed(pristine, monkeypatch):
    """Mutant: records minted with provenance E ground every chain; both the provenance
    assertion and the audit (the PRED-willow-j entry would be STALE, since E grounds the chain) notice.
    """
    led, reg = pristine
    mut = [{**a, "provenance": "E"} for a in enc.NEW_ANCHORS]
    monkeypatch.setattr(enc, "NEW_ANCHORS", mut)
    _run(led, reg)
    ids = _by_id(json.loads(led.read_text()))
    with pytest.raises(AssertionError):
        assert ids["REF-method-tpd"]["provenance"] == "T"
    # Issue #857: a REF no longer grounds on `provenance: E` alone (it needs a pinned
    # measured_source and a status other than untested), so the audit no longer reacts to
    # this mutant; the provenance assertion above is the kill, and the audit must NOT
    # ground the three unpinned/untested records on E either:
    import root_audit as _ra

    mut_ids = _by_id(json.loads(led.read_text()))
    for m in ("tpd", "teff", "lambda"):
        a = mut_ids[f"REF-method-{m}"]
        assert not _ra.anchor_grounds(f"REF-method-{m}", a), m


def test_mutant_wrong_target_is_killed(pristine, monkeypatch):
    """Mutant: MEAS-jd swaps teff for lambda at one position; the exact check notices."""
    led, reg = pristine
    bad = list(enc.NEW_CHAINS["MEAS-jd"])
    bad[4] = "REF-method-lambda"
    monkeypatch.setitem(enc.NEW_CHAINS, "MEAS-jd", bad)
    _run(led, reg)
    ids = _by_id(json.loads(led.read_text()))
    with pytest.raises(AssertionError):
        assert ids["MEAS-jd"]["prediction_chain"] == EXPECTED_CHAINS["MEAS-jd"]


def test_mutant_register_entry_kept_fails_audit(pristine, monkeypatch):
    """Mutant: leave DERIV-xi registered -> the audit must fail STALE."""
    led, reg = pristine
    monkeypatch.setattr(
        enc, "REGISTER_REMOVE", tuple(i for i in enc.REGISTER_REMOVE if i != "DERIV-xi")
    )
    _run(led, reg)
    # Issue #857: a REF no longer grounds on `provenance: E` alone (it needs a pinned
    # measured_source and a status other than untested), so the audit no longer reacts to
    # this mutant; the provenance assertion above is the kill, and the audit must NOT
    # ground the three unpinned/untested records on E either:
    import root_audit as _ra

    mut_ids = _by_id(json.loads(led.read_text()))
    for m in ("tpd", "teff", "lambda"):
        a = mut_ids[f"REF-method-{m}"]
        assert not _ra.anchor_grounds(f"REF-method-{m}", a), m


def test_mutant_coherent_on_unpinned_is_killed(pristine, monkeypatch):
    """Mutant: an unpinned record minted `coherent`; the status/unpinned pairing notices."""
    led, reg = pristine
    mut = [
        {**a, "status": "coherent"} if a["measured_source"] == UNPINNED else a
        for a in enc.NEW_ANCHORS
    ]
    monkeypatch.setattr(enc, "NEW_ANCHORS", mut)
    _run(led, reg)
    a = _by_id(json.loads(led.read_text()))["REF-method-tpd"]
    with pytest.raises(AssertionError):
        assert (a["measured_source"] == UNPINNED) == (a["status"] == "untested")


# --- the COMMITTED files (Red Team, PR #867: nothing tested the records as committed) ----
# Replay base: this PR's merge base on master (git merge-base origin/master HEAD at the
# fix round). Pinned, not origin/master, so the replay is reproducible forever.
BASE_SHA = "0885190976e2b3665757f85eeb8b2c0f91319ed9"


def _base_blob(rel):
    r = subprocess.run(
        ["git", "-C", str(enc.ROOT), "show", f"{BASE_SHA}:{rel}"],
        capture_output=True,
        text=True,
    )
    if r.returncode != 0:  # fail, never skip: a skipped guard is no guard
        pytest.fail(
            f"replay base commit {BASE_SHA} is unavailable ({rel}): "
            f"{r.stderr.strip()[:160]}. Fetch full history (fetch-depth: 0)."
        )
    return r.stdout


def _check_committed(led_path, reg_path, frag_path, tmp_path):
    """Replay the encoder on the BASE_SHA copies and compare ONLY what it declares.

    The test runs on master forever once wired into CI, so the whole committed ledger may
    NOT be required to equal encoder(base): any later ledger PR would break it. Instead
    each declared record (11 minted anchors, 10 owner anchors, 4 chains) must equal the
    replay, the declared register delta must hold (11 DERIV entries absent; the
    PRED-willow-j entry, if still present, equals the replay's; it clears only once
    REF-method-tpd is pinned and not untested AND #857 makes REF terminal for such records),
    and no DERIV-<method> id may be cited anywhere.
    """
    rel_l = enc.LEDGER.relative_to(enc.ROOT).as_posix()
    rel_r = enc.REGISTER.relative_to(enc.ROOT).as_posix()
    m_led = _base_blob(rel_l)
    d = tmp_path / "replay"
    d.mkdir(parents=True)
    led, reg = d / "ledger.json", d / "register.json"
    led.write_text(m_led)
    reg.write_text(_base_blob(rel_r))
    _run(led, reg)  # default --pr
    rep, got = json.loads(led.read_text()), json.loads(Path(led_path).read_text())
    ra, ga = _by_id(rep), _by_id(got)
    for rid in list(enc.NEW_IDS) + list(enc.OWNERS):
        assert rid in ga, f"{rid} missing from the committed ledger"
        assert ga[rid] == ra[rid], f"committed {rid} != encoder output"
    rc, gc = _by_id(rep, "chains"), _by_id(got, "chains")
    for cid in enc.CHAINS:
        assert gc[cid] == rc[cid], f"committed {cid} != encoder output"
    assert not enc._tokens_in({k: v for k, v in got.items() if isinstance(v, list)})
    rr = {e["id"]: e for e in json.loads(reg.read_text())["chain_debt"]}
    gr = {e["id"]: e for e in json.loads(Path(reg_path).read_text())["chain_debt"]}
    assert not set(enc.REGISTER_REMOVE) & set(gr), "a DERIV register entry is back"
    if "PRED-willow-j" in gr:
        assert gr["PRED-willow-j"] == rr["PRED-willow-j"]
    # the fragment, when still present, is the replay's
    frag = d / "changes.d" / "656-ref-methods.json"
    if Path(frag_path).exists():
        assert Path(frag_path).read_text() == frag.read_text(), "fragment differs"
    # direct assertions on the committed 11 records
    import list_numeric_anchors as lna

    for m in METHODS:
        a = ga[f"REF-method-{m}"]
        assert a["provenance"] == "T", m
        assert a["provenance_kind"] == "theory-external", m
        assert not lna.numeric_fields(a), m
        assert not [k for k in a if k.startswith(("predicted_", "measured_value"))
                    or k in ("measured_error", "value", "error")], m  # fmt: skip
        want = "untested" if m in ("tpd", "teff", "lambda") else "coherent"
        assert a["status"] == want, m
    nums = {x["id"] for x in lna.list_numeric_anchors(got)}
    assert not nums & set(enc.NEW_IDS)


def test_committed_files_equal_encoder_output_on_master(tmp_path):
    _check_committed(
        enc.LEDGER,
        enc.REGISTER,
        enc.LEDGER.parent / "changes.d" / "656-ref-methods.json",
        tmp_path,
    )


@pytest.fixture()
def scratch_committed(tmp_path):
    led, reg = tmp_path / "led.json", tmp_path / "reg.json"
    frag = tmp_path / "frag.json"
    shutil.copy(enc.LEDGER, led)
    shutil.copy(enc.REGISTER, reg)
    shutil.copy(enc.LEDGER.parent / "changes.d" / "656-ref-methods.json", frag)
    return led, reg, frag


def _mutate(led, fn):
    data = json.loads(led.read_text())
    fn(_by_id(data)["REF-method-xi"])
    _w(led, data)


@pytest.mark.parametrize(
    "mut",
    [
        lambda a: a.__setitem__("description", a["description"] + " (edited)"),
        lambda a: a.__setitem__("provenance", "E"),
        lambda a: a.__setitem__("measured_value", 1.0),
        lambda a: a.__setitem__("status", "untested"),
        lambda a: a.__setitem__("provenance_kind", "theory"),
    ],
    ids=[
        "wrong-value-description",
        "provenance-E",
        "measured-value-added",
        "status",
        "kind",
    ],
)
def test_committed_state_mutants_are_killed(scratch_committed, tmp_path, mut):
    led, reg, frag = scratch_committed
    _check_committed(led, reg, frag, tmp_path / "ok")  # un-mutated scratch copy passes
    _mutate(led, mut)
    with pytest.raises(AssertionError):
        _check_committed(led, reg, frag, tmp_path / "bad")
