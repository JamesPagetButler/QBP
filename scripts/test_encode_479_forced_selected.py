"""Tests for scripts/encode_479_forced_selected.py (QBP#479 AC1 + AC3).

Runs the encoder on a copy of the real ledger with every `alignment` stripped (the
pre-encoding state), the real merged proposal and the real vendored schema, so the
three-way agreement it checks is the live one.
"""

import json
import shutil
import sys

import pytest

sys.path.insert(0, "scripts")
import encode_479_forced_selected as m  # noqa: E402
from cth_ledger_edit import canonical_dump  # noqa: E402

FROZEN = ("version", "changelog", "last_updated")


def _pre_encoding_ledger_text():
    doc = json.loads(m.LEDGER.read_text(encoding="utf-8"))
    for a in doc["anchors"]:
        a.pop("alignment", None)
    return canonical_dump(doc)


@pytest.fixture
def env(tmp_path):
    inv = tmp_path / "ledger-dir"
    inv.mkdir()
    ledger = inv / m.LEDGER.name
    ledger.write_text(_pre_encoding_ledger_text(), encoding="utf-8")
    proposal = tmp_path / m.PROPOSAL.name
    shutil.copy(m.PROPOSAL, proposal)
    schema = tmp_path / m.SCHEMA.name
    shutil.copy(m.SCHEMA, schema)
    return {
        "ledger": ledger,
        "proposal": proposal,
        "schema": schema,
        "changes": inv / "changes.d",
    }


def _argv(env, *extra):
    return [
        "--ledger",
        str(env["ledger"]),
        "--proposal",
        str(env["proposal"]),
        "--schema",
        str(env["schema"]),
        *extra,
    ]


def _targets():
    app = m.parse_appendix_a(m.PROPOSAL.read_text(encoding="utf-8"))
    return sorted((set(app) - set(m.HELD)) | set(m.ADDITIONS))


def test_tags_every_target_touches_nothing_else_and_writes_one_fragment(env):
    before = json.loads(env["ledger"].read_text(encoding="utf-8"))
    m.main(_argv(env, "--pr", "900"))
    after = json.loads(env["ledger"].read_text(encoding="utf-8"))

    targets = _targets()
    assert len(targets) == sum(m.EXPECTED_COUNTS.values())
    for k in FROZEN:
        assert after[k] == before[k]
    assert [k for k in after if after[k] != before[k]] == ["anchors"]
    b = {a["id"]: a for a in before["anchors"]}
    a_ = {a["id"]: a for a in after["anchors"]}
    assert list(b) == list(a_)  # no record added, removed or reordered
    changed = sorted(i for i in a_ if a_[i] != b[i])
    assert changed == targets
    for i in changed:
        rest = {k: v for k, v in a_[i].items() if k != "alignment"}
        assert json.dumps(rest) == json.dumps(b[i])  # only the new key; order kept
        assert list(a_[i])[-1] == "alignment"
    for i in m.HELD:
        assert "alignment" not in a_.get(i, {})

    frags = list(env["changes"].glob("*.json"))
    assert len(frags) == 1
    frag = json.loads(frags[0].read_text(encoding="utf-8"))
    assert frag["issue"] == 479 and frag["pr"] == 900
    assert frag["touched_ids"] == targets
    assert frag["encoder"] == m.ENCODER


def test_written_objects_are_exactly_the_section_6_shape(env):
    m.main(_argv(env, "--pr", "900"))
    after = json.loads(env["ledger"].read_text(encoding="utf-8"))
    app = m.parse_appendix_a(m.PROPOSAL.read_text(encoding="utf-8"))
    want = {i: (r["own"], r["rule"]) for i, r in app.items()}
    want.update({i: (t, rule) for i, (t, _b, rule) in m.ADDITIONS.items()})
    want.update({i: (r["tag"], "RULED") for i, r in m.RULED_RETAGS.items()})
    keys = ["tag", "basis_kind", "free_parameters", "convention", "basis", "ruled_by"]
    tagged = [a for a in after["anchors"] if "alignment" in a]
    for a in tagged:
        al = a["alignment"]
        assert list(al) == keys
        assert al["tag"] == want[a["id"]][0]
        assert al["basis_kind"] in m.BASIS_KINDS
        assert al["ruled_by"] == (
            m.RULED_RETAGS[a["id"]]["ruled_by"] if a["id"] in m.RULED_RETAGS else None
        )
        cav = m.CONVENTION_CAVEATS.get(a["id"])
        assert al["convention"] == (m.convention_of(a["id"]) if cav else None)
        if al["tag"] == "SELECTED":
            assert al["free_parameters"]
        assert al["basis"].startswith(want[a["id"]][1] + ": ")
        if al["tag"] == "FORCED":
            assert al["free_parameters"] == []
        # AC3 lives in the schema (Q5): never repeated in a record
        assert m.AC3_NOTE not in json.dumps(al, ensure_ascii=False)
    assert sum(1 for a in tagged if a["alignment"]["tag"] == "SELECTED") == (
        m.EXPECTED_COUNTS.get("SELECTED", 0)
    )


def test_ledger_validates_against_the_bumped_schema(env):
    jsonschema = pytest.importorskip("jsonschema")
    m.main(_argv(env, "--pr", "900"))
    schema = json.loads(env["schema"].read_text(encoding="utf-8"))
    doc = json.loads(env["ledger"].read_text(encoding="utf-8"))
    v = jsonschema.Draft202012Validator(schema)
    assert list(v.iter_errors(doc)) == []
    # the schema enforces Q9 (basis_kind required) and "[] when FORCED"
    bad = json.loads(json.dumps(doc))
    tagged = next(a for a in bad["anchors"] if "alignment" in a)
    del tagged["alignment"]["basis_kind"]
    assert list(v.iter_errors(bad))
    bad = json.loads(json.dumps(doc))
    forced = next(
        a for a in bad["anchors"] if a.get("alignment", {}).get("tag") == "FORCED"
    )
    forced["alignment"]["free_parameters"] = ["x"]
    assert list(v.iter_errors(bad))


def test_schema_selected_description_carries_the_ac3_sentence():
    schema = json.loads(m.SCHEMA.read_text(encoding="utf-8"))
    assert m.schema_carries_ac3(schema)


def test_second_run_refuses_already_applied_with_no_write(env):
    m.main(_argv(env, "--pr", "900"))
    after_first = env["ledger"].read_bytes()
    frags = sorted(env["changes"].glob("*.json"))
    with pytest.raises(SystemExit, match="already applied"):
        m.main(_argv(env, "--pr", "900"))
    assert env["ledger"].read_bytes() == after_first
    assert sorted(env["changes"].glob("*.json")) == frags


def test_refuses_to_overwrite_a_different_alignment(env):
    doc = json.loads(env["ledger"].read_text(encoding="utf-8"))
    target = _targets()[0]
    for a in doc["anchors"]:
        if a["id"] == target:
            a["alignment"] = {"tag": "UNDECIDED", "basis_kind": "unruled"}
    env["ledger"].write_text(
        json.dumps(doc, ensure_ascii=False, indent=2) + "\n", encoding="utf-8"
    )
    before = env["ledger"].read_bytes()
    with pytest.raises(SystemExit, match="refusing to overwrite"):
        m.main(_argv(env, "--pr", "900"))
    assert env["ledger"].read_bytes() == before
    assert not env["changes"].exists()


def test_refuses_when_the_schema_lacks_the_ac3_sentence(env):
    schema = json.loads(env["schema"].read_text(encoding="utf-8"))
    for br in schema["$defs"]["Alignment"]["properties"]["tag"]["oneOf"]:
        br["description"] = br["description"].replace(m.AC3_NOTE, "")
    env["schema"].write_text(json.dumps(schema), encoding="utf-8")
    before = env["ledger"].read_bytes()
    with pytest.raises(SystemExit, match="AC3"):
        m.main(_argv(env, "--pr", "900"))
    assert env["ledger"].read_bytes() == before


def test_refuses_when_the_proposal_text_changed(env):
    env["proposal"].write_text(
        env["proposal"].read_text(encoding="utf-8") + "\n", encoding="utf-8"
    )
    before = env["ledger"].read_bytes()
    with pytest.raises(SystemExit, match="sha256"):
        m.main(_argv(env, "--pr", "900"))
    assert env["ledger"].read_bytes() == before


def test_refuses_when_the_lister_disagrees_with_appendix_a(env):
    doc = json.loads(env["ledger"].read_text(encoding="utf-8"))
    app = m.parse_appendix_a(m.PROPOSAL.read_text(encoding="utf-8"))
    target = next(i for i in _targets() if app.get(i, {}).get("own") == "FORCED")
    for a in doc["anchors"]:
        if a["id"] == target:
            a["independent"] = False  # R-FIT would now fire: SELECTED
    env["ledger"].write_text(
        json.dumps(doc, ensure_ascii=False, indent=2) + "\n", encoding="utf-8"
    )
    before = env["ledger"].read_bytes()
    with pytest.raises(SystemExit, match="Appendix A says"):
        m.main(_argv(env, "--pr", "900"))
    assert env["ledger"].read_bytes() == before


def test_dry_run_writes_neither_ledger_nor_fragment(env):
    before = env["ledger"].read_bytes()
    m.main(_argv(env, "--dry-run"))
    assert env["ledger"].read_bytes() == before
    assert not env["changes"].exists()


def test_without_pr_refuses_before_writing(env):
    before = env["ledger"].read_bytes()
    with pytest.raises(SystemExit, match="--pr"):
        m.main(_argv(env))
    assert env["ledger"].read_bytes() == before
    assert not env["changes"].exists()


def test_committed_ledger_is_exactly_the_encoder_output(env):
    """Reproducibility: re-running the encoder on the pre-encoding ledger gives the
    committed ledger byte for byte. Run in CI (tenancy-xref-lint.yml), so a
    schema-consistent but wrong committed tag fails on every PR (PR #863 Red Team
    item 2, mutant MB)."""
    committed = m.LEDGER.read_text(encoding="utf-8")
    # Red Team nit (PR #863): FAIL, never skip, when the encoding is absent.
    assert '"alignment"' in committed, "committed ledger carries no alignment"
    doc = json.loads(committed)
    # Q6/Q8 (PR #863 issuecomment-7356630321): nothing derived is stored, and no
    # inputs[] record carries alignment.
    for a in doc["anchors"]:
        for k in ("alignment_effective", "free_choice_count"):
            assert k not in a, (a["id"], k)
            assert k not in a.get("alignment", {}), (a["id"], k)
    for inp in doc.get("inputs", []):
        assert "alignment" not in inp, inp.get("id")
    m.main(_argv(env, "--pr", "900"))
    assert env["ledger"].read_text(encoding="utf-8") == committed


def test_ruling_r3_r_thm_row_is_unruled_with_the_lister_text_kept(env):
    m.main(_argv(env, "--pr", "900"))
    after = json.loads(env["ledger"].read_text(encoding="utf-8"))
    al = next(
        a["alignment"]
        for a in after["anchors"]
        if a["id"] == "PRED-ckm-cp-phase-arctan-sqrt7"
    )
    assert al["tag"] == "UNDECIDED"
    assert al["basis_kind"] == "unruled"
    assert al["basis"].startswith("R-THM: ")
    assert "physical identification" in al["basis"]


def test_ruling_r5_addition_is_tagged_undecided_unruled(env):
    m.main(_argv(env, "--pr", "900"))
    after = json.loads(env["ledger"].read_text(encoding="utf-8"))
    a = next(x for x in after["anchors"] if x["id"] == "PRED-w-not-minus-1")
    al = a["alignment"]
    assert (al["tag"], al["basis_kind"], al["free_parameters"]) == (
        "UNDECIDED",
        "unruled",
        [],
    )
    assert al["convention"] is None
    assert al["basis"].startswith("default: ")
    assert len([x for x in after["anchors"] if "alignment" in x]) == 98


def test_an_addition_whose_lister_reading_changed_refuses(env):
    doc = json.loads(env["ledger"].read_text(encoding="utf-8"))
    for a in doc["anchors"]:
        if a["id"] == "PRED-w-not-minus-1":
            a["independent"] = False  # R-FIT would now fire: SELECTED
    env["ledger"].write_text(
        json.dumps(doc, ensure_ascii=False, indent=2) + "\n", encoding="utf-8"
    )
    before = env["ledger"].read_bytes()
    with pytest.raises(SystemExit, match="the ruling says"):
        m.main(_argv(env, "--pr", "900"))
    assert env["ledger"].read_bytes() == before


# --- fix round 2: Gemini t3 r1 + cth-implementor schema-axis ruling -------------


def _validator(env):
    jsonschema = pytest.importorskip("jsonschema")
    schema = json.loads(env["schema"].read_text(encoding="utf-8"))
    return jsonschema.Draft202012Validator(schema)


def _encoded(env):
    m.main(_argv(env, "--pr", "900"))
    return json.loads(env["ledger"].read_text(encoding="utf-8"))


def _first(doc, tag):
    return next(a for a in doc["anchors"] if a.get("alignment", {}).get("tag") == tag)


@pytest.mark.parametrize(
    "case",
    [
        "selected_empty_free_params",
        "forced_fitted_input",
        "undecided_fitted_input",
        "undecided_nonempty_free_params",
        "selected_external_datum",
        "missing_basis",
        "missing_free_parameters",
        "duplicate_free_param",
    ],
)
def test_schema_rejects_each_invalid_alignment(env, case):
    doc = _encoded(env)
    v = _validator(env)
    assert list(v.iter_errors(doc)) == []
    if case == "selected_empty_free_params":
        _first(doc, "SELECTED")["alignment"]["free_parameters"] = []
    elif case == "forced_fitted_input":
        _first(doc, "FORCED")["alignment"]["basis_kind"] = "fitted-input"
    elif case == "undecided_fitted_input":
        _first(doc, "UNDECIDED")["alignment"]["basis_kind"] = "fitted-input"
    elif case == "undecided_nonempty_free_params":
        _first(doc, "UNDECIDED")["alignment"]["free_parameters"] = ["x"]
    elif case == "selected_external_datum":
        _first(doc, "SELECTED")["alignment"]["basis_kind"] = "external-datum"
    elif case == "missing_basis":
        del _first(doc, "UNDECIDED")["alignment"]["basis"]
    elif case == "missing_free_parameters":
        del _first(doc, "UNDECIDED")["alignment"]["free_parameters"]
    elif case == "duplicate_free_param":
        al = _first(doc, "SELECTED")["alignment"]
        al["free_parameters"] = al["free_parameters"] + al["free_parameters"][:1]
    assert list(v.iter_errors(doc))


def test_convention_is_only_the_quoted_caveats(env):
    doc = _encoded(env)
    got = {
        a["id"]: a["alignment"]["convention"]
        for a in doc["anchors"]
        if a.get("alignment", {}).get("convention") is not None
    }
    assert got == {i: m.convention_of(i) for i in m.CONVENTION_CAVEATS}


def test_fit_zeta_names_its_two_imposed_targets(env):
    doc = _encoded(env)
    a = next(x for x in doc["anchors"] if x["id"] == "FIT-zeta-modulated-profile")
    assert a["alignment"]["tag"] == "SELECTED"
    assert a["alignment"]["free_parameters"] == [
        "imposed target f2/f0=3",
        "imposed target f4=0",
    ]


def _edit_ledger(env, aid, field, fn):
    doc = json.loads(env["ledger"].read_text(encoding="utf-8"))
    for a in doc["anchors"]:
        if a["id"] == aid:
            a[field] = fn(a[field])
    env["ledger"].write_text(
        json.dumps(doc, ensure_ascii=False, indent=2) + "\n", encoding="utf-8"
    )


@pytest.mark.parametrize("aid", sorted(m.CONVENTION_CAVEATS))
def test_caveat_drift_refuses_when_the_quote_is_gone(env, aid):
    field, quote, _c = m.CONVENTION_CAVEATS[aid]
    _edit_ledger(env, aid, field, lambda s: s.replace(quote, "rewritten"))
    before = env["ledger"].read_bytes()
    with pytest.raises(SystemExit, match="convention caveat quote"):
        m.main(_argv(env, "--pr", "900"))
    assert env["ledger"].read_bytes() == before


def test_imposed_target_drift_refuses_when_the_quote_is_gone(env):
    field, quote, _p = m.OWN_PARAMS_FROM_TEXT["FIT-zeta-modulated-profile"]
    _edit_ledger(
        env, "FIT-zeta-modulated-profile", field, lambda s: s.replace(quote, "x")
    )
    before = env["ledger"].read_bytes()
    with pytest.raises(SystemExit, match="imposed-target quote"):
        m.main(_argv(env, "--pr", "900"))
    assert env["ledger"].read_bytes() == before


# --- fix round 3: per-record rulings (PR #863 issuecomment-7356630321) ----------


def test_ruled_retag_pollack_is_selected_candidate_scan(env):
    doc = _encoded(env)
    a = next(x for x in doc["anchors"] if x["id"] == "REF-efimov-pollack-2009")
    al = a["alignment"]
    assert (al["tag"], al["basis_kind"]) == ("SELECTED", "candidate-scan")
    assert al["free_parameters"] == ["first of two reported ratios (22.5 vs 21.1)"]
    assert al["ruled_by"] == m.RULING_7356630321
    assert "measured_error is the statistical error of the first" in al["basis"]
    assert al["convention"] == m.convention_of("REF-efimov-pollack-2009")
    assert sum(1 for x in doc["anchors"] if x.get("alignment", {}).get("ruled_by")) == 1


def test_ruled_caveats_q27_and_hubble_stay_forced(env):
    doc = _encoded(env)
    by = {x["id"]: x["alignment"] for x in doc["anchors"] if "alignment" in x}
    for aid in ("Q27-TOV-limit-from-Fano", "MEAS-hubble-tension"):
        assert by[aid]["tag"] == "FORCED"
        assert by[aid]["basis_kind"] == "measurement-only"
        assert by[aid]["convention"] == m.convention_of(aid)


def test_ruled_retag_refuses_when_its_quote_is_gone(env):
    r = m.RULED_RETAGS["REF-efimov-pollack-2009"]
    _edit_ledger(
        env,
        "REF-efimov-pollack-2009",
        r["field"],
        lambda s: s.replace(r["quote"], "rewritten"),
    )
    before = env["ledger"].read_bytes()
    with pytest.raises(SystemExit, match="ruled-retag quote"):
        m.main(_argv(env, "--pr", "900"))
    assert env["ledger"].read_bytes() == before


def test_ruled_retag_refuses_when_the_reading_moved(env, monkeypatch):
    moved = dict(m.RULED_RETAGS["REF-efimov-pollack-2009"])
    moved["was"] = ("FORCED", "external-datum", "R-EXT")
    monkeypatch.setitem(m.RULED_RETAGS, "REF-efimov-pollack-2009", moved)
    before = env["ledger"].read_bytes()
    with pytest.raises(SystemExit, match="not what the ruling read"):
        m.main(_argv(env, "--pr", "900"))
    assert env["ledger"].read_bytes() == before
