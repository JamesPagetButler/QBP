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
    keys = ["tag", "basis_kind", "free_parameters", "convention", "basis", "ruled_by"]
    tagged = [a for a in after["anchors"] if "alignment" in a]
    for a in tagged:
        al = a["alignment"]
        assert list(al) == keys
        assert al["tag"] == want[a["id"]][0]
        assert al["basis_kind"] in m.BASIS_KINDS
        assert al["ruled_by"] == m.RULED_BY.get(a["id"])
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


def test_ruling_r5_addition_is_selected_calibrated_input_fix4(env):
    """R5 put PRED-w-not-minus-1 in scope; fix round 4 (PR #863
    issuecomment-7388468463) reads it SELECTED from its own `notes`."""
    m.main(_argv(env, "--pr", "900"))
    after = json.loads(env["ledger"].read_text(encoding="utf-8"))
    a = next(x for x in after["anchors"] if x["id"] == "PRED-w-not-minus-1")
    al = a["alignment"]
    assert (al["tag"], al["basis_kind"], al["free_parameters"]) == (
        "SELECTED",
        "calibrated-input",
        ["z_t = 0.7 (calibrated input)", "(A+B)^2 = Omega_DE (calibrated input)"],
    )
    assert al["convention"] is None
    assert al["ruled_by"] is None
    assert al["basis"] == (
        "R-OVR: record `notes`: “z_t and (A+B)^2 = Omega_DE were set from the same "
        "data families this fit uses”"
    )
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
    # QBP#872: the tag is the lister's own R-OVR reading of the record, so ruled_by
    # is null (schema: "moved the tag off the lister's reading"); the ruling stays
    # cited in the lister's OVERRIDES entry.
    assert al["ruled_by"] is None
    # QBP#872 item 3: the lister's own R-OVR reading, not an encoder exception
    assert al["basis"] == (
        "R-OVR: record `notes`: “measured_error is the statistical error of the first”"
    )
    assert al["convention"] == m.convention_of("REF-efimov-pollack-2009")
    assert not any(x.get("alignment", {}).get("ruled_by") for x in doc["anchors"])


def test_ruled_caveats_q27_and_hubble_stay_forced(env):
    doc = _encoded(env)
    by = {x["id"]: x["alignment"] for x in doc["anchors"] if "alignment" in x}
    for aid in ("Q27-TOV-limit-from-Fano", "MEAS-hubble-tension"):
        assert by[aid]["tag"] == "FORCED"
        assert by[aid]["basis_kind"] == "measurement-only"
        assert by[aid]["convention"] == m.convention_of(aid)


def test_pollack_quote_drift_refuses_via_the_lister(env):
    """QBP#872 item 3: the Pollack quote is checked by the lister's OVERRIDES now."""
    quote = m.lna.OVERRIDES["REF-efimov-pollack-2009"][2]
    _edit_ledger(
        env, "REF-efimov-pollack-2009", "notes", lambda s: s.replace(quote, "rewritten")
    )
    before = env["ledger"].read_bytes()
    with pytest.raises(ValueError, match="OVERRIDES drifted"):
        m.main(_argv(env, "--pr", "900"))
    assert env["ledger"].read_bytes() == before


def test_no_appendix_a_exception_is_left_qbp872_item3(env, monkeypatch):
    """The encoder no longer excuses any Appendix A disagreement: a lister that
    read Pollack as FORCED again (the pre-#872 OVERRIDES row) refuses."""
    assert not hasattr(m, "RULED_RETAGS")
    monkeypatch.setitem(
        m.lna.OVERRIDES,
        "REF-efimov-pollack-2009",
        (
            "FORCED",
            "notes",
            "Universal prediction from zero-range three-body theory",
            None,
            "external-theorem",
        ),
    )
    before = env["ledger"].read_bytes()
    with pytest.raises(SystemExit, match="Appendix A says"):
        m.main(_argv(env, "--pr", "900"))
    assert env["ledger"].read_bytes() == before


def test_appendix_a_pin_is_the_v031_text_qbp872():
    import hashlib

    text = m.PROPOSAL.read_text(encoding="utf-8")
    assert hashlib.sha256(text.encode("utf-8")).hexdigest() == m.PROPOSAL_SHA256
    src = (m.ROOT / m.ENCODER).read_text(encoding="utf-8")
    pin_block = src[: src.index("PROPOSAL_SHA256 =")]
    # the old pin and the bump's reason stay recorded next to the pin
    assert (
        "84ffc41ad89d95e25532b88e14ff3c94085076b881005b426a0c463f7f6c56a1" in pin_block
    )
    assert "QBP#872" in pin_block
    app = m.parse_appendix_a(text)
    assert (
        app["REF-efimov-pollack-2009"]["own"],
        app["REF-efimov-pollack-2009"]["basis"],
    ) == (
        "SELECTED",
        "candidate-scan",
    )


def test_committed_free_parameter_strings_are_one_set_qbp872_item2():
    doc = json.loads(m.LEDGER.read_text(encoding="utf-8"))
    got = {
        p
        for a in doc["anchors"]
        if "alignment" in a
        for p in a["alignment"]["free_parameters"]
    }
    assert got == {
        "(A+B)^2 = Omega_DE (calibrated input)",
        "redshift exponent n = 4/3 (dim(ℍ)/dim(Im ℍ) ratio, selected to match DESI)",
        "threshold-correction magnitude ε (one-parameter fit; δ ∝ multiplicity map chosen as best of 12 models, analysis/570-constants-target/README.md)",
        "F_max (BTFR best-fit)",
        "INST-TcJ-ratio",
        "INST-f0",
        "INST-theta",
        "algebraic-expression choice (closest of candidates)",
        "algebraic-ratio choice (closest of candidates)",
        "first of two reported ratios (22.5 vs 21.1)",
        "imposed target f2/f0=3",
        "imposed target f4=0",
        "quark-triplet choice (scan of 20)",
        "z_t = 0.7 (calibrated input)",
    }


def test_committed_r_meas_basis_says_no_predicted_number_qbp872_item1():
    doc = json.loads(m.LEDGER.read_text(encoding="utf-8"))
    meas = [
        a
        for a in doc["anchors"]
        if a.get("alignment", {}).get("basis", "").startswith("R-MEAS")
    ]
    assert len(meas) == 5
    for a in meas:
        assert "no predicted-side field" not in a["alignment"]["basis"]
        assert "no predicted number" in a["alignment"]["basis"]
        # Gemini t3 (PR #863): R-MEAS tests neither provenance_kind nor the chain
        assert "external measurement only" not in a["alignment"]["basis"]
        assert "a measured value with no predicted number" in a["alignment"]["basis"]
        assert a.get("prediction_chain")  # why "external" overclaimed


# --- --reencode (QBP#872): text only, never a tag ------------------------------

R_EXT_IDS = sorted(
    [
        "EXT-dm-null-detection",
        "OBS-rotation-anomaly",
        "OBS-lensing-anomaly",
        "OBS-bullet-offset",
        "OBS-cmb-potential-depth",
        "OBS-a0-threshold",
        "OBS-cbelsa-eta-prime-potential",
        "REF-chiral-condensate-nuclear-density",
        "OBS-nist-big-G-2026",
    ]
)


def _old_text(doc):
    """The pre-#872 stored text on an encoded ledger."""
    for a in doc["anchors"]:
        al = a.get("alignment")
        if not al:
            continue
        if al["basis"].startswith("R-MEAS: "):
            al["basis"] = (
                "R-MEAS: record carries `measured_value` and no predicted-side field — "
                "external measurement only; nothing QBP-side to be forced or selected"
            )
        if a["id"] == "OBS-alpha-invsqrt3":
            al["free_parameters"] = ["algebraic-ratio choice (closest of scanned)"]
        if al["basis"].startswith("R-EXT: "):
            al["basis"] = al["basis"].replace(
                al["basis"][al["basis"].index(", no predicted number") :],
                ", no predicted-side field — external datum; no QBP number in the record",
            )
        if a["id"] == "REF-efimov-pollack-2009":
            al["basis"] = (
                "RULED: record `notes`: “measured_error is the statistical error of the first”"
            )
            al["ruled_by"] = m.RULING_7356630321


def _write(env, doc):
    env["ledger"].write_text(canonical_dump(doc), encoding="utf-8")


def test_reencode_rewrites_only_text_and_reproduces_the_encoding(env):
    doc = _encoded(env)
    want = env["ledger"].read_text(encoding="utf-8")
    _old_text(doc)
    _write(env, doc)
    before = json.loads(env["ledger"].read_text(encoding="utf-8"))
    frags = sorted(env["changes"].glob("*.json"))
    m.main(_argv(env, "--pr", "900", "--reencode"))
    after = json.loads(env["ledger"].read_text(encoding="utf-8"))
    assert env["ledger"].read_text(encoding="utf-8") == want
    b = {a["id"]: a.get("alignment") for a in before["anchors"]}
    a_ = {a["id"]: a.get("alignment") for a in after["anchors"]}
    changed = sorted(i for i in a_ if a_[i] != b[i])
    assert changed == sorted(
        [
            "MEAS-hubble-tension",
            "OBS-alpha-dipole",
            "OBS-alpha-invsqrt3",
            "OBS-jet-efficiency-10pct",
            "PARTIAL-qgp",
            "Q27-TOV-limit-from-Fano",
            "REF-efimov-pollack-2009",
        ]
        + R_EXT_IDS
    )
    for i in a_:
        if a_[i] is not None:
            for k in ("tag", "basis_kind", "convention"):
                assert a_[i][k] == b[i][k], (i, k)
    # ruled_by moves on exactly one record, from the ruling's URL to null
    moved = sorted(i for i in a_ if a_[i] and a_[i]["ruled_by"] != b[i]["ruled_by"])
    assert moved == ["REF-efimov-pollack-2009"]
    assert b[moved[0]]["ruled_by"] == m.RULING_7356630321
    assert a_[moved[0]]["ruled_by"] is None
    # one PR, one fragment (QBP#817): --reencode adds none
    assert sorted(env["changes"].glob("*.json")) == frags
    with pytest.raises(SystemExit, match="already applied"):
        m.main(_argv(env, "--pr", "900", "--reencode"))


def test_reencode_refuses_to_change_a_stored_tag(env):
    doc = _encoded(env)
    _old_text(doc)
    for a in doc["anchors"]:
        if a["id"] == "OBS-cbt-koide":
            a["alignment"]["tag"] = "UNDECIDED"
    _write(env, doc)
    before = env["ledger"].read_bytes()
    with pytest.raises(SystemExit, match=r"would change \['tag'\]"):
        m.main(_argv(env, "--pr", "900", "--reencode"))
    assert env["ledger"].read_bytes() == before


def test_reencode_refuses_ruled_by_to_null_on_any_other_record(env):
    doc = _encoded(env)
    for a in doc["anchors"]:
        if a["id"] == "OBS-cbt-koide":
            a["alignment"]["ruled_by"] = m.RULING_7356630321
    _write(env, doc)
    before = env["ledger"].read_bytes()
    with pytest.raises(SystemExit, match=r"would change \['ruled_by'\]"):
        m.main(_argv(env, "--pr", "900", "--reencode"))
    assert env["ledger"].read_bytes() == before


def test_no_ruled_by_where_the_tag_is_the_listers_reading_qbp872(env):
    """Schema `ruled_by`: the URL of a ruling that moved the tag OFF the lister's
    reading. A record whose stored tag equals the lister's reading carries null."""
    for doc in (json.loads(m.LEDGER.read_text(encoding="utf-8")), _encoded(env)):
        reading = {r["id"]: r["tag"] for r in m.lna.classify_all(doc)}
        for a in doc["anchors"]:
            al = a.get("alignment")
            if al and al["tag"] == reading[a["id"]]:
                assert al["ruled_by"] is None, a["id"]
            # Red Team delta r2 (b): an R-OVR basis is a record read; never ruled_by
            if al and al["basis"].startswith("R-OVR: "):
                assert al["ruled_by"] is None, a["id"]


def test_pollack_override_keeps_the_ruling_citation_qbp872():
    import inspect

    src = inspect.getsource(m.lna)
    i = src.index('"REF-efimov-pollack-2009": (')
    assert "issuecomment-7356630321" in src[i - 600 : i]


def test_committed_r_ext_basis_says_no_predicted_number_qbp872():
    doc = json.loads(m.LEDGER.read_text(encoding="utf-8"))
    ext = [
        a
        for a in doc["anchors"]
        if a.get("alignment", {}).get("basis", "").startswith("R-EXT")
    ]
    assert sorted(a["id"] for a in ext) == R_EXT_IDS
    for a in ext:
        assert "predicted_unit" in a  # why the old wording overclaimed
        assert a["prediction_chain"] == []
        assert "no predicted-side field" not in a["alignment"]["basis"]
        assert "no predicted number" in a["alignment"]["basis"]


def test_reencode_refuses_without_a_stored_alignment(env):
    before = env["ledger"].read_bytes()
    with pytest.raises(SystemExit, match="needs a stored alignment"):
        m.main(_argv(env, "--pr", "900", "--reencode"))
    assert env["ledger"].read_bytes() == before


# --- fix round 4 (PR #863 Red Team r3 check 6; rulings issuecomment-7388468463) --

FIX4_SELECTED = {
    # id: (field, verbatim quote, basis_kind)
    "OBS-desi-4thirds": (
        "description",
        "4/3 was selected because it matches DESI, not predicted in advance",
        "candidate-scan",
    ),
    "MEAS-mult-threshold": (
        "description",
        "One-parameter fit chi2=0.006, all other models chi2>7",
        "fitted-input",
    ),
    "PRED-w-not-minus-1": (
        "notes",
        "z_t and (A+B)^2 = Omega_DE were set from the same data families this fit uses",
        "calibrated-input",
    ),
}


def _committed():
    return json.loads(m.LEDGER.read_text(encoding="utf-8"))


def test_committed_basis_never_claims_no_kernel_theorem_or_no_fit_fix4():
    """(1) No stored basis asserts what no rule tests (Red Team r3 check 6)."""
    doc = _committed()
    tagged = [a for a in doc["anchors"] if "alignment" in a]
    assert len(tagged) == 98
    for a in tagged:
        b = a["alignment"]["basis"]
        # the new text says the rule "reads ... no kernel theorem"; the overclaim was
        # asserting there is none for the number
        assert "no kernel theorem for the number" not in b, a["id"]
        assert "no fit, scan or calibration" not in b, a["id"]
    dflt = [a for a in tagged if a["alignment"]["basis"].startswith("default: ")]
    assert len(dflt) == 55
    for a in dflt:
        assert a["alignment"]["basis"].startswith(
            "default: no R-FIT / R-OVR / R-FREE / R-EXT / R-MEAS / R-THM rule fired; "
            "this rule inspects no record text and no theorem metadata"
        ), a["id"]


def test_committed_verified_theorem_is_never_default_fix4():
    """(2) A record with a verified kernel theorem (sorry 0) is never `default`."""
    doc = _committed()
    thm = [
        a
        for a in doc["anchors"]
        if "alignment" in a
        and a.get("lean_theorem")
        and a.get("sorry_count") == 0
        and (a.get("verification") or {}).get("result") == "verified"
    ]
    assert {a["id"] for a in thm} >= {
        "PRED-a0-redshift-linear",
        "PRED-btfr-mass-correction",
        "PRED-ckm-cp-phase-arctan-sqrt7",
    }
    for a in thm:
        assert not a["alignment"]["basis"].startswith("default: "), a["id"]
    for aid in ("PRED-a0-redshift-linear", "PRED-btfr-mass-correction"):
        al = next(x["alignment"] for x in thm if x["id"] == aid)
        assert al["basis"].startswith("R-THM: "), aid
        assert (al["tag"], al["basis_kind"]) == ("UNDECIDED", "unruled"), aid


def test_committed_fix4_records_are_selected_on_their_own_quote():
    """(3) The three ruled records are SELECTED, the quote verbatim in the field."""
    by = {a["id"]: a for a in _committed()["anchors"]}
    for aid, (field, quote, kind) in FIX4_SELECTED.items():
        a = by[aid]
        al = a["alignment"]
        assert quote in a[field], aid
        assert (al["tag"], al["basis_kind"]) == ("SELECTED", kind), aid
        assert al["basis"] == f"R-OVR: record `{field}`: “{quote}”", aid
        assert al["free_parameters"], aid
        assert al["ruled_by"] is None, aid
    counts = {}
    for a in by.values():
        if "alignment" in a:
            t = a["alignment"]["tag"]
            counts[t] = counts.get(t, 0) + 1
    assert counts == {"FORCED": 21, "SELECTED": 19, "UNDECIDED": 58}


def test_reencode_still_refuses_the_fix4_tag_changes(env):
    """The three tag changes came by the normal path from the pre-encoding ledger;
    --reencode stays text-only and refuses them (REENCODABLE_KEYS unwidened)."""
    doc = _encoded(env)
    for a in doc["anchors"]:
        if a["id"] in FIX4_SELECTED:
            a["alignment"].update(
                tag="UNDECIDED", basis_kind="unruled", free_parameters=[]
            )
    _write(env, doc)
    before = env["ledger"].read_bytes()
    with pytest.raises(SystemExit, match=r"would change \['basis_kind', 'tag'\]"):
        m.main(_argv(env, "--pr", "900", "--reencode"))
    assert env["ledger"].read_bytes() == before
    assert m.REENCODABLE_KEYS == frozenset({"basis", "free_parameters"})


def test_committed_selected_free_parameters_are_named_fix4c():
    """Red Team r4 nit 3 (PR #863): a SELECTED record names what was selected;
    no committed free-parameter string is a placeholder."""
    doc = _committed()
    sel = [a for a in doc["anchors"] if a.get("alignment", {}).get("tag") == "SELECTED"]
    assert len(sel) == 19
    for a in sel:
        for p in a["alignment"]["free_parameters"]:
            assert "unnamed" not in p.lower(), (a["id"], p)
    mt = next(a for a in sel if a["id"] == "MEAS-mult-threshold")["alignment"]
    assert mt["free_parameters"] == [
        "threshold-correction magnitude ε (one-parameter fit; δ ∝ multiplicity map "
        "chosen as best of 12 models, analysis/570-constants-target/README.md)"
    ]
    assert mt["basis_kind"] == "fitted-input"
