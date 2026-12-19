"""Tests for scripts/encode_852_hessian_verification.py (QBP#852 writer-lane edit; notes only).

The encoder runs on a temp COPY of the real ledger with PROOF-hessian's new `notes` key stripped, so the
pre-edit state is re-created whatever the committed file says. The committed ledger is also
checked against the capture (the notes must equal build_notes(capture)).
"""

import copy
import json
import shutil
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import encode_852_hessian_verification as enc  # noqa: E402

CAP = json.loads(enc.CAPTURE.read_text())
TOOL = enc.TOOLCHAIN_FILE.read_text()
LAKE = enc.LAKEFILE.read_text()


def _anchor(data):
    return next(x for x in data["anchors"] if x["id"] == enc.ANCHOR)


@pytest.fixture()
def pristine(tmp_path, monkeypatch):
    path = tmp_path / "ledger.json"
    shutil.copy(enc.LEDGER, path)
    data = json.loads(path.read_text())
    a = _anchor(data)
    a.pop("notes", None)
    path.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n")
    monkeypatch.setattr(enc, "LEDGER", path)
    return path, data


def _run(monkeypatch):
    monkeypatch.setattr(sys, "argv", ["encode_852_hessian_verification.py"])
    enc.main()


def test_edit_adds_exactly_notes(pristine, monkeypatch):
    path, before = pristine
    _run(monkeypatch)
    after = json.loads(path.read_text())
    a, b = _anchor(after), _anchor(before)
    assert set(a) - set(b) == {"notes"}
    for k in b:  # #582 fingerprint: every pre-existing key byte-identical
        assert json.dumps(a[k], sort_keys=True) == json.dumps(b[k], sort_keys=True)
    assert a["provenance_kind"] == "internal-compute"
    assert "proof_state" not in a
    # no other anchor and no top-level key moved
    others = lambda d: [x for x in d["anchors"] if x["id"] != enc.ANCHOR]
    assert others(after) == others(before)
    assert {k: v for k, v in after.items() if k != "anchors"} == {
        k: v for k, v in before.items() if k != "anchors"
    }


def test_notes_carry_the_measured_closure_and_say_not_kernel_clean(
    pristine, monkeypatch
):
    path, _ = pristine
    _run(monkeypatch)
    a = _anchor(json.loads(path.read_text()))
    n = a["notes"]
    assert n == enc.build_notes(CAP)
    assert enc.NATIVE_AXIOM in n and "zero-sorry" in n and "NOT kernel-checked" in n
    assert "['" not in n  # Lean's unquoted list style
    assert CAP["libraries"]["mathlib"][:12] in n
    assert CAP["libraries"]["batteries"][:12] in n
    # the oppenheimer ruling (PR #879): the schema forbids an inline verification block here
    for forbidden in ("verification", "proof_state", "proof_language", "theorems"):
        assert forbidden not in a


def test_committed_ledger_matches_the_capture():
    a = _anchor(json.loads(enc.LEDGER.read_text()))
    assert a["notes"] == enc.build_notes(CAP)
    assert "verification" not in a and "proof_state" not in a
    assert a["lean_theorem"] == enc.THEOREM and a["sorry_count"] == 0
    assert a["provenance_kind"] == "internal-compute"


def test_committed_ledger_validates_against_the_schema():
    """The schema is the independent oracle (Red Team, PR #879)."""
    import jsonschema

    schema = json.loads((enc.ROOT / "docs/cth/inventory.schema.v0.3.json").read_text())
    doc = json.loads(enc.LEDGER.read_text())
    v = jsonschema.Draft202012Validator(schema)
    assert list(v.iter_errors(doc)) == []


def test_the_schema_would_reject_the_inline_verification_block():
    """Why the record is `notes`: re-introducing `verification` on PROOF-hessian is invalid,
    and it is the `allOf` kind rule that fires (not a missing sub-field)."""
    import jsonschema

    schema = json.loads((enc.ROOT / "docs/cth/inventory.schema.v0.3.json").read_text())
    doc = json.loads(enc.LEDGER.read_text())
    sibling = next(
        a
        for a in doc["anchors"]
        if a.get("provenance_kind") == "proof" and a.get("verification")
    )
    _anchor(doc)["verification"] = json.loads(json.dumps(sibling["verification"]))
    errs = list(jsonschema.Draft202012Validator(schema).iter_errors(doc))
    hits = [
        e
        for e in errs
        if "verification" in list(e.absolute_path) + list(e.path)
        or "verification" in e.message
        or "allOf" in list(e.absolute_schema_path)
    ]
    assert errs and hits, [e.message[:120] for e in errs]
    # and the SAME block is valid on the proof anchor it came from (the rule is the kind)
    ok = json.loads(enc.LEDGER.read_text())
    assert list(jsonschema.Draft202012Validator(schema).iter_errors(ok)) == []


def test_second_run_refuses(pristine, monkeypatch):
    _run(monkeypatch)
    with pytest.raises(SystemExit, match="already has notes"):
        _run(monkeypatch)


def test_refuses_if_kind_is_not_internal_compute(pristine, monkeypatch):
    path, data = pristine
    _anchor(data)["provenance_kind"] = "proof"
    path.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n")
    with pytest.raises(SystemExit, match="internal-compute"):
        _run(monkeypatch)


def _mut(**ch):
    cap = copy.deepcopy(CAP)
    for path, val in ch.items():
        cur = cap
        keys = path.split("__")
        for k in keys[:-1]:
            cur = cur[k]
        cur[keys[-1]] = val
    return cap


@pytest.mark.parametrize(
    "cap,tool,lake,msg",
    [
        (_mut(toolchain="leanprover/lean4:v4.30.0"), TOOL, LAKE, "toolchain"),
        (CAP, "leanprover/lean4:v4.30.0\n", LAKE, "toolchain"),
        (_mut(libraries__mathlib="0" * 40), TOOL, LAKE, "mathlib rev"),
        (CAP, TOOL, LAKE.replace(CAP["libraries"]["mathlib"], "0" * 40), "mathlib rev"),
        (
            _mut(theorems__hessian_traceSq_1152_universal__axioms=enc.STANDARD),
            TOOL,
            LAKE,
            "unexpected closure",
        ),
        (
            _mut(theorems__hessian_trace_128_universal__axioms=enc.STANDARD + ["x"]),
            TOOL,
            LAKE,
            "standard three",
        ),
        (_mut(raw=CAP["raw"] + ["sorryAx"]), TOOL, LAKE, "sorryAx"),
        (
            _mut(
                raw=[
                    l.replace("Quot.sound,", "Quot.sound, Extra.ax,")
                    for l in CAP["raw"]
                ]
            ),
            TOOL,
            LAKE,
            "raw output",
        ),
        (
            _mut(raw=[l.replace("native_decide.ax", "nd.ax") for l in CAP["raw"]]),
            TOOL,
            LAKE,
            "raw output",
        ),
    ],
)
def test_capture_mutants_are_refused(cap, tool, lake, msg):
    with pytest.raises(SystemExit, match=msg):
        enc.check_capture(cap, tool, lake)


def test_good_capture_passes():
    enc.check_capture(CAP, TOOL, LAKE)


def test_native_decide_still_in_the_proof_source():
    # if the proof is ever migrated to kernel `decide`, the kind must be re-ruled, not kept
    src = (
        enc.ROOT / "proofs/Sprint12-Inherited/SedenionHessianTraceSq.lean"
    ).read_text()
    assert enc.source_uses_native_decide(src)


@pytest.mark.parametrize(
    "src,want",
    [
        ("theorem t : p := by\n  native_decide\n", True),
        ("/- native_decide was here -/\ntheorem t : p := by\n  decide\n", False),
        ("-- native_decide\ntheorem t : p := by\n  decide\n", False),
        ("theorem t : p := by\n  decide -- not native_decide\n", False),
    ],
)
def test_native_decide_check_ignores_comments(src, want):
    assert enc.source_uses_native_decide(src) is want


def test_duplicate_print_axioms_line_is_refused():
    dup = list(CAP["raw"]) + [CAP["raw"][-1]]
    with pytest.raises(SystemExit, match="raw output has 2 lines"):
        enc.check_capture(_mut(raw=dup), TOOL, LAKE)


def test_bad_batteries_sha_is_refused():
    with pytest.raises(SystemExit, match="batteries"):
        enc.check_capture(_mut(libraries__batteries="main"), TOOL, LAKE)
