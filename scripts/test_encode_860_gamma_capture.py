"""Tests for scripts/encode_860_gamma_capture.py (QBP#860 writer-lane edit).

The encoder runs on a temp COPY of the real ledger whose anchor is first put back into its
PRE-edit state (the v4.30.0 verification block and the old description wording), whatever the
committed file says; the committed ledger is also checked against the capture directly.
"""

import copy
import json
import shutil
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import encode_860_gamma_capture as enc  # noqa: E402

CAP = json.loads(enc.CAPTURE.read_text())
TOOL = enc.TOOLCHAIN_FILE.read_text()
LAKE = enc.LAKEFILE.read_text()
SRC = enc.PROOF.read_text(encoding="utf-8")

# the pre-edit verification header (QBP#851's state on master): historical facts
OLD_TOOLCHAIN = "leanprover/lean4:v4.30.0"
OLD_LIBS = {
    "mathlib": {
        "ref": "c5ea00351c28e24afc9f0f84379aa41082b1188f",
        "sha": "c5ea00351c28e24afc9f0f84379aa41082b1188f",
    },
    "batteries": {
        "ref": "main",
        "sha": "32dc18cde3684679f3c003de608743b57498c56f",
    },
}
OLD_VERIFIED_AT = "2026-10-29T00:00:00Z"
OLD_CLAUSE = " QBP#851 update: the 5 constants captured at 43ae30a were gamma_mul, gamma_fixes_hosted, gamma_id_iff, gamma_bijective and the def gammaAut; the witnesses are now the 4 theorems plus gamma_add and gamma_smul (6). gamma_add / gamma_smul were NOT separately captured: their axiom closures are DERIVED as subsets of gammaAut's captured closure, because gammaAut's body (OctonionAutBranching.lean l.687-693 at 43ae30a, l.683-689 at master 574d999; the block is byte-identical at both) references both. Theory ruling: qbp-oppenheimer."


def _anchor(data):
    return next(x for x in data["anchors"] if x["id"] == enc.ANCHOR)


def _undo(a):
    """Put the anchor back into its pre-edit state (idempotent on an unedited ledger)."""
    v = a["verification"]
    if "QBP#860 CAPTURE" in v["verifier"]:
        v["verifier"] = v["verifier"].split(" QBP#860 CAPTURE", 1)[0] + OLD_CLAUSE
    v["toolchain"], v["libraries"], v["verified_at"] = (
        OLD_TOOLCHAIN,
        copy.deepcopy(OLD_LIBS),
        OLD_VERIFIED_AT,
    )
    a["description"] = a["description"].replace(enc.DESC_NEW, enc.DESC_OLD)


@pytest.fixture()
def pristine(tmp_path, monkeypatch):
    path = tmp_path / "ledger.json"
    shutil.copy(enc.LEDGER, path)
    data = json.loads(path.read_text())
    _undo(_anchor(data))
    path.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n")
    monkeypatch.setattr(enc, "LEDGER", path)
    return path, data


def _run(monkeypatch):
    monkeypatch.setattr(sys, "argv", ["encode_860_gamma_capture.py"])
    enc.main()


def test_edit_changes_only_verification_and_description(pristine, monkeypatch):
    path, before = pristine
    _run(monkeypatch)
    after = json.loads(path.read_text())
    a, b = _anchor(after), _anchor(before)
    assert set(a) == set(b)
    for k in b:
        if k not in ("verification", "description"):
            assert json.dumps(a[k], sort_keys=True) == json.dumps(
                b[k], sort_keys=True
            ), k
    others = lambda d: [x for x in d["anchors"] if x["id"] != enc.ANCHOR]
    assert others(after) == others(before)
    assert {k: v for k, v in after.items() if k != "anchors"} == {
        k: v for k, v in before.items() if k != "anchors"
    }
    va, vb = a["verification"], b["verification"]
    assert va["axiom_closure"] == vb["axiom_closure"] == enc.STANDARD
    assert va["witnesses"] == vb["witnesses"]  # the six, unchanged
    assert va["result"] == vb["result"] == "verified"


def test_verification_block_states_the_build_truthfully(pristine, monkeypatch):
    path, _ = pristine
    _run(monkeypatch)
    v = _anchor(json.loads(path.read_text()))["verification"]
    assert v["toolchain"] == CAP["toolchain"] == TOOL.strip()
    assert v["libraries"]["mathlib"]["sha"] == CAP["libraries"]["mathlib"]
    assert v["libraries"]["batteries"]["sha"] == CAP["libraries"]["batteries"]
    assert v["verified_at"] == CAP["ci"]["started_at"]
    assert enc.build_verifier_clause(CAP) in v["verifier"]
    assert (
        str(CAP["ci"]["run"]) in v["verifier"]
        and str(CAP["ci"]["job"]) in v["verifier"]
    )
    # the capture REPLACES the derived wording: no trace of it is left in the active string
    assert (
        "DERIVED" not in v["verifier"]
        and "NOT separately captured" not in v["verifier"]
    )
    assert "gamma_add and gamma_smul had no direct capture before" in v["verifier"]
    assert v["verifier"].endswith("ruled under QBP#851 by qbp-oppenheimer.")
    assert v["verifier"].startswith("QBP#755 AC4 (qbp-implementor writer lane)")


def test_description_names_the_linearity_witnesses(pristine, monkeypatch):
    path, _ = pristine
    _run(monkeypatch)
    d = _anchor(json.loads(path.read_text()))["description"]
    assert enc.DESC_NEW in d and "`gamma_add`, `gamma_smul`" in d


def test_committed_ledger_matches_the_capture():
    a = _anchor(json.loads(enc.LEDGER.read_text()))
    v = a["verification"]
    assert v["toolchain"] == CAP["toolchain"]
    assert v["libraries"]["mathlib"]["sha"] == CAP["libraries"]["mathlib"]
    assert v["verified_at"] == CAP["ci"]["started_at"]
    assert enc.build_verifier_clause(CAP) in v["verifier"]
    assert enc.DESC_NEW in a["description"]
    names = [w.removeprefix(enc.NS) for w in v["witnesses"]]
    assert sorted(names) == sorted(enc.SIX)
    for n in names:  # every witness has a captured, standard closure
        assert CAP["theorems"][n] == enc.STANDARD, n


def test_committed_ledger_validates_against_the_schema():
    import jsonschema

    schema = json.loads((enc.ROOT / "docs/cth/inventory.schema.v0.3.json").read_text())
    doc = json.loads(enc.LEDGER.read_text())
    assert list(jsonschema.Draft202012Validator(schema).iter_errors(doc)) == []


def test_second_run_refuses(pristine, monkeypatch):
    _run(monkeypatch)
    with pytest.raises(SystemExit, match="already applied|exactly once"):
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


def _raw_with(old, new):
    return [line.replace(old, new) for line in CAP["raw"]]


@pytest.mark.parametrize(
    "cap,tool,lake,src,msg",
    [
        (_mut(toolchain="leanprover/lean4:v4.30.0"), TOOL, LAKE, SRC, "toolchain"),
        (CAP, "leanprover/lean4:v4.30.0\n", LAKE, SRC, "toolchain"),
        (_mut(libraries__mathlib="0" * 40), TOOL, LAKE, SRC, "mathlib rev"),
        (_mut(libraries__batteries="main"), TOOL, LAKE, SRC, "batteries"),
        (_mut(ci__head_sha="cfdf8ba"), TOOL, LAKE, SRC, "head sha"),
        (
            _mut(theorems__gamma_add=["propext", "Lean.ofReduceBool"]),
            TOOL,
            LAKE,
            SRC,
            "recorded closure",
        ),
        (
            _mut(
                theorems__gamma_add=[
                    "propext",
                    "Classical.choice",
                    "Quot.sound",
                    "X.ax",
                ],
                raw=_raw_with(
                    "'QBP.Foundations.OctonionAutBranching.gamma_add' depends on axioms: [propext, Classical.choice, Quot.sound]",
                    "'QBP.Foundations.OctonionAutBranching.gamma_add' depends on axioms: [propext, Classical.choice, Quot.sound, X.ax]",
                ),
            ),
            TOOL,
            LAKE,
            SRC,
            "REPORT IT",
        ),
        (_mut(raw=CAP["raw"][:-1]), TOOL, LAKE, SRC, "raw output has 0 lines"),
        (_mut(raw=CAP["raw"] + [CAP["raw"][0]]), TOOL, LAKE, SRC, "raw output has 2"),
        (_mut(raw=CAP["raw"] + ["sorryAx"]), TOOL, LAKE, SRC, "sorryAx"),
        (
            CAP,
            TOOL,
            LAKE,
            SRC.replace("#print axioms gamma_smul\n", ""),
            "no `#print axioms gamma_smul`",
        ),
    ],
)
def test_capture_mutants_are_refused(cap, tool, lake, src, msg):
    with pytest.raises(SystemExit, match=msg):
        enc.check_capture(cap, tool, lake, src)


def test_a_missing_witness_is_refused():
    theorems = {k: v for k, v in CAP["theorems"].items() if k != "gamma_smul"}
    with pytest.raises(SystemExit, match="capture covers"):
        enc.check_capture(_mut(theorems=theorems), TOOL, LAKE, SRC)


def test_good_capture_passes():
    enc.check_capture(CAP, TOOL, LAKE, SRC)


def test_the_proof_file_change_is_print_only():
    """The two lines this PR adds to the Lean file are #print axioms lines and nothing else."""
    import subprocess

    out = subprocess.run(
        [
            "git",
            "-C",
            str(enc.ROOT),
            "diff",
            "-U0",
            "origin/master...HEAD",
            "--",
            str(enc.PROOF),
        ],
        capture_output=True,
        text=True,
    )
    if out.returncode or not out.stdout.strip():
        pytest.skip("no origin/master diff available in this checkout")
    added = [
        l[1:]
        for l in out.stdout.splitlines()
        if l.startswith("+") and not l.startswith("+++")
    ]
    removed = [
        l
        for l in out.stdout.splitlines()
        if l.startswith("-") and not l.startswith("---")
    ]
    assert not removed
    assert all(l.startswith("#print axioms ") for l in added), added


def test_a_commented_out_print_line_is_not_a_print_line():
    commented = SRC.replace(
        "#print axioms gamma_smul\n", "-- #print axioms gamma_smul\n"
    )
    assert commented != SRC
    with pytest.raises(SystemExit, match="no `#print axioms gamma_smul`"):
        enc.check_capture(CAP, TOOL, LAKE, commented)


def _edit_anchor(path, fn):
    data = json.loads(path.read_text())
    fn(_anchor(data))
    path.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n")


def test_main_refuses_a_nonstandard_anchor_closure(pristine, monkeypatch):
    path, _ = pristine
    _edit_anchor(
        path, lambda a: a["verification"].__setitem__("axiom_closure", ["propext"])
    )
    with pytest.raises(SystemExit, match="axiom_closure is not the standard three"):
        _run(monkeypatch)


def test_main_refuses_a_witness_set_that_is_not_the_six(pristine, monkeypatch):
    path, _ = pristine
    _edit_anchor(path, lambda a: a["verification"]["witnesses"].pop())
    with pytest.raises(SystemExit, match="witnesses are not the six"):
        _run(monkeypatch)


def test_main_refuses_when_the_description_wording_moved(pristine, monkeypatch):
    path, _ = pristine
    _edit_anchor(
        path,
        lambda a: a.__setitem__(
            "description", a["description"].replace(enc.DESC_OLD, "x")
        ),
    )
    with pytest.raises(SystemExit, match="description does not contain"):
        _run(monkeypatch)


def test_main_refuses_to_cut_a_verifier_whose_tail_is_not_the_851_clause(
    pristine, monkeypatch
):
    path, _ = pristine
    _edit_anchor(
        path,
        lambda a: a["verification"].__setitem__(
            "verifier", a["verification"]["verifier"] + " Extra."
        ),
    )
    with pytest.raises(SystemExit, match="not the tail of the verifier"):
        _run(monkeypatch)
