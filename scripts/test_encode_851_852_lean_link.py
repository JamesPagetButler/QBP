"""Tests for scripts/encode_851_852_lean_link.py (QBP#851 writer-lane edit).

Run the encoder on a temp COPY of the real ledger, never the committed one. The "pristine"
fixture re-creates the PRE-edit state (the def listed as a witness, no gamma_add/gamma_smul,
the old `name`, no notes/verifier clause) whatever the committed file currently says.
"""

import copy
import json
import shutil
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import encode_851_852_lean_link as enc  # noqa: E402

REAL_LEDGER = enc.LEDGER
NS = enc.NS
SIX = {NS + n for n in enc.CAPTURED + enc.DERIVED}


def _anchor(data: dict) -> dict:
    return next(x for x in data["anchors"] if x["id"] == enc.ANCHOR)


def _write(path: Path, data: dict) -> None:
    path.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n")


@pytest.fixture(autouse=True)
def pin_to_current_block(monkeypatch):
    """CI may not have the capture commit fetched; by default pin to the current block (the
    pin-specific tests below override this)."""
    monkeypatch.setattr(
        enc, "_git_pinned_block", lambda: enc.gamma_aut_block(enc.PROOF.read_text())
    )


@pytest.fixture()
def pristine(tmp_path, monkeypatch):
    path = tmp_path / "ledger.json"
    shutil.copy(REAL_LEDGER, path)
    data = json.loads(path.read_text())
    a = _anchor(data)
    if (
        NS + enc.DEF not in a["lean_companion_theorems"]
    ):  # committed file already edited
        a["lean_companion_theorems"] = [
            c
            for c in a["lean_companion_theorems"]
            if c.split(".")[-1] not in enc.DERIVED
        ] + [NS + enc.DEF]
        a["theorems"] = [t for t in a["theorems"] if t["name"] not in enc.DERIVED] + [
            {"name": enc.DEF, "status": "verified"}
        ]
        a["verification"]["witnesses"] = [
            w
            for w in a["verification"]["witnesses"]
            if w.split(".")[-1] not in enc.DERIVED
        ] + [NS + enc.DEF]
        a["name"] = a["name"].replace(enc.NAME_NEW, enc.NAME_OLD)
        a["notes"] = a["notes"].replace(" " + enc.NOTES_CLAUSE, "")
        a["verification"]["verifier"] = a["verification"]["verifier"].replace(
            enc.VERIFIER_CLAUSE, ""
        )
        _write(path, data)
    monkeypatch.setattr(enc, "LEDGER", path)
    return path


def _run(*argv):
    sys.argv = ["encode_851_852_lean_link.py", *argv]
    enc.main()


def test_edit_drops_def_adds_linearity_and_keeps_the_rest(pristine):
    before = json.loads(pristine.read_text())
    _run()
    after = json.loads(pristine.read_text())
    a, b = _anchor(after), _anchor(before)

    assert a["provenance_kind"] == "proof"  # ruling: kind unchanged
    assert NS + enc.DEF not in a["lean_companion_theorems"]
    assert enc.DEF not in [t["name"] for t in a["theorems"]]
    assert NS + enc.DEF not in a["verification"]["witnesses"]
    # §I4 (qbp-oppenheimer): the witnesses must still carry "automorphism" = multiplicative +
    # linear + bijective, so the closure can't shrink silently again
    wit = set(a["verification"]["witnesses"])
    assert wit >= {
        NS + n for n in ("gamma_mul", "gamma_add", "gamma_smul", "gamma_bijective")
    }
    assert wit == SIX and len(a["verification"]["witnesses"]) == 6
    assert {a["lean_theorem"], *a["lean_companion_theorems"]} == SIX
    assert sorted(t["name"] for t in a["theorems"]) == sorted(
        n.removeprefix(NS) for n in SIX
    )
    assert all(t["status"] == "verified" for t in a["theorems"])
    # name no longer lists the def as kernel-proven; the def is mentioned as the packaging
    assert enc.NAME_OLD not in a["name"] and enc.NAME_NEW in a["name"]
    assert enc.NOTES_CLAUSE in a["notes"] and a["notes"].startswith(b["notes"])
    assert a["verification"]["verifier"].endswith(enc.VERIFIER_CLAUSE)
    assert "DERIVED" in a["verification"]["verifier"]

    # exactly these keys changed on the anchor, and exactly these inside `verification`
    edited = {"name", "notes", "lean_companion_theorems", "theorems", "verification"}
    assert {k: v for k, v in a.items() if k not in edited} == {
        k: v for k, v in b.items() if k not in edited
    }
    assert a["description"] == b["description"]
    ver_edited = {"witnesses", "verifier"}
    assert {k: v for k, v in a["verification"].items() if k not in ver_edited} == {
        k: v for k, v in b["verification"].items() if k not in ver_edited
    }
    assert a["verification"]["axiom_closure"] == b["verification"]["axiom_closure"]

    # confinement: every other anchor and every non-anchor key (incl. frozen bookkeeping)
    assert {x["id"]: x for x in after["anchors"] if x["id"] != enc.ANCHOR} == {
        x["id"]: x for x in before["anchors"] if x["id"] != enc.ANCHOR
    }
    assert {k: v for k, v in after.items() if k != "anchors"} == {
        k: v for k, v in before.items() if k != "anchors"
    }


def test_rerun_is_refused_not_duplicated(pristine):
    _run()
    once = pristine.read_bytes()
    with pytest.raises(SystemExit):
        _run()
    assert pristine.read_bytes() == once


def test_dry_run_writes_nothing(pristine):
    before = pristine.read_bytes()
    _run("--dry-run")
    assert pristine.read_bytes() == before


def test_captured_closure_mismatch_fails_closed(pristine, monkeypatch, tmp_path):
    bad = copy.deepcopy(json.loads(enc.AXIOMS.read_text()))
    bad["gamma_mul"]["axioms"] = ["propext"]
    p = tmp_path / "axioms.json"
    p.write_text(json.dumps(bad))
    monkeypatch.setattr(enc, "AXIOMS", p)
    before = pristine.read_bytes()
    with pytest.raises(SystemExit):
        _run()
    assert pristine.read_bytes() == before


def test_derivation_needs_gammaaut_captured_closure(pristine, monkeypatch, tmp_path):
    """gamma_add/gamma_smul are derived from gammaAut's capture: if that row is missing or
    differs from axiom_closure, the derivation is unsound and the run refuses."""
    original = json.loads(enc.AXIOMS.read_text())
    for mutate in (
        lambda d: d.pop("gammaAut"),
        lambda d: d["gammaAut"].update(axioms=["propext", "Classical.choice"]),
    ):
        bad = copy.deepcopy(original)
        mutate(bad)
        p = tmp_path / "axioms.json"
        p.write_text(json.dumps(bad))
        monkeypatch.setattr(enc, "AXIOMS", p)
        before = pristine.read_bytes()
        with pytest.raises(SystemExit):
            _run()
        assert pristine.read_bytes() == before


def test_derivation_needs_gammaaut_body_to_reference_both(
    pristine, monkeypatch, tmp_path
):
    src = enc.PROOF.read_text(encoding="utf-8")
    for line in enc.BODY_LINES:
        p = tmp_path / "Proof.lean"
        p.write_text(src.replace(line, "-- removed"), encoding="utf-8")
        monkeypatch.setattr(enc, "PROOF", p)
        before = pristine.read_bytes()
        with pytest.raises(SystemExit):
            _run()
        assert pristine.read_bytes() == before


def test_wrong_provenance_kind_fails_closed(pristine):
    data = json.loads(pristine.read_text())
    _anchor(data)["provenance_kind"] = "derivation"
    _write(pristine, data)
    before = pristine.read_bytes()
    with pytest.raises(SystemExit):
        _run()
    assert pristine.read_bytes() == before


@pytest.mark.parametrize(
    "which",
    [
        "theorems",
        "witnesses",
        "notes",
        "verifier",
        "name",
        "derived-already",
        "dup-witness",
    ],
)
def test_each_guard_fails_closed(pristine, which):
    """Partial drift: any ONE precondition violated refuses the whole run, writing nothing."""
    data = json.loads(pristine.read_text())
    a = _anchor(data)
    if which == "theorems":
        a["theorems"] = [t for t in a["theorems"] if t["name"] != enc.DEF]
    elif which == "witnesses":
        a["verification"]["witnesses"].remove(NS + enc.DEF)
    elif which == "notes":
        a["notes"] += " " + enc.NOTES_CLAUSE
    elif which == "verifier":
        a["verification"]["verifier"] += enc.VERIFIER_CLAUSE
    elif which == "name":
        a["name"] = a["name"].replace(enc.NAME_OLD, "(something else)")
    elif which == "derived-already":
        a["lean_companion_theorems"].append(NS + "gamma_add")
    else:
        a["verification"]["witnesses"].append(NS + "gamma_mul")
    _write(pristine, data)
    before = pristine.read_bytes()
    with pytest.raises(SystemExit):
        _run()
    assert pristine.read_bytes() == before


def test_fragment_only_needs_pr_and_passes_every_argument(monkeypatch, tmp_path):
    with pytest.raises(SystemExit):
        _run("--fragment-only")
    captured = {}

    def fake(**kw):
        captured.update(kw)
        return tmp_path / "x.json"

    monkeypatch.setattr(enc, "write_fragment", fake)
    _run("--fragment-only", "--pr", "999")
    assert captured["issue"] == 851 and captured["pr"] == 999
    assert captured["touched_ids"] == [enc.ANCHOR]
    assert captured["slug"] == enc.FRAGMENT_SLUG
    assert captured["encoder"] == "scripts/encode_851_852_lean_link.py"
    assert captured["note"] == enc.NOTE and captured["dry_run"] is False
    _run("--fragment-only", "--pr", "999", "--dry-run")
    assert captured["dry_run"] is True
    assert "gamma_add" in enc.NOTE and "DERIVED" in enc.NOTE


# ---- Gemini r2 (scope + pin the derivation precondition) --------------------------------------


def test_pinned_block_must_match_the_capture_commit(pristine, monkeypatch):
    monkeypatch.setattr(
        enc, "_git_pinned_block", lambda: "def gammaAut -- something else"
    )
    before = pristine.read_bytes()
    with pytest.raises(SystemExit):
        _run()
    assert pristine.read_bytes() == before


def test_unavailable_capture_commit_refuses_unless_skip_pin(pristine, monkeypatch):
    monkeypatch.setattr(enc, "_git_pinned_block", lambda: None)
    before = pristine.read_bytes()
    with pytest.raises(SystemExit):
        _run()
    assert pristine.read_bytes() == before
    _run("--skip-pin")  # explicit, auditable override
    assert pristine.read_bytes() != before


def test_body_lines_must_be_inside_the_gammaaut_block(pristine, monkeypatch, tmp_path):
    """The two lines present ELSEWHERE in the file (a comment) must not satisfy the guard."""
    src = enc.PROOF.read_text(encoding="utf-8")
    block = enc.gamma_aut_block(src)
    moved = block
    for line in enc.BODY_LINES:
        moved = moved.replace(line, "-- gone")
    p = tmp_path / "Proof.lean"
    p.write_text(
        src.replace(block, moved) + "\n-- " + " ".join(enc.BODY_LINES) + "\n",
        encoding="utf-8",
    )
    assert all(
        line in p.read_text() for line in enc.BODY_LINES
    )  # present in the file...
    monkeypatch.setattr(enc, "PROOF", p)
    before = pristine.read_bytes()
    with pytest.raises(SystemExit):
        _run()  # ...but not inside the block
    assert pristine.read_bytes() == before


def test_the_real_block_matches_the_capture_commit_when_available():
    """The shipped claim: the gammaAut block is byte-identical at the capture commit."""
    import subprocess

    real = subprocess.run(
        ["git", "-C", str(enc.ROOT), "show", f"{enc.CAPTURE_COMMIT}:{enc.PROOF_REL}"],
        capture_output=True,
        text=True,
    )
    if real.returncode != 0:
        pytest.skip("capture commit not fetched in this checkout")
    assert enc.gamma_aut_block(real.stdout) == enc.gamma_aut_block(
        enc.PROOF.read_text()
    )


# ---- qbp-architecture F4: the three guards that survived mutation -------------------------------


@pytest.mark.parametrize("name", enc.CAPTURED + (enc.DEF,))
def test_closure_is_checked_for_every_captured_witness_not_just_the_first(
    pristine, monkeypatch, tmp_path, name
):
    bad = copy.deepcopy(json.loads(enc.AXIOMS.read_text()))
    row = next(v for v in bad.values() if v["fq"] == NS + name)
    row["axioms"] = ["propext"]
    p = tmp_path / "axioms.json"
    p.write_text(json.dumps(bad))
    monkeypatch.setattr(enc, "AXIOMS", p)
    before = pristine.read_bytes()
    with pytest.raises(SystemExit):
        _run()
    assert pristine.read_bytes() == before


def test_every_theorem_must_end_up_verified(pristine):
    data = json.loads(pristine.read_text())
    next(t for t in _anchor(data)["theorems"] if t["name"] == "gamma_mul")[
        "status"
    ] = "pending"
    _write(pristine, data)
    before = pristine.read_bytes()
    with pytest.raises(SystemExit):
        _run()
    assert pristine.read_bytes() == before


@pytest.mark.parametrize("bad", ["extra", "duplicate", "missing"])
def test_companions_must_be_exactly_the_five(pristine, bad):
    data = json.loads(pristine.read_text())
    a = _anchor(data)
    if bad == "extra":
        a["lean_companion_theorems"].append(NS + "gamma_conj_gamma")
    elif bad == "duplicate":
        a["lean_companion_theorems"].append(a["lean_companion_theorems"][0])
    else:
        a["lean_companion_theorems"].remove(NS + "gamma_id_iff")
    _write(pristine, data)
    before = pristine.read_bytes()
    with pytest.raises(SystemExit):
        _run()
    assert pristine.read_bytes() == before
