"""Tests for scripts/encode_851_852_lean_link.py (QBP#851 writer-lane edit).

Run the encoder on a temp COPY of the real ledger, never the committed one.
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


def _anchor(ledger_path: Path) -> dict:
    data = json.loads(ledger_path.read_text())
    return next(a for a in data["anchors"] if a["id"] == enc.ANCHOR)


@pytest.fixture()
def pristine(tmp_path, monkeypatch):
    """A temp ledger in the PRE-edit state, whatever the committed file is now."""
    path = tmp_path / "ledger.json"
    shutil.copy(REAL_LEDGER, path)
    data = json.loads(path.read_text())
    a = next(x for x in data["anchors"] if x["id"] == enc.ANCHOR)
    # re-create the pre-#851 state if the committed ledger already carries the edit
    if NS + enc.DEF not in a["lean_companion_theorems"]:
        a["lean_companion_theorems"].append(NS + enc.DEF)
        a["theorems"].append({"name": enc.DEF, "status": "verified"})
        a["verification"]["witnesses"].append(NS + enc.DEF)
        a["notes"] = a["notes"].replace(" " + enc.NOTES_CLAUSE, "")
        path.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n")
    monkeypatch.setattr(enc, "LEDGER", path)
    return path


def _run(*argv):
    sys.argv = ["encode_851_852_lean_link.py", *argv]
    enc.main()


def test_edit_drops_def_everywhere_and_keeps_the_rest(pristine):
    before = json.loads(pristine.read_text())
    _run()
    after = json.loads(pristine.read_text())
    a = next(x for x in after["anchors"] if x["id"] == enc.ANCHOR)
    b = next(x for x in before["anchors"] if x["id"] == enc.ANCHOR)

    assert a["provenance_kind"] == "proof"  # ruling: kind unchanged
    assert NS + enc.DEF not in a["lean_companion_theorems"]
    assert enc.DEF not in [t["name"] for t in a["theorems"]]
    assert NS + enc.DEF not in a["verification"]["witnesses"]
    assert enc.NOTES_CLAUSE in a["notes"]
    assert a["notes"].startswith(b["notes"])
    # the four theorems that carry the claim remain, and the closure is untouched
    assert len(a["theorems"]) == 4
    assert len(a["verification"]["witnesses"]) == 4
    assert a["verification"]["axiom_closure"] == b["verification"]["axiom_closure"]
    edited = {"notes", "lean_companion_theorems", "theorems", "verification"}
    assert {k: v for k, v in a.items() if k not in edited} == {
        k: v for k, v in b.items() if k not in edited
    }
    assert {k: v for k, v in a["verification"].items() if k != "witnesses"} == {
        k: v for k, v in b["verification"].items() if k != "witnesses"
    }
    assert [t["name"] for t in a["theorems"]] == [
        "gamma_mul",
        "gamma_fixes_hosted",
        "gamma_id_iff",
        "gamma_bijective",
    ]

    # confinement: every other anchor and every frozen bookkeeping key is untouched
    for key in ("version", "changelog", "last_updated"):
        assert after[key] == before[key]
    others_b = {x["id"]: x for x in before["anchors"] if x["id"] != enc.ANCHOR}
    others_a = {x["id"]: x for x in after["anchors"] if x["id"] != enc.ANCHOR}
    assert others_a == others_b
    # ...and everything outside `anchors` is untouched too (Gemini r1 item 5)
    assert {k: v for k, v in after.items() if k != "anchors"} == {
        k: v for k, v in before.items() if k != "anchors"
    }


def test_rerun_is_refused_not_duplicated(pristine):
    _run()
    once = pristine.read_text()
    with pytest.raises(SystemExit):
        _run()
    assert pristine.read_text() == once


def test_closure_mismatch_fails_closed(pristine, monkeypatch, tmp_path):
    bad = copy.deepcopy(json.loads(enc.AXIOMS.read_text()))
    bad["gamma_mul"]["axioms"] = ["propext"]
    p = tmp_path / "axioms.json"
    p.write_text(json.dumps(bad))
    monkeypatch.setattr(enc, "AXIOMS", p)
    before = pristine.read_text()
    with pytest.raises(SystemExit):
        _run()
    assert pristine.read_text() == before  # nothing written


def test_wrong_provenance_kind_fails_closed(pristine):
    data = json.loads(pristine.read_text())
    a = next(x for x in data["anchors"] if x["id"] == enc.ANCHOR)
    a["provenance_kind"] = "derivation"
    pristine.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n")
    before = pristine.read_text()
    with pytest.raises(SystemExit):
        _run()
    assert pristine.read_text() == before


def test_fragment_only_needs_pr_and_writes_one_fragment(tmp_path, monkeypatch):
    with pytest.raises(SystemExit):
        _run("--fragment-only")
    import ledger_fragment

    monkeypatch.setattr(ledger_fragment, "CHANGES_DIR", tmp_path)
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


def test_dry_run_writes_nothing(pristine):
    before = pristine.read_bytes()
    _run("--dry-run")
    assert pristine.read_bytes() == before


@pytest.mark.parametrize("which", ["theorems", "witnesses", "notes"])
def test_each_mid_script_guard_fails_closed(pristine, which):
    """Partial drift: any ONE of the three lists already lacking the def (or the notes
    clause already present) must refuse the whole run, writing nothing."""
    data = json.loads(pristine.read_text())
    a = next(x for x in data["anchors"] if x["id"] == enc.ANCHOR)
    if which == "theorems":
        a["theorems"] = [t for t in a["theorems"] if t["name"] != enc.DEF]
    elif which == "witnesses":
        a["verification"]["witnesses"].remove(NS + enc.DEF)
    else:
        a["notes"] += " " + enc.NOTES_CLAUSE
    pristine.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n")
    before = pristine.read_bytes()
    with pytest.raises(SystemExit):
        _run()
    assert pristine.read_bytes() == before


def test_duplicate_witness_fails_closed(pristine):
    data = json.loads(pristine.read_text())
    a = next(x for x in data["anchors"] if x["id"] == enc.ANCHOR)
    a["verification"]["witnesses"].append(NS + "gamma_mul")
    pristine.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n")
    before = pristine.read_bytes()
    with pytest.raises(SystemExit):
        _run()
    assert pristine.read_bytes() == before
