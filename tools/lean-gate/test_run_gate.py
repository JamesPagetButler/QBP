"""Tests for run_gate.py, the QBP#836 gate orchestrator.

Unit tests (no Lean): the runner switch, grouping, the default-target collection on a fake
project. Lean tests (skipped only when the pinned `lean` or the lent package oleans are absent)
run the real orchestrator on small fake projects built from the plants:
  * happy path: a project module is graded, built, and only then imported by the next group;
  * order (required condition 2): a file importing a refused module is refused, never run and
    never built; the marker initializer never runs;
  * content key (required condition 1): a source mutated between grading and building is refused
    and not built, and its importer is refused;
  * disagreement (required condition 3): a cleared module whose built `.olean` carries an
    `[init]` entry makes the driver's pre-flight refuse its importer: exit 3, marker never written.
These tests call Lean directly (QBP_GATE_RUNNER=none); run the test file itself under boxrun.
"""

from __future__ import annotations

import json
import os
import shutil
from pathlib import Path

import pytest

import run_gate

HERE = Path(__file__).resolve().parent
PLANTS = HERE / "plants"
LEAN = Path(os.environ.get("QBP_GATE_LEAN", str(run_gate.DEFAULT_LEAN)))
PACKAGES = Path(
    os.environ.get("QBP_GATE_PACKAGES", str(run_gate.REPO / "proofs/.lake/packages"))
)
PINNED = sorted(str(p) for p in PACKAGES.glob("*/.lake/build/lib/lean"))

needs_lean = pytest.mark.skipif(
    not LEAN.is_file() or not PINNED,
    reason=f"pinned lean ({LEAN}) or lent package oleans ({PACKAGES}) absent; CI provides both",
)


def make_project(tmp: Path, roots: list[str]) -> Path:
    """A fake proofs/ dir: one default-target lean_lib whose roots are the given plants."""
    proofs = tmp / "proofs"
    proofs.mkdir()
    todo = list(roots)
    while todo:  # the roots plus the plants they import (transitively)
        r = todo.pop()
        if (proofs / f"{r}.lean").exists():
            continue
        shutil.copy(PLANTS / f"{r}.lean", proofs / f"{r}.lean")
        todo += [
            m
            for m in run_gate.layers.imports_of(PLANTS / f"{r}.lean")
            if (PLANTS / f"{m}.lean").is_file()
        ]
    names = ", ".join(f"`{r}" for r in roots)
    (proofs / "lakefile.lean").write_text(
        "import Lake\nopen Lake DSL\n\npackage «gateTest» where\n\n"
        f"@[default_target]\nlean_lib «Plants» where\n  roots := #[{names}]\n",
        encoding="utf-8",
    )
    return proofs


# ---------------------------------------------------------------------------------------------
# Unit tests
# ---------------------------------------------------------------------------------------------


def test_runner_default_is_boxrun(monkeypatch):
    monkeypatch.delenv("QBP_GATE_RUNNER", raising=False)
    pre = run_gate.runner_prefix("x", 60)
    assert (
        pre[:5] == ["boxrun", "--wait", "--gpu", "--mem-mb", "10000"]
        and pre[-1] == "--"
    )


def test_runner_bare_refused_outside_ci(monkeypatch):
    monkeypatch.setenv("QBP_GATE_RUNNER", "none")
    monkeypatch.delenv("CI", raising=False)
    monkeypatch.delenv("QBP_GATE_ALLOW_BARE", raising=False)
    with pytest.raises(SystemExit):
        run_gate.runner_prefix("x", 60)
    monkeypatch.setenv("CI", "true")
    assert run_gate.runner_prefix("x", 60) == []


def test_collect_and_group_fake_project(tmp_path):
    proofs = make_project(tmp_path, ["P_Theorem", "NotationUse", "LeakB"])
    files = {f.module: f for f in run_gate.collect(proofs)}
    # NotationDef is not a root but is reached through NotationUse's import
    assert set(files) == {"P_Theorem", "NotationUse", "NotationDef", "LeakB"}
    assert files["NotationUse"].project_imports == ["NotationDef"]
    groups = run_gate.group_by_imports(list(files.values()))
    assert {k: sorted(f.module for f in v) for k, v in groups.items()} == {
        (): ["LeakB", "NotationDef", "P_Theorem"],
        ("NotationDef",): ["NotationUse"],
    }


def test_real_proofs_default_targets_shape():
    """The real default targets: 78 files, 62 distinct import lists (QBP#836 survey)."""
    files = run_gate.collect(run_gate.REPO / "proofs")
    assert len(files) == 78
    assert len(run_gate.group_by_imports(files)) == 62


# ---------------------------------------------------------------------------------------------
# Real orchestrator runs
# ---------------------------------------------------------------------------------------------


@pytest.fixture
def bare(monkeypatch, tmp_path):
    monkeypatch.setenv("QBP_GATE_RUNNER", "none")
    monkeypatch.setenv("QBP_GATE_ALLOW_BARE", "1")
    marker = tmp_path / "marker"
    monkeypatch.setenv("QBP_GATE_MARKER", str(marker))
    return marker


def go(proofs: Path, out: Path):
    lines: list[str] = []
    code, results, summary = run_gate.run(
        proofs, out, PINNED, LEAN, 900, echo=lines.append
    )
    return code, results, summary, "\n".join(lines)


@needs_lean
def test_happy_path_builds_then_imports(tmp_path, bare):
    proofs = make_project(tmp_path, ["P_Theorem", "NotationUse"])
    code, res, summary, text = go(proofs, tmp_path / "out")
    assert code == 0, text
    assert {m: r.verdict for m, r in res.items()} == {
        "P_Theorem": "CLEAN",
        "NotationDef": "CLEAN",
        "NotationUse": "CLEAN",
    }
    # NotationDef's group ran (and was built) before NotationUse's group
    assert [s["imports"] for s in summary] == [[], ["NotationDef"]]
    assert (tmp_path / "out/oleans/NotationDef.olean").is_file()
    approved = json.loads((tmp_path / "out/approved.json").read_text())
    assert approved["NotationDef"] == run_gate.sha256(proofs / "NotationDef.lean")


@needs_lean
def test_import_of_refused_module_is_refused_and_never_built(tmp_path, bare):
    proofs = make_project(tmp_path, ["ImportsRefused", "UsesMarker", "P_Theorem"])
    code, res, summary, text = go(proofs, tmp_path / "out")
    assert code == 1, text
    v = {m: r.verdict for m, r in res.items()}
    assert v == {
        "F_Eval": "REFUSED",
        "ImportsRefused": "REFUSED",
        "Marker": "REFUSED",
        "UsesMarker": "REFUSED",
        "P_Theorem": "CLEAN",
    }, text
    for m in ("ImportsRefused", "UsesMarker"):
        assert any(
            "has no CLEAN verdict; never run, never built" in r for r in res[m].reasons
        )
        assert not (tmp_path / f"out/oleans/{m}.olean").exists()
    # the importers' group never reached a driver process
    logs = "".join(p.read_text() for p in (tmp_path / "out/logs").glob("*.jsonl"))
    assert "ImportsRefused.lean" not in logs and "UsesMarker.lean" not in logs
    assert not bare.exists(), "Marker's initializer ran"
    assert "REFUSED ImportsRefused.lean:" in text


@needs_lean
def test_source_mutated_between_grading_and_building_is_refused(
    tmp_path, bare, monkeypatch
):
    proofs = make_project(tmp_path, ["NotationUse"])

    def mutate(group):
        for f in group:
            if f.module == "NotationDef":
                f.path.write_text(f.path.read_text() + "\n#eval (1 : Nat)\n")

    monkeypatch.setattr(run_gate, "HOOK_AFTER_GRADE", mutate)
    code, res, summary, text = go(proofs, tmp_path / "out")
    assert code == 1, text
    assert res["NotationDef"].verdict == "REFUSED"
    assert any(
        "source changed between grading and building" in r
        for r in res["NotationDef"].reasons
    )
    assert not (tmp_path / "out/oleans/NotationDef.olean").exists()
    assert res["NotationUse"].verdict == "REFUSED"
    assert len(summary) == 1, "NotationUse's group must never run"


@needs_lean
def test_preflight_disagreement_fails_the_run(tmp_path, bare, monkeypatch):
    """MarkerForged's SOURCE is clean, so the orchestrator clears it; the build is swapped for the
    forge source (an `.olean` that does not match the graded bytes, with an `initialize`). The
    driver's pre-flight then refuses UsesMarkerForged although this run approved all its imports:
    a disagreement, exit 3, and the initializer never ran."""
    proofs = make_project(tmp_path, ["UsesMarkerForged"])
    real = run_gate.compile_module

    def forged(lean, f, snap, snaproot, oleans, pinned, log):
        if f.module == "MarkerForged":
            shutil.copyfile(PLANTS / "forge/MarkerForged.lean", snap)
        return real(lean, f, snap, snaproot, oleans, pinned, log)

    monkeypatch.setattr(run_gate, "compile_module", forged)
    code, res, summary, text = go(proofs, tmp_path / "out")
    assert code == 3, text
    assert res["MarkerForged"].verdict == "CLEAN"
    assert res["UsesMarkerForged"].verdict == "DISAGREEMENT"
    assert any("[init] entries" in r for r in res["UsesMarkerForged"].reasons)
    assert not bare.exists(), "MarkerForged's initializer ran"
