"""Tests for the QBP#836 build-exec gate (tools/lean-gate/).

Two parts:
  * Grader unit tests on canned driver output, plus mutants of the grader that must each be
    KILLED (the canned suite must notice the mutation). No Lean needed.
  * The real driver on the plants (`plants/manifest.json`): every plant gets its expected verdict,
    the marker files are never written, token state does not leak between files of one import
    group, and an import of a module not approved in the same run is refused. Skipped, with the
    reason, only when the pinned `lean` or the lent package oleans are absent.

Environment (all optional):
  QBP_GATE_LEAN            pinned `lean` binary (default: the elan v4.36.0 toolchain)
  QBP_GATE_PACKAGES        a `.lake/packages` directory with built oleans
                           (default: <repo>/proofs/.lake/packages)
"""

from __future__ import annotations

import ast
import json
import os
import secrets
import shutil
import subprocess
from pathlib import Path

import pytest

import check_build_exec as grader

HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent
PLANTS = HERE / "plants"
DRIVER = HERE / "BuildExecParse.lean"
CONFIG = HERE / "deny_kinds.json"
MANIFEST = json.loads((PLANTS / "manifest.json").read_text(encoding="utf-8"))
RAW_CONFIG = json.loads(CONFIG.read_text(encoding="utf-8"))
CFG = grader.load_config(CONFIG)

# ----------------------------------------------------------------------------------------------
# Config sanity
# ----------------------------------------------------------------------------------------------


def test_trusted_roots_match_toolcheck_allowlist():
    """trusted_import_roots must be exactly the toolcheck's ALLOWED_IMPORT_ROOTS."""
    src = (REPO / "tools/lean-toolcheck/toolcheck.py").read_text(encoding="utf-8")
    roots = None
    for node in ast.walk(ast.parse(src)):
        if isinstance(node, ast.Assign) and any(
            isinstance(t, ast.Name) and t.id == "ALLOWED_IMPORT_ROOTS"
            for t in node.targets
        ):
            roots = {
                e.value for e in ast.walk(node.value) if isinstance(e, ast.Constant)
            }
    assert roots, "ALLOWED_IMPORT_ROOTS not found in toolcheck.py"
    assert set(RAW_CONFIG["trusted_import_roots"]) == roots


def test_every_deny_entry_says_how_it_was_found():
    for field in ("deny_kinds", "deny_attrs"):
        for name, how in RAW_CONFIG[field].items():
            assert (
                isinstance(how, str) and len(how) > 10
            ), f"{field}[{name}] lacks a comment"


# ----------------------------------------------------------------------------------------------
# Canned driver output
# ----------------------------------------------------------------------------------------------

NONCE = "n0nce"


def cmd(
    file,
    kind,
    line=3,
    kinds=None,
    attrs=None,
    nested=None,
    rhs=None,
    perr=False,
    serr=False,
    nonce=NONCE,
):
    return json.dumps(
        {
            "nonce": nonce,
            "file": file,
            "i": 1,
            "line": line,
            "col": 0,
            "kind": kind,
            "nested": nested or [],
            "kinds": kinds if kinds is not None else [kind],
            "attrs": attrs or [],
            "set_option": [],
            "config": [],
            "macro_rhs": rhs or [],
            "driver_denied": [],
            "parse_error": perr,
            "scope_error": serr,
            "scope_error_msg": "",
        }
    )


def header(file, nonce=NONCE, perr=False):
    return json.dumps(
        {
            "nonce": nonce,
            "file": file,
            "kind": "header",
            "imports": [],
            "parse_error": perr,
        }
    )


def done(file, clean=True, nonce=NONCE):
    return json.dumps(
        {
            "nonce": nonce,
            "file": file,
            "kind": "file-done",
            "clean": clean,
            "commands": 1,
        }
    )


def run_done(nonce=NONCE):
    return json.dumps({"nonce": nonce, "kind": "run-done", "files": 1, "clean": 1})


def one_file(*cmds, clean=False, file="A.lean"):
    return [header(file), *cmds, done(file, clean=clean), run_done()]


THEOREM = cmd(
    "A.lean",
    "Lean.Parser.Command.declaration",
    kinds=["Lean.Parser.Command.declaration", "Lean.Parser.Command.theorem"],
)
PURE_MACRO = cmd(
    "A.lean",
    "Lean.Parser.Command.macro",
    kinds=["Lean.Parser.Command.macro", "Lean.Parser.Term.quot"],
    rhs=[{"kind": "Lean.Parser.Term.quot", "pure": True}],
)


def refused(lines, files=("A.lean",), cfg=None):
    offences, _ = grader.grade(lines, NONCE, list(files), cfg or CFG)
    return bool(offences)


def canned_cases(cfg_for_expectations):
    """(name, lines, expect_refused). Expectations come from the REAL config so that a mutated
    config is judged against the true deny list."""
    cases = [
        ("clean theorem", one_file(THEOREM, clean=True), False),
        ("pure macro", one_file(PURE_MACRO, clean=True), False),
        (
            "wrong nonce",
            [
                header("A.lean"),
                cmd("A.lean", "Lean.Parser.Command.declaration", nonce="other"),
                done("A.lean"),
                run_done(),
            ],
            True,
        ),
        ("missing file-done", [header("A.lean"), THEOREM, run_done()], True),
        (
            "duplicate file-done",
            [header("A.lean"), THEOREM, done("A.lean"), done("A.lean"), run_done()],
            True,
        ),
        ("missing run-done", [header("A.lean"), THEOREM, done("A.lean")], True),
        (
            "gate refusal",
            [
                header("A.lean"),
                json.dumps(
                    {
                        "nonce": NONCE,
                        "file": "A.lean",
                        "kind": "gate-refusal",
                        "reason": "imports unapproved project module X",
                    }
                ),
                done("A.lean", clean=False),
                run_done(),
            ],
            True,
        ),
        (
            "parse error",
            one_file(cmd("A.lean", "Lean.Parser.Command.declaration", perr=True)),
            True,
        ),
        (
            "scope error",
            one_file(cmd("A.lean", "Lean.Parser.Command.open", serr=True)),
            True,
        ),
        (
            "header parse error",
            [header("A.lean", perr=True), done("A.lean", clean=False), run_done()],
            True,
        ),
        (
            "not json",
            [header("A.lean"), "garbage", THEOREM, done("A.lean"), run_done()],
            True,
        ),
        (
            "unrequested file",
            [header("A.lean"), THEOREM, done("A.lean"), header("B.lean"), run_done()],
            True,
        ),
        (
            "impure macro",
            one_file(
                cmd(
                    "A.lean",
                    "Lean.Parser.Command.macro",
                    rhs=[{"kind": "Lean.Parser.Term.do", "pure": False}],
                )
            ),
            True,
        ),
        (
            "driver clean but grader refuses",
            one_file(
                cmd(
                    "A.lean",
                    "Lean.Parser.Command.declaration",
                    kinds=[
                        "Lean.Parser.Command.declaration",
                        "Lean.Parser.Command.eval",
                    ],
                ),
                clean=True,
            ),
            True,
        ),
    ]
    for k in sorted(cfg_for_expectations["deny_kinds"]):
        # inside a macro's quotation: the kind appears only in `kinds`
        cases.append(
            (
                f"deny kind {k}",
                one_file(
                    cmd(
                        "A.lean",
                        "Lean.Parser.Command.macro",
                        kinds=["Lean.Parser.Command.macro", "Lean.Parser.Term.quot", k],
                        rhs=[{"kind": "Lean.Parser.Term.quot", "pure": True}],
                    )
                ),
                True,
            )
        )
    for a in sorted(cfg_for_expectations["deny_attrs"]):
        cases.append(
            (
                f"deny attr {a}",
                one_file(cmd("A.lean", "Lean.Parser.Command.declaration", attrs=[a])),
                True,
            )
        )
    return cases


def canned_suite_passes(grade_cfg) -> bool:
    """True iff the grader (as currently patched) and `grade_cfg` meet every canned case."""
    for _name, lines, expect in canned_cases(CFG):
        if refused(lines, cfg=grade_cfg) != expect:
            return False
    return True


@pytest.mark.parametrize(
    "name,lines,expect", canned_cases(CFG), ids=[c[0] for c in canned_cases(CFG)]
)
def test_canned(name, lines, expect):
    assert refused(lines) == expect, name


def test_offence_lines_name_file_and_line():
    offences, _ = grader.grade(
        one_file(cmd("A.lean", "Lean.Parser.Command.eval", line=7)),
        NONCE,
        ["A.lean"],
        CFG,
    )
    assert any(o.startswith("A.lean:7:") for o in offences), offences


# ---- mutants of the grader: each must be KILLED by the canned suite ----


def test_unmutated_suite_passes():
    assert canned_suite_passes(CFG)


@pytest.mark.parametrize("kind", sorted(CFG["deny_kinds"]))
def test_mutant_drop_one_deny_kind_is_killed(kind):
    mutant = dict(CFG, deny_kinds=CFG["deny_kinds"] - {kind})
    assert not canned_suite_passes(mutant), f"dropping {kind} went unnoticed"


@pytest.mark.parametrize("attr", sorted(CFG["deny_attrs"]))
def test_mutant_drop_one_deny_attr_is_killed(attr):
    mutant = dict(CFG, deny_attrs=CFG["deny_attrs"] - {attr})
    assert not canned_suite_passes(mutant), f"dropping {attr} went unnoticed"


@pytest.mark.parametrize(
    "target,replacement",
    [
        ("nonce_ok", lambda rec, nonce: True),  # accepts a wrong nonce
        ("file_done_complete", lambda counts, files: []),  # ignores a missing file-done
        ("impure_macro", lambda rec: []),  # ignores an impure macro RHS
        ("command_errors", lambda rec: []),  # ignores parse/scope errors
        ("denied_in_command", lambda rec, cfg: []),  # ignores the deny list entirely
    ],
)
def test_grader_mutant_is_killed(monkeypatch, target, replacement):
    monkeypatch.setattr(grader, target, replacement)
    assert not canned_suite_passes(CFG), f"mutant {target} survived"


# ----------------------------------------------------------------------------------------------
# The real driver on the plants
# ----------------------------------------------------------------------------------------------

LEAN = Path(
    os.environ.get(
        "QBP_GATE_LEAN",
        str(Path.home() / ".elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"),
    )
)
PACKAGES = Path(
    os.environ.get("QBP_GATE_PACKAGES", str(REPO / "proofs/.lake/packages"))
)
PINNED = sorted(str(p) for p in PACKAGES.glob("*/.lake/build/lib/lean"))
DRIVER_TIMEOUT = 1800

needs_lean = pytest.mark.skipif(
    not LEAN.is_file() or not PINNED,
    reason=f"pinned lean ({LEAN}) or lent package oleans ({PACKAGES}/*/.lake/build/lib/lean) "
    "absent; the CI job provides both",
)


def _clean_env(**extra) -> dict:
    env = {
        k: v for k, v in os.environ.items() if not k.startswith(("LEAN", "QBP_GATE"))
    }
    env.update(extra)
    return env


def run_driver(
    files, scratch: Path, nonce=None, project=None, timeout_s=None, marker=None
):
    nonce = nonce or secrets.token_hex(8)
    env = _clean_env(
        QBP_GATE_CONFIG=str(CONFIG),
        QBP_GATE_PINNED_PATH=":".join(PINNED),
        QBP_GATE_PROJECT_PATH=str(project or scratch / "oleans"),
        QBP_GATE_SRC_ROOTS=str(PLANTS),
        QBP_GATE_MARKER=str(marker or scratch / "gate-marker"),
    )
    if timeout_s is not None:
        env["QBP_GATE_FILE_TIMEOUT_S"] = str(timeout_s)
    p = subprocess.run(
        [str(LEAN), "--run", str(DRIVER), nonce, *[str(PLANTS / f) for f in files]],
        capture_output=True,
        text=True,
        env=env,
        timeout=DRIVER_TIMEOUT,
        cwd=scratch,
    )
    return nonce, p


@pytest.fixture(scope="module")
def scratch(tmp_path_factory):
    """Compile the project oleans the plants import (OUT of the repo), and prove the marker plants
    are live: a normal `lean` run of the importer DOES execute the initializer."""
    if not LEAN.is_file() or not PINNED:
        pytest.skip("lean or lent packages absent")
    d = tmp_path_factory.mktemp("leangate")
    (d / "oleans").mkdir()
    for src, mod in MANIFEST["compile"].items():
        srcdir = d / "src" / mod
        srcdir.mkdir(parents=True)
        shutil.copy(PLANTS / src, srcdir / f"{mod}.lean")
        p = subprocess.run(
            [
                str(LEAN),
                "-R",
                str(srcdir),
                "-o",
                str(d / "oleans" / f"{mod}.olean"),
                str(srcdir / f"{mod}.lean"),
            ],
            capture_output=True,
            text=True,
            env=_clean_env(),
            timeout=600,
        )
        assert p.returncode == 0, f"compiling {src}: {p.stdout}{p.stderr}"
    for user in ("UsesMarker.lean", "UsesMarkerForged.lean"):
        marker = d / f"control-{user}.marker"
        p = subprocess.run(
            [str(LEAN), str(PLANTS / user)],
            capture_output=True,
            text=True,
            env=_clean_env(LEAN_PATH=str(d / "oleans"), QBP_GATE_MARKER=str(marker)),
            timeout=600,
            cwd=d,
        )
        assert p.returncode == 0, p.stdout + p.stderr
        assert (
            marker.exists()
        ), f"control: plain `lean {user}` did not run the initializer"
    return d


@pytest.fixture(scope="module")
def plant_run(scratch):
    marker = scratch / "gate-marker"
    nonce, p = run_driver(MANIFEST["order"], scratch, marker=marker)
    files = [str(PLANTS / f) for f in MANIFEST["order"]]
    offences, verdict = grader.grade(p.stdout.splitlines(), nonce, files, CFG)
    return {
        "nonce": nonce,
        "proc": p,
        "offences": offences,
        "verdict": verdict,
        "marker": marker,
    }


@needs_lean
def test_driver_completed(plant_run):
    p = plant_run["proc"]
    assert p.returncode == 0, p.stderr[-3000:]
    assert '"kind":"run-done"' in p.stdout
    # every stdout line is the driver's JSON (a compile warning on stdout would be refused)
    assert not [
        o for o in plant_run["offences"] if o.startswith("<driver-output>")
    ], plant_run["offences"]


@needs_lean
@pytest.mark.parametrize("plant", MANIFEST["order"])
def test_plant_verdict(plant_run, plant):
    exp = MANIFEST["expect"][plant]
    path = str(PLANTS / plant)
    got = plant_run["verdict"][path]
    mine = [o for o in plant_run["offences"] if o.startswith(path + ":")]
    assert got == exp["expect"], f"{plant}: {got}; offences: {mine}"
    if "must_contain" in exp:
        assert any(exp["must_contain"] in o for o in mine), f"{plant}: {mine}"
    if plant != "F_ParseError.lean":
        # a plant must be valid Lean: refused for its construct, not for a parse error
        assert not any(
            "parse error" in o for o in mine
        ), f"{plant} does not parse: {mine}"


@needs_lean
def test_marker_never_written(plant_run):
    """Architect's plant: the gate FAILED on UsesMarker / UsesMarkerForged (above) AND their
    initializers never ran."""
    assert not plant_run["marker"].exists()


@needs_lean
def test_leak_b_judged_without_a_token(scratch, plant_run):
    """LeakB in the same import group, after LeakA, gives the same command records as LeakB alone
    (LeakA's token and namespace did not carry over)."""

    def records(stdout, path):
        out = []
        for line in stdout.splitlines():
            r = json.loads(line)
            if r.get("file") == path and "i" in r:
                r.pop("nonce")
                out.append(r)
        return out

    b = str(PLANTS / "LeakB.lean")
    _, alone = run_driver(["LeakB.lean"], scratch)
    grouped = records(plant_run["proc"].stdout, b)
    assert grouped and grouped == records(alone.stdout, b)
    # and LeakA really does change the parse when it is in effect: same text, token declared
    # first in ONE file, is refused
    assert plant_run["verdict"][str(PLANTS / "F_TokenCommentForge.lean")] == "REFUSED"


@needs_lean
def test_import_not_approved_in_this_run_is_refused(scratch):
    """NotationDef.olean IS on the project path, but NotationDef.lean is not in this run."""
    marker = scratch / "unapproved-marker"
    nonce, p = run_driver(
        ["NotationUse.lean", "UsesMarker.lean"], scratch, marker=marker
    )
    files = [str(PLANTS / "NotationUse.lean"), str(PLANTS / "UsesMarker.lean")]
    offences, verdict = grader.grade(p.stdout.splitlines(), nonce, files, CFG)
    assert verdict == {f: "REFUSED" for f in files}
    assert any("imports unapproved project module NotationDef" in o for o in offences)
    assert not marker.exists()


@needs_lean
def test_wrong_nonce_from_real_driver_is_refused(scratch):
    _, p = run_driver(["P_Theorem.lean"], scratch, nonce="real-nonce")
    offences, _ = grader.grade(
        p.stdout.splitlines(), "other-nonce", [str(PLANTS / "P_Theorem.lean")], CFG
    )
    assert offences


@needs_lean
def test_timeout_fails_closed(scratch):
    """A zero-second per-file budget: every file is refused, none silently skipped."""
    files = ["P_Theorem.lean", "LeakB.lean"]
    nonce, p = run_driver(files, scratch, timeout_s=0)
    paths = [str(PLANTS / f) for f in files]
    offences, verdict = grader.grade(p.stdout.splitlines(), nonce, paths, CFG)
    assert verdict == {f: "REFUSED" for f in paths}, p.stdout
    assert any("timeout" in o or "timed out" in o for o in offences), offences
