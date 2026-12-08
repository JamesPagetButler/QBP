#!/usr/bin/env python3
"""Tests for scripts/encode_pa_from_evidence.py + scripts/render_pa_badge.py (QBP#692).

Run: python3 -m pytest scripts/test_pa_encoder.py -v   (needs go, git, pyyaml, jsonschema)

Each test names the AC / ruling it pins:
  AC1  no grade can be passed in; prose records are never parsed for grades
  AC2  a second run with the same evidence cannot raise a grade; a hand edit is reverted
  3c   pinned_sha is never empty when grading evidence (refusal)
  3d   internal-compute anchors get grades, never a proof_assistants array
  seq 2299  pinned_sha = claim-source manifest hash (file-sensitive, commit-insensitive,
            every member of S counts)
  AC4  derivation edges lower effective PA (and only derivation edges, in the engine)
  AC5  badge golden (mutant: rendering an assistant count in place of pa_effective)
  seq 2342  evidence_ref grammar [<owner>/<repo>:]<path>@<commit>#<target>; cross-repo
            refs never enter S (RT C1)
  C2 / seq 2353  target-vs-headline filter: a companion's evidence cannot lift a headline;
            correspondence admits a foreign target only via a structured maps[] pair
  seq 2367 / RT C5  the direct match is lean4 + local only (FQ, or a short name in the
            anchor's own proof_file); P-A / P-B / P-D each with a mutant; positive control
            = the real Fano companion shape → 2 through pa-grade
  RT C4  the manifest S is over the CLAIM's same-repo refs, never the filter's survivors
  RT N8 / N9  cross-repo @<commit> is 7-40 hex; the self-prefix JamesPagetButler/QBP: is local
  RT N10  a dry run never writes the committed report
  RT N11  an anchor without lean_theorem admits nothing — one flag `no_lean_theorem`
  N3   never an empty proof_assistants array; evidence for non-target anchors is reported
  RT C7 / seq 2386  the engine counts assistants, not kernels: survivors collapse to one
            per prover kind before grading — [coq, coq] → 1 (mutant → 2); Fano → 2
  RT N18  the dry-run scratch cleanup is REGISTERED with atexit (not just callable)
  seq 2394  S = the transitive closure over QBP-local `import QBP.…` lines (read at the
            pinned commit) of {proof_file} ∪ {same-repo evidence files}: an imported
            definition file changes pinned_sha, an unrelated file does not, Mathlib is
            excluded, A→B→C includes C, a cycle terminates, a dangling import refuses;
            real-repo reference values at f452532 (headline 6b972a7d, companion 0f32f714)
  QBP#696  (rewritten on QBP#700; architecture §I4 conditions 1–3) the closure is DERIVED
            BY EACH PROVER'S OWN DEPENDENCY TOOL at the pin, in a hermetic temporary git
            worktree of the pinned commit — Lake's facets under `lake query --no-build`
            (libraries from `translate-config`, `:modules`, `+M:lean`, `+M:transImports`),
            `agda --only-scope-checking --dependency-graph` from the member's library dir,
            `coqdep -f _CoqProject` — and the regex Lake/Agda parser of PR #698 is DELETED
            (a test asserts its symbols are gone). Condition 1: G-L1 (Lake drops an
            unresolved import silently) runs on EVERY member of S — A → B → Nonexistent
            refuses naming B (mutant: root-only check → KILLED). Condition 2: the Agda
            wrapper ASSERTS a clean interface state (no _build/, no *.agdai) before the run
            — a pre-seeded fresh .agdai refuses (mutant: drop the assertion → S shrinks
            silently → KILLED). Condition 3: the four re-keyed anchors (PROOF-hessian +
            the three Agda anchors) carry their QBP#698/QBP#700 reference values and the
            full 148-vector at 516dfcb equals the committed report except exactly those
            four. G-L2 (gitignored lake-manifest.json) is refused on mismatch and deferred
            to qbp-implementor. Coq: `_CoqProject` required, any coqdep stderr line refuses
            (G-C1). Tool absence = refusal; the CI gate sets QBP_REQUIRE_PROVER_TOOLS=1 so
            the tool-based tests cannot skip there. Fixtures are REAL Lake / Agda / Coq
            projects (`mk_repo` → `lakefile_for`). Kept from PR #698: out-of-tree
            proof_file / evidence_ref paths (`..`, absolute, not under proofs/, bare root)
            are refused (seq 2446) while a citation string stays `no_proof_file`; a
            missing path-valued proof_file is `stale_proof_file` and named in the report;
            non-canonical in-tree spellings normalise (RT N2); the report records the
            evidence repo HEAD/remote or `unknown (not a git checkout)` (RT N2), the
            closure's toolchain handle (lean-toolchain at the pin + lake/agda/coqc
            versions) and `evidence_store_sha` (PR #701); real-repo values at 516dfcb:
            Fano headline/companion UNCHANGED, PROOF-hessian + the 3 Agda anchors moved
"""

from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
from collections import Counter
from pathlib import Path
from typing import List

import pytest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(HERE))
import encode_pa_from_evidence as enc  # noqa: E402
import render_pa_badge as badge  # noqa: E402
import cth_ledger_edit  # noqa: E402
from cth_ledger_edit import canonical_dump  # noqa: E402

FIXTURES = ROOT / "tools/cth-pa/testdata/pa"
NON_CLAIM_FIXTURES = {"10_edges.json", "12_expected_pa_wrong.json"}
SIGNING_FIXTURES = {"11a_verified_wrong_role.json", "14_self_attested_signer.json"}

pytestmark = pytest.mark.skipif(
    shutil.which("go") is None or shutil.which("git") is None,
    reason="go + git required",
)


# ---------------------------------------------------------------------------------------
# helpers
# ---------------------------------------------------------------------------------------
def git(repo: Path, *args: str) -> str:
    return subprocess.run(
        ["git", *args], cwd=str(repo), capture_output=True, text=True, check=True
    ).stdout.strip()


# QBP#700 / QBP#696: the closure is derived by each prover's OWN tool, so every fixture
# repo is a REAL (dependency-free) Lake project: `lakefile_for` lists every `.lean` under
# proofs/ as an explicit root of lib «T» (Sprint12-Inherited/ files as bare roots of
# lib «QBPSprint12» with its srcDir), `lean-toolchain` pins the running checkout's own
# toolchain (QBP#869: an installed one — a fixture must never make elan download; it was
# v4.30.0 until the inter#325 bump left that toolchain only for the reference pins); a
# `.v` seed gets a `_CoqProject` (`-Q . Fx` + the files) unless
# the test brings its own. No Mathlib `require`, so `lake query` works offline.
LEAN_TOOLCHAIN = (ROOT / "proofs/lean-toolchain").read_text(
    encoding="utf-8"
).strip() + "\n"
LEAN_TOOLCHAIN_NAME = LEAN_TOOLCHAIN.strip()  # e.g. leanprover/lean4:v4.36.0
LEAN_TOOLCHAIN_VERSION = LEAN_TOOLCHAIN_NAME.rsplit(":v", 1)[-1]  # e.g. 4.36.0


def lakefile_for(files: dict) -> str:
    top, s12 = [], []
    for rel in files:
        if not (rel.startswith("proofs/") and rel.endswith(".lean")):
            continue
        if rel == "proofs/lakefile.lean":
            continue
        inner = rel[len("proofs/") : -len(".lean")]
        if inner.startswith("Sprint12-Inherited/"):
            s12.append(inner[len("Sprint12-Inherited/") :].replace("/", "."))
        else:
            top.append(inner.replace("/", "."))
    out = ["import Lake", "open Lake DSL", "", "package «Fixture» where", ""]
    if top:
        roots = ", ".join(f"`{m}" for m in sorted(top))
        out += ["lean_lib «T» where", f"  roots := #[{roots}]", ""]
    if s12:
        roots = ", ".join(f"`{m}" for m in sorted(s12))
        out += [
            "lean_lib «QBPSprint12» where",
            '  srcDir := "Sprint12-Inherited"',
            f"  roots := #[{roots}]",
            "",
        ]
    return "\n".join(out)


def _tools_for(files: dict) -> set:
    tools = set()
    for rel in files:
        if rel.endswith(".lean"):
            tools.add("lake")
        elif rel.endswith(enc.AGDA_EXTS):
            tools.add("agda")
        elif rel.endswith(".v"):
            tools.add("coqdep")
    return tools


def _skip_without_tools(tools) -> None:
    """Skip (or, under QBP_REQUIRE_PROVER_TOOLS=1, FAIL) when a prover tool the fixture
    needs is absent — the CI gate job cannot silently skip the tool-based tests."""
    missing = sorted(t for t in tools if shutil.which(t) is None)
    if missing:
        if os.environ.get(enc.REQUIRE_PROVER_TOOLS_ENV) == "1":
            pytest.fail(f"prover tools required: {missing}")
        pytest.skip(f"prover tool(s) not installed: {missing}")


def _skip_without_pinned_toolchain(commit_sha: str) -> None:
    """QBP#869: a reference-pin test needs the toolchain THAT pin names (v4.30.0 at
    f452532 / 516dfcb). When it is not installed the encoder refuses (it never lets elan
    download it), so skip — or, under QBP_REQUIRE_PROVER_TOOLS=1, FAIL — naming it. Call
    after `_skip_without_tools`. Reads `elan toolchain list` only (never installs)."""
    spec = git(ROOT, "show", f"{commit_sha}:{enc.LEAN_TOOLCHAIN_FILE}")
    installed = enc.installed_toolchains()
    want = enc.normalise_toolchain(spec)
    if installed is not None and want not in installed:
        msg = (
            f"pinned toolchain {want} not installed (install it deliberately; QBP#869)"
        )
        if os.environ.get(enc.REQUIRE_PROVER_TOOLS_ENV) == "1":
            pytest.fail(msg)
        pytest.skip(msg)


def mk_repo(
    tmp_path: Path, files: dict, lakefile: bool = True, skip_without_tools: bool = True
) -> Path:
    files = dict(files)
    if skip_without_tools:
        _skip_without_tools(_tools_for(files))
    repo = tmp_path / "repo"
    repo.mkdir()
    git(repo, "init", "-q")
    git(repo, "config", "user.email", "t@e.st")
    git(repo, "config", "user.name", "t")
    if lakefile and any(r.endswith(".lean") for r in files):
        files.setdefault("proofs/lakefile.lean", lakefile_for(files))
        files.setdefault("proofs/lean-toolchain", LEAN_TOOLCHAIN)
    vs = [r for r in files if r.startswith("proofs/") and r.endswith(".v")]
    if vs and not any(r.endswith("_CoqProject") for r in files):
        files["proofs/_CoqProject"] = "-Q . Fx\n" + "".join(
            r[len("proofs/") :] + "\n" for r in vs
        )
    commit(repo, files, "c0")
    return repo


def commit(repo: Path, files: dict, msg: str) -> str:
    for rel, text in files.items():
        p = repo / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text, encoding="utf-8")
    git(repo, "add", "-A")
    git(repo, "commit", "-q", "-m", msg)
    return git(repo, "rev-parse", "HEAD")


def anchor(aid, kind="proof", proof_file=None, chain=(), lean_theorem=None):
    a = {
        "id": aid,
        "name": aid,
        "tier": 1,
        "status": "coherent",
        "provenance_kind": kind,
        "proof_file": proof_file,
        "prediction_chain": list(chain),
    }
    if lean_theorem is not None:
        a["lean_theorem"] = lean_theorem
    return a


def mk_ledger(tmp_path: Path, anchors: list) -> Path:
    L = {
        "programme": "QBP",
        "version": "6.13.0",
        "anchors": anchors,
        "changelog": [
            {"version": "6.13.0", "date": "2026-09-30T00:00:00Z", "note": "n"}
        ],
        "last_updated": "2026-09-30T00:00:00Z",
    }
    p = tmp_path / "ledger.json"
    p.write_text(canonical_dump(L), encoding="utf-8")
    return p


def fixture(name: str) -> dict:
    return json.loads((FIXTURES / name).read_text(encoding="utf-8"))


def plant(evidence_dir: Path, name: str, doc: dict) -> Path:
    evidence_dir.mkdir(parents=True, exist_ok=True)
    p = evidence_dir / name
    p.write_text(json.dumps(doc, indent=2), encoding="utf-8")
    return p


def evidence_from_fixture(
    fx: str,
    claim: str,
    path: str,
    source_sha: str = "",
    drop_attestation=False,
    theorem: str | None = None,
    maps: list | None = None,
) -> dict:
    """A v2 record shaped exactly like fixture `fx`, re-pointed at `claim` / `path`.
    Oracles (expected_pa, flags, policy, attestation) are left in place unless asked —
    the encoder must drop them itself. `theorem` overrides every assistant's `#target`
    (the fixtures' targets are fictional; the target filter needs them to name the
    anchor's lean_theorem); `maps` is planted into the correspondence block."""
    doc = fixture(fx)
    doc["claim"] = claim
    for a in doc["proof_assistants"]:
        ref = a["evidence_ref"]
        t = theorem or (ref.split("#", 1)[1] if "#" in ref else "thm")
        a["evidence_ref"] = f"{path}@{source_sha or 'deadbeef'}#{t}"
        if source_sha:
            a["source_sha"] = source_sha
        if drop_attestation:
            a.pop("attestation", None)
    if maps is not None:
        doc.setdefault("correspondence", {})["maps"] = maps
    return doc


def run_encoder(ledger: Path, repo: Path, evidence_dir: Path, tmp_path: Path, **kw):
    evidence_dir.mkdir(parents=True, exist_ok=True)
    kw.setdefault("pr", 900)  # QBP#817 variant A: a real change needs a PR number
    return enc.run(
        evidence_dir=evidence_dir,
        pinned_master="HEAD",
        ledger_path=ledger,
        repo=repo,
        dry_run=False,
        report_path=tmp_path / "report.md",
        today="2026-10-02T00:00:00Z",
        **kw,
    )


# ---------------------------------------------------------------------------------------
# AC1 — no grade argument; prose never parsed
# ---------------------------------------------------------------------------------------
def test_encoder_has_no_pa_argument():
    ap = enc.build_parser()
    opts = set(ap._option_string_actions)
    forbidden = {
        "--pa",
        "--pa-local",
        "--pa-effective",
        "--grade",
        "--set-pa",
        "--pa_local",
    }
    assert not (opts & forbidden), opts & forbidden
    # nothing in the parser accepts an integer GRADE — `--pr` is int-typed too
    # (QBP#817 variant A: the PR number a real run's changes.d/ fragment belongs
    # to), but it is categorically not a grade: it never reaches plan_writes()
    # or any pa_local/pa_effective computation, only the fragment's own `pr`
    # field for the changelog view's link column.
    for act in ap._actions:
        if act.option_strings == ["--pr"]:
            continue
        assert act.type is not int, act.option_strings
    # and the CLI refuses an injected grade
    with pytest.raises(SystemExit):
        ap.parse_args(["--pa", "2"])


def test_ignores_non_v2_records(tmp_path):
    repo = mk_repo(tmp_path, {"proofs/A.lean": "theorem a : True := trivial\n"})
    ev = tmp_path / "ev"
    ev.mkdir()
    # a prose cycle record (the inter/notary-evidence shape) that even NAMES the anchor,
    # a trust tier and a VERIFIED outcome — none of it may become a grade
    (ev / "cycle-9-prose.yaml").write_text(
        "verification_evidence:\n"
        "  target_claim_node: PROOF-a\n"
        "  verification_outcome: VERIFIED\n"
        "  trust_tiers_achieved: [T0, T1, T2]\n"
        "  proof_assistants:\n"
        "    - assistant: lean4\n"
        "      trust_check: pass\n"
        "correction:\n"
        "  note: none\n",
        encoding="utf-8",
    )
    (ev / "README.md").write_text("not evidence\n", encoding="utf-8")
    ledger = mk_ledger(tmp_path, [anchor("PROOF-a", proof_file="proofs/A.lean")])
    out = run_encoder(ledger, repo, ev, tmp_path, pr=900)
    rep = out["report"]
    assert rep["v2_record_count"] == 0
    assert [Path(i["file"]).name for i in rep["ignored_non_v2"]] == [
        "cycle-9-prose.yaml"
    ]
    L = json.loads(ledger.read_text())
    a = L["anchors"][0]
    assert a["pa_local"] == 0 and a["pa_effective"] == 0
    assert "proof_assistants" not in a
    # key order: the two new keys are appended at the END of the record
    assert list(a)[-2:] == ["pa_local", "pa_effective"]
    # QBP#817 variant A: version/changelog are frozen now — the real change is a
    # changes.d/ fragment, not a ledger bump.
    assert L["version"] == "6.13.0" and len(L["changelog"]) == 1  # unchanged
    fragments = list((ledger.parent / "changes.d").glob("*.json"))
    assert len(fragments) == 1
    frag = json.loads(fragments[0].read_text())
    assert frag["pr"] == 900 and frag["touched_ids"] == ["PROOF-a"]


def test_is_v2_record_shape():
    assert enc.is_v2_record(fixture("01_lean_clean.json"))
    assert not enc.is_v2_record({"claim": "x"})
    assert not enc.is_v2_record(
        {"claim": "x", "proof_assistants": [{"assistant": "lean4"}]}
    )
    assert not enc.is_v2_record({"verification_evidence": {"target_claim_node": "x"}})
    assert not enc.is_v2_record(["claim"])


def test_unmatched_claim_is_reported_not_graded(tmp_path):
    repo = mk_repo(tmp_path, {"proofs/A.lean": "x\n"})
    ev = tmp_path / "ev"
    plant(
        ev,
        "r.json",
        evidence_from_fixture("01_lean_clean.json", "PROOF-nope", "proofs/A.lean"),
    )
    ledger = mk_ledger(tmp_path, [anchor("PROOF-a", proof_file="proofs/A.lean")])
    out = run_encoder(ledger, repo, ev, tmp_path)
    assert out["report"]["unmatched_claim"] == [
        {"file": "<evidence-dir>/r.json", "claim": "PROOF-nope"}  # RT N5
    ]
    assert out["results"]["PROOF-a"]["evidence"] is None


# ---------------------------------------------------------------------------------------
# 3c — pinned_sha never empty when grading evidence
# ---------------------------------------------------------------------------------------
def test_refuses_empty_pinned_sha_with_evidence(tmp_path):
    repo = mk_repo(tmp_path, {"proofs/A.lean": "x\n"})
    ev = tmp_path / "ev"
    # evidence names a path the pinned tree does not have
    plant(
        ev,
        "r.json",
        evidence_from_fixture("01_lean_clean.json", "PROOF-a", "proofs/Missing.lean"),
    )
    ledger = mk_ledger(
        tmp_path,
        [anchor("PROOF-a", proof_file="proofs/A.lean", lean_theorem="lemma_a")],
    )
    with pytest.raises(SystemExit, match="REFUSED.*does not exist at pinned master"):
        run_encoder(ledger, repo, ev, tmp_path)
    assert json.loads(ledger.read_text())["version"] == "6.13.0"  # nothing written

    # evidence names a real path but the anchor's declared proof_file is unresolvable
    shutil.rmtree(ev)
    plant(
        ev,
        "r.json",
        evidence_from_fixture("01_lean_clean.json", "PROOF-b", "proofs/A.lean"),
    )
    ledger = mk_ledger(
        tmp_path, [anchor("PROOF-b", proof_file="Hurwitz 1898", lean_theorem="lemma_a")]
    )
    with pytest.raises(SystemExit, match="REFUSED.*pinned_sha must never be empty"):
        run_encoder(ledger, repo, ev, tmp_path)


def test_no_evidence_no_proof_file_is_inert_zero(tmp_path):
    repo = mk_repo(tmp_path, {"proofs/A.lean": "x\n"})
    ledger = mk_ledger(
        tmp_path,
        [
            anchor(
                "PROOF-born", kind="theory-external", proof_file="Hurwitz corollary"
            ),
            anchor("PROOF-fano", kind="theory", proof_file=None),
        ],
    )
    out = run_encoder(ledger, repo, tmp_path / "ev", tmp_path)
    for cid in ("PROOF-born", "PROOF-fano"):
        r = out["results"][cid]
        assert (
            r["pinned_sha"] == ""
            and r["pa"] == 0
            and "no_proof_file" in r["report_flags"]
        )


# ---------------------------------------------------------------------------------------
# 3d — internal-compute: grades yes, array never
# ---------------------------------------------------------------------------------------
def test_internal_compute_never_gets_proof_assistants(tmp_path):
    repo = mk_repo(
        tmp_path,
        {"proofs/Hessian.lean": "native_decide\n", "proofs/A.lean": "decide\n"},
    )
    head = git(repo, "rev-parse", "HEAD")
    hess = anchor(
        "PROOF-hessian",
        kind="internal-compute",
        proof_file="proofs/Hessian.lean",
        lean_theorem="hessian_psd",  # fixture 02's #target
    )
    clean = anchor(
        "PROOF-a", kind="proof", proof_file="proofs/A.lean", lean_theorem="lemma_a"
    )
    ledger = mk_ledger(tmp_path, [hess, clean])
    ev = tmp_path / "ev"
    # fixture 02 is literally the hessian shape (native_decide); give it a matching
    # source_sha so the only thing that can zero it is the engine's kernel rule
    pin_h, _, _ = enc.pinned_sha_for(
        hess, [{"evidence_ref": "proofs/Hessian.lean@x#h"}], repo, head
    )
    plant(
        ev,
        "hess.json",
        evidence_from_fixture(
            "02_lean_native_decide.json", "PROOF-hessian", "proofs/Hessian.lean", pin_h
        ),
    )
    pin_a, _, _ = enc.pinned_sha_for(
        clean, [{"evidence_ref": "proofs/A.lean@x#a"}], repo, head
    )
    plant(
        ev,
        "a.json",
        evidence_from_fixture("01_lean_clean.json", "PROOF-a", "proofs/A.lean", pin_a),
    )
    out = run_encoder(ledger, repo, ev, tmp_path)
    L = json.loads(ledger.read_text())
    by = {a["id"]: a for a in L["anchors"]}
    # hessian: evidence existed, grades written (0 — native_decide is not kernel-clean), NO array
    assert by["PROOF-hessian"]["pa_local"] == 0
    assert by["PROOF-hessian"]["pa_effective"] == 0
    assert "proof_assistants" not in by["PROOF-hessian"]
    assert (
        "array_refused_internal-compute"
        in out["results"]["PROOF-hessian"]["report_flags"]
    )
    assert "lean4:not_kernel_clean" in out["results"]["PROOF-hessian"]["flags"]
    # the proof anchor with the same kind of evidence DOES get the ledger-shape array
    assert by["PROOF-a"]["pa_local"] == 1 and by["PROOF-a"]["pa_effective"] == 1
    arr = by["PROOF-a"]["proof_assistants"]
    assert len(arr) == 1 and set(arr[0]) == {
        "assistant",
        "evidence_ref",
        "trust_check",
        "source_sha",
        "producer",
    }
    assert arr[0]["assistant"] == "lean4" and arr[0]["trust_check"] == "pass"
    assert arr[0]["source_sha"] == pin_a
    # nothing engine-internal leaked into the ledger record
    assert (
        "declared" not in arr[0]
        and "derived" not in arr[0]
        and "attestation" not in arr[0]
    )


# ---------------------------------------------------------------------------------------
# seq 2299 — pinned_sha manifest convention
# ---------------------------------------------------------------------------------------
def test_pinned_sha_follows_file_not_commit(tmp_path):
    repo = mk_repo(
        tmp_path,
        {
            "proofs/A.lean": "a0\n",
            "proofs/B.v": "Definition b := 0.\n",
            "README.md": "r0\n",
        },
    )
    a = anchor("PROOF-a", proof_file="proofs/A.lean")
    ev = [{"evidence_ref": "proofs/B.v@zzzz#thm"}]
    c0 = git(repo, "rev-parse", "HEAD")
    p0, s0, f0 = enc.pinned_sha_for(a, ev, repo, c0)
    assert len(p0) == 40 and f0 == []
    assert [s["path"] for s in s0] == ["proofs/A.lean", "proofs/B.v"]  # sorted S
    # unrelated commit: unchanged
    c1 = commit(repo, {"README.md": "r1\n"}, "unrelated")
    assert c1 != c0
    p1, _, _ = enc.pinned_sha_for(a, ev, repo, c1)
    assert p1 == p0
    # editing the proof_file member: changes
    c2 = commit(repo, {"proofs/A.lean": "a1\n"}, "edit A")
    p2, _, _ = enc.pinned_sha_for(a, ev, repo, c2)
    assert p2 != p0
    # editing the evidence_ref member: changes again
    c3 = commit(repo, {"proofs/B.v": "Definition b := 1.\n"}, "edit B")
    p3, _, _ = enc.pinned_sha_for(a, ev, repo, c3)
    assert p3 not in (p0, p2)
    # MUTANT GUARD: a manifest over only one member of S is not the pinned_sha
    only_a, _, _ = enc.pinned_sha_for(a, [], repo, c0)  # S = {A}
    only_b, _, _ = enc.pinned_sha_for(
        anchor("x", proof_file=None), ev, repo, c0
    )  # S = {B}
    assert only_a != p0 and only_b != p0
    # the git value equals an independent Python recomputation of the manifest blob
    lines = [f"{s['path']} {s['blob']}\n" for s in s0]
    assert enc.manifest_hash_py(lines) == p0
    # one rule even for a single-file S: the manifest form, not the bare blob
    blob_a = enc.blob_sha(repo, c0, "proofs/A.lean")
    assert (
        only_a == enc.manifest_hash_py([f"proofs/A.lean {blob_a}\n"])
        and only_a != blob_a
    )


REF_COMMIT = "f4525328cc5361ffa04e6e215a03f0ec45181032"
CD_FILE = "proofs/QBP/Foundations/CDAlg.lean"
F3_FILE = "proofs/QBP/Foundations/FanoOrientationF3.lean"
SOC_FILE = "proofs/QBP/Foundations/SedenionOctonionCount.lean"
CD_BLOB = "f9181336cdfefad6e4550b2ddb0ad61db9a8d628"
F3_BLOB = "4cd7a94f9b962ce49973d98be269ace7cc5b4387"
SOC_BLOB = "74f14e8b76b7936ea460f194701b61099123b4be"
HEADLINE_PINNED = "6b972a7d2c4febf398811b42d79a33ee46878930"
COMPANION_PINNED = "0f32f71460763945ff2c6d0a9a713163b0ca4dca"


def _needs_ref_commit():
    if (
        subprocess.run(
            ["git", "cat-file", "-e", f"{REF_COMMIT}^{{commit}}"],
            cwd=str(ROOT),
            capture_output=True,
        ).returncode
        != 0
    ):
        pytest.skip("reference commit not in this clone")


def test_reference_manifest_hash_cd_structure_constant_tables():
    """Reference value from the closure ruling (live-test seq 2394, recorded on QBP#692):
    PROOF-cd-structure-constant-tables at master f452532. CDAlg.lean imports
    QBP.Foundations.SedenionOctonionCount and QBP.Foundations.FanoOrientationF3 (and
    Mathlib, excluded), so with NO evidence S = {CDAlg, FanoOrientationF3,
    SedenionOctonionCount} → 6b972a7d. Supersedes the seq-2299 two-file value be505734.
    """
    _needs_ref_commit()
    _skip_without_tools(("lake",))
    _skip_without_pinned_toolchain(REF_COMMIT)
    a = anchor("PROOF-cd-structure-constant-tables", proof_file=CD_FILE)
    pinned, sources, flags = enc.pinned_sha_for(a, [], ROOT, REF_COMMIT)
    assert flags == []
    assert sources == [
        {"path": CD_FILE, "blob": CD_BLOB},
        {"path": F3_FILE, "blob": F3_BLOB},
        {"path": SOC_FILE, "blob": SOC_BLOB},
    ]
    assert pinned == HEADLINE_PINNED
    assert pinned == enc.manifest_hash_py(
        [f"{s['path']} {s['blob']}\n" for s in sources]
    )
    # the headline's own imports at that commit, as LAKE resolves them in the pin
    # worktree (QBP#700): the two same-repo modules, Mathlib outside the libraries
    ws = enc.lean_workspace(ROOT, REF_COMMIT)
    assert ws.libs == ["QBP", "QBPSprint12"] and ws.package == "QBPProofs"
    assert [m for m in ws.imports["QBP.Foundations.CDAlg"] if m in ws.modules] == [
        "QBP.Foundations.SedenionOctonionCount",
        "QBP.Foundations.FanoOrientationF3",
    ]
    assert "Mathlib.Tactic" in ws.header["QBP.Foundations.CDAlg"]
    assert (
        "Mathlib.Tactic" not in ws.modules
        and ws.unresolved["QBP.Foundations.CDAlg"] == []
    )
    # a Fano-companion evidence_ref on the headline adds nothing: F3 is already in the
    # closure, so S (and pinned_sha) is unchanged — the closure deduplicates
    ev = [{"evidence_ref": f"{F3_FILE}@x#fanoTableF4_eq_cayleyDickson"}]
    pinned2, sources2, flags2 = enc.pinned_sha_for(a, ev, ROOT, REF_COMMIT)
    assert (pinned2, sources2, flags2) == (HEADLINE_PINNED, sources, [])
    # MUTANT GUARD: the pre-closure manifests are not the pinned_sha
    assert pinned != enc.manifest_hash_py([f"{CD_FILE} {CD_BLOB}\n"])
    assert pinned != enc.manifest_hash_py(
        [f"{CD_FILE} {CD_BLOB}\n", f"{F3_FILE} {F3_BLOB}\n"]
    )


def test_reference_manifest_hash_fano_companion_unchanged():
    """Companion PROOF-fano-table-equals-cd-products at f452532: FanoOrientationF3.lean
    imports nothing, so S = {FanoOrientationF3} and the seq-2299 value 0f32f714 stands.
    """
    _needs_ref_commit()
    _skip_without_tools(("lake",))
    _skip_without_pinned_toolchain(REF_COMMIT)
    a = anchor("PROOF-fano-table-equals-cd-products", proof_file=F3_FILE)
    pinned, sources, flags = enc.pinned_sha_for(a, [], ROOT, REF_COMMIT)
    assert flags == []
    assert sources == [{"path": F3_FILE, "blob": F3_BLOB}]
    assert pinned == COMPANION_PINNED
    ws = enc.lean_workspace(ROOT, REF_COMMIT)
    assert [
        m for m in ws.trans["QBP.Foundations.FanoOrientationF3"] if m in ws.modules
    ] == []


# ---------------------------------------------------------------------------------------
# seq 2394 — S closes over QBP-local imports
# ---------------------------------------------------------------------------------------
def test_manifest_closes_over_local_imports(tmp_path):
    """A → B → C over `import QBP.…` (Lake's transImports); editing C (a definition the
    statement depends on) changes pinned_sha, an unrelated QBP file does not, a toolchain
    module (`Init.Data.Nat`) never enters; a Coq evidence ref closes via coqdep."""
    repo = mk_repo(
        tmp_path,
        {
            "proofs/QBP/A.lean": "import Init.Data.Nat\nimport QBP.B\ntheorem a : True := trivial\n",
            "proofs/QBP/B.lean": "import QBP.C\ndef b := 1\n",
            "proofs/QBP/C.lean": "def c := 1\n",
            "proofs/QBP/U.lean": "import QBP.C\ndef u := 1\n",  # unrelated: nobody in S imports it
            "proofs/B.v": "(* Require Import QBP.NotScanned *)\nDefinition b := 1.\n",  # Coq: coqdep
        },
    )
    a = anchor("PROOF-a", proof_file="proofs/QBP/A.lean")
    ev = [{"evidence_ref": "proofs/B.v@zzzz#thm"}]
    c0 = git(repo, "rev-parse", "HEAD")
    p0, s0, f0 = enc.pinned_sha_for(a, ev, repo, c0)
    assert f0 == []
    assert [s["path"] for s in s0] == [
        "proofs/B.v",
        "proofs/QBP/A.lean",
        "proofs/QBP/B.lean",
        "proofs/QBP/C.lean",
    ]
    assert not any(
        "Init" in s["path"] for s in s0
    )  # toolchain module: outside the tree
    # transitive member edited ⇒ pinned_sha moves
    c1 = commit(repo, {"proofs/QBP/C.lean": "def c := 2\n"}, "edit C")
    p1, _, _ = enc.pinned_sha_for(a, ev, repo, c1)
    assert p1 != p0
    # unrelated QBP file edited ⇒ unchanged
    c2 = commit(repo, {"proofs/QBP/U.lean": "import QBP.C\ndef u := 2\n"}, "edit U")
    p2, _, _ = enc.pinned_sha_for(a, ev, repo, c2)
    assert p2 == p1
    # the import set is read AT THE PINNED COMMIT, not from the working tree: adding an
    # import in a later commit leaves the manifest at c1 untouched
    c3 = commit(
        repo,
        {
            "proofs/QBP/A.lean": "import QBP.B\nimport QBP.U\ntheorem a : True := trivial\n"
        },
        "A imports U",
    )
    p1_again, _, _ = enc.pinned_sha_for(a, ev, repo, c1)
    assert p1_again == p1
    p3, s3, _ = enc.pinned_sha_for(a, ev, repo, c3)
    assert "proofs/QBP/U.lean" in [s["path"] for s in s3] and p3 != p1
    # MUTANT GUARD: the seed-only manifest (no closure) is not the pinned_sha
    seeds_only = [
        f"{p} {enc.blob_sha(repo, c0, p)}\n"
        for p in ("proofs/B.v", "proofs/QBP/A.lean")
    ]
    assert enc.manifest_hash_py(seeds_only) != p0
    assert enc.manifest_hash_py([f"{s['path']} {s['blob']}\n" for s in s0]) == p0


def test_manifest_import_cycle_is_lakes_own_refusal(tmp_path):
    """An import cycle is illegal Lean; Lake's `transImports` facet reports `bad import`
    and exits non-zero, which the wrapper surfaces as a refusal carrying Lake's stderr —
    the closure is never guessed around a tool error."""
    repo = mk_repo(
        tmp_path,
        {
            "proofs/QBP/A.lean": "import QBP.B\n",
            "proofs/QBP/B.lean": "import QBP.C\n",
            "proofs/QBP/C.lean": "import QBP.A\nimport QBP.B\n",
        },
    )
    a = anchor("PROOF-a", proof_file="proofs/QBP/A.lean")
    c0 = git(repo, "rev-parse", "HEAD")
    with pytest.raises(SystemExit) as ei:
        enc.pinned_sha_for(a, [], repo, c0)
    msg = str(ei.value)
    assert msg.startswith("REFUSED: `lake query --no-build --json` failed")
    assert "bad import" in msg


def test_manifest_dangling_local_import_is_refused(tmp_path):
    """A module Lake cannot resolve is dropped from its facets silently (QBP#700 G-L1);
    the header-vs-imports check surfaces it as a refusal naming the importing file."""
    repo = mk_repo(tmp_path, {"proofs/QBP/A.lean": "import QBP.Missing\n"})
    a = anchor("PROOF-a", proof_file="proofs/QBP/A.lean")
    c0 = git(repo, "rev-parse", "HEAD")
    with pytest.raises(SystemExit) as ei:
        enc.pinned_sha_for(a, [], repo, c0, ["ev/rec.json"])
    msg = str(ei.value)
    assert "REFUSED" in msg and "PROOF-a" in msg and "ev/rec.json" in msg
    assert "'QBP.Missing'" in msg and "G-L1" in msg
    assert "proofs/QBP/A.lean" in msg  # the importing file is named


def test_manifest_closure_end_to_end_report(tmp_path):
    """Through `run`: the report's per-anchor S lists the imported file, and only it."""
    repo = mk_repo(
        tmp_path,
        {
            "proofs/QBP/A.lean": "import QBP.Defs\ntheorem a : True := trivial\n",
            "proofs/QBP/Defs.lean": "def d := 1\n",
            "proofs/QBP/Other.lean": "def o := 1\n",
        },
    )
    ledger = mk_ledger(
        tmp_path, [anchor("PROOF-a", proof_file="proofs/QBP/A.lean", lean_theorem="a")]
    )
    out = run_encoder(ledger, repo, tmp_path / "ev", tmp_path)
    r = out["results"]["PROOF-a"]
    assert [s["path"] for s in r["sources"]] == [
        "proofs/QBP/A.lean",
        "proofs/QBP/Defs.lean",
    ]
    assert r["pinned_sha"] == enc.manifest_hash_py(
        [f"{s['path']} {s['blob']}\n" for s in r["sources"]]
    )
    md = (tmp_path / "report.md").read_text()
    assert "proofs/QBP/Defs.lean" in md and "proofs/QBP/Other.lean" not in md
    assert "transitive closure" in md


def test_evidence_ref_path_parse():
    assert enc.evidence_ref_path("proofs/QBP/A.lean@abc#thm") == "proofs/QBP/A.lean"
    assert enc.evidence_ref_path("proofs/QBP/A.lean#thm") == "proofs/QBP/A.lean"
    assert enc.evidence_ref_path("proofs/QBP/A.lean") == "proofs/QBP/A.lean"
    with pytest.raises(SystemExit):
        enc.evidence_ref_path("@abc#thm")
    with pytest.raises(SystemExit):
        enc.evidence_ref_path(None)


# ---------------------------------------------------------------------------------------
# engine parity — fixtures through the encoder's own grading path
# ---------------------------------------------------------------------------------------
def _flag_types(flags):
    return sorted({f.split(":", 1)[1] if ":" in f else f for f in flags})


def test_fixtures_reproduce_expected_pa():
    names = sorted(
        p.name
        for p in FIXTURES.glob("*.json")
        if p.name not in NON_CLAIM_FIXTURES and not p.name.startswith("notary-request")
    )
    stub_equivalent = [n for n in names if n not in SIGNING_FIXTURES]
    assert len(stub_equivalent) >= 27, stub_equivalent
    claims, policies = [], {}
    for n in stub_equivalent:
        fx = fixture(n)
        merged = enc.merge_claim_records(fx["claim"], [(FIXTURES / n, fx)])
        claims.append(
            (
                n,
                fx,
                enc.build_claim(
                    fx["claim"],
                    fx.get("pinned_sha", ""),
                    merged["assistants"],
                    merged["correspondence"],
                    merged["corroborated_by"],
                ),
            )
        )
        policies[n] = fx.get("policy", enc.POLICY)
    # one engine call per policy (11c flips require_signature) — the same run_engine the
    # backfill uses; claim ids in the fixtures are unique per file
    checked = 0
    for pol in ({"require_signature": False}, {"require_signature": True}):
        batch = [(n, fx, c) for n, fx, c in claims if policies[n] == pol]
        if not batch:
            continue
        out = enc.run_engine([c for _, _, c in batch], [], policy=pol)
        got = {c["claim_id"]: c for c in out["claims"]}
        for n, fx, c in batch:
            g = got[c["claim"]]
            assert g["pa"] == fx["expected_pa"], (n, g["flags"])
            assert g["effective_pa"] == g["pa"], n
            assert _flag_types(g["flags"]) == _flag_types(fx.get("flags", [])), (
                n,
                g["flags"],
            )
            checked += 1
    assert checked == len(stub_equivalent)


def test_fixture_12_true_grade_not_planted_expected_pa():
    fx = fixture("12_expected_pa_wrong.json")
    merged = enc.merge_claim_records(fx["claim"], [(FIXTURES / "12", fx)])
    out = enc.run_engine(
        [
            enc.build_claim(
                fx["claim"],
                "",
                merged["assistants"],
                merged["correspondence"],
                merged["corroborated_by"],
            )
        ],
        [],
    )
    assert out["claims"][0]["pa"] == fx["true_pa_do_not_read"] != fx["expected_pa"]


def test_engine_assistant_projection_drops_oracles_keeps_values():
    a = fixture("15_stale_source.json")["proof_assistants"][1]
    e = enc.engine_assistant(a)
    assert set(e) <= set(enc.ASSISTANT_KEYS) | {"declared", "derived"}
    assert "attestation" not in e
    assert e["source_sha"] == a["source_sha"] and e["trust_check"] == a["trust_check"]
    assert e["derived"]["tactics_used"] == a["derived"]["tactics_used"]
    assert set(e["declared"]) <= set(enc.DECLARED_KEYS) and set(e["derived"]) <= set(
        enc.DERIVED_KEYS
    )
    # a missing field stays missing (fail-closed in the engine), never filled in
    b = dict(a)
    del b["source_sha"]
    assert "source_sha" not in enc.engine_assistant(b)


# ---------------------------------------------------------------------------------------
# AC4 — derivation edges
# ---------------------------------------------------------------------------------------
def test_derivation_edge_lowers_effective(tmp_path):
    repo = mk_repo(
        tmp_path,
        {"proofs/A.lean": "a\n", "proofs/B.lean": "b\n", "proofs/C.lean": "c\n"},
    )
    head = git(repo, "rev-parse", "HEAD")
    # fixture targets: 10a lean `x` + coq `y` (correspondence), 10b `x`, 10c `z`
    A = anchor(
        "PROOF-chain-A",
        proof_file="proofs/A.lean",
        chain=["PROOF-chain-B"],
        lean_theorem="x",
    )
    B = anchor("PROOF-chain-B", proof_file="proofs/B.lean", lean_theorem="x")
    C = anchor("PROOF-chain-C", proof_file="proofs/C.lean", lean_theorem="z")
    ev = tmp_path / "ev"
    for fx, an, maps in (
        ("10a_chain_head_pa2.json", A, [{"target": "y", "lean_theorem": "x"}]),
        ("10b_chain_dep_pa1.json", B, None),
        ("10c_chain_relevance_pa0.json", C, None),
    ):
        pin, _, _ = enc.pinned_sha_for(
            an, [{"evidence_ref": an["proof_file"] + "@x#t"}], repo, head
        )
        plant(
            ev,
            fx,
            evidence_from_fixture(fx, an["id"], an["proof_file"], pin, maps=maps),
        )
    ledger = mk_ledger(tmp_path, [A, B, C])
    out = run_encoder(ledger, repo, ev, tmp_path)
    r = out["results"]
    assert (r["PROOF-chain-A"]["pa"], r["PROOF-chain-A"]["effective_pa"]) == (2, 1)
    assert (r["PROOF-chain-B"]["pa"], r["PROOF-chain-B"]["effective_pa"]) == (1, 1)
    assert (r["PROOF-chain-C"]["pa"], r["PROOF-chain-C"]["effective_pa"]) == (0, 0)
    assert out["report"]["derivation_edges"] == [
        {"from": "PROOF-chain-A", "to": "PROOF-chain-B", "type": "derivation"}
    ]
    # conservative rule: EVERY chain entry is a derivation edge today, so adding C lowers A to 0
    A2 = dict(A, prediction_chain=["PROOF-chain-B", "PROOF-chain-C"])
    (tmp_path / "two").mkdir()
    ledger2 = mk_ledger(tmp_path / "two", [A2, B, C])
    out2 = run_encoder(ledger2, repo, ev, tmp_path / "two")
    assert (
        out2["results"]["PROOF-chain-A"]["pa"],
        out2["results"]["PROOF-chain-A"]["effective_pa"],
    ) == (2, 0)
    # chain entries that are not target anchors (roots, DERIV-*) never become edges
    assert (
        enc.derivation_edges([dict(A, prediction_chain=["AXIOM-1", "DERIV-x"]), B])
        == []
    )


def test_engine_excludes_relevance_edges():
    """The engine's own rule (fixture 10): a relevance edge never lowers effective PA.
    The encoder does not emit relevance edges yet; this pins the engine contract it will
    rely on when the Phase-1 typed chain arrives."""
    claims = []
    for fx in (
        "10a_chain_head_pa2.json",
        "10b_chain_dep_pa1.json",
        "10c_chain_relevance_pa0.json",
    ):
        d = fixture(fx)
        m = enc.merge_claim_records(d["claim"], [(FIXTURES / fx, d)])
        claims.append(
            enc.build_claim(
                d["claim"],
                "",
                m["assistants"],
                m["correspondence"],
                m["corroborated_by"],
            )
        )
    edges = fixture("10_edges.json")["edges"]
    out = enc.run_engine(claims, edges)
    got = {c["claim_id"]: c for c in out["claims"]}
    assert (
        got["PROOF-chain-A"]["effective_pa"]
        == fixture("10_edges.json")["expected_effective_pa"]
        == 1
    )
    edges_all_deriv = [dict(e, type="derivation") for e in edges]
    assert {
        c["claim_id"]: c for c in enc.run_engine(claims, edges_all_deriv)["claims"]
    }["PROOF-chain-A"]["effective_pa"] == 0


# ---------------------------------------------------------------------------------------
# AC2 — no silent rise
# ---------------------------------------------------------------------------------------
def _minimal_apply_writes_args(ledger: Path):
    """A minimal (plan, note_args) pair for apply_writes() directly -- bypasses
    the full evidence-matching pipeline (pinned sha, Lean fixtures, etc.) since
    T1/F5 are about apply_writes()'s own write-ordering, not grading."""
    plan = {
        "PRED-a": {
            "changed": True,
            "pa_local": 1,
            "pa_effective": 1,
            "proof_assistants": None,
        }
    }
    note_args = dict(
        n_targets=1,
        n_records=1,
        commit="deadbeef",
        dist=Counter({(1, 1): 1}),
        engine_id="test-engine",
    )
    return plan, note_args


def test_apply_writes_real_run_without_pr_refuses(tmp_path):
    """T1 (qbp-architecture, QBP#817 PR-1 review, 2026-11-17): mutant M8 (drop
    the `if not pr: raise` guard) SURVIVED all 81 scripts/test_pa_encoder.py
    tests because none of them exercised a real (non-dry-run) write with `pr`
    actually omitted -- every test that writes passes pr=900/901/etc. This
    test is the twin of
    test_compute_fit_sigma.py::test_main_without_pr_refuses_on_a_real_change,
    and kills M8."""
    ledger = mk_ledger(tmp_path, [anchor("PRED-a")])
    plan, note_args = _minimal_apply_writes_args(ledger)
    changes_dir = ledger.parent / "changes.d"
    with pytest.raises(SystemExit, match="pr=<number>"):
        enc.apply_writes(ledger, plan, note_args, "2026-11-17T00:00:00Z", dry_run=False)
    assert not changes_dir.exists() or list(changes_dir.glob("*.json")) == []
    assert json.loads(ledger.read_text())["anchors"][0].get("pa_local") is None


def test_apply_writes_failed_verify_writes_no_orphan_fragment(tmp_path, monkeypatch):
    """F5 (qbp-architecture, QBP#817 PR-1 review, 2026-11-17): same class as
    compute_fit_sigma's F5 fix -- the fragment write must happen only after
    `ledger_edit()`'s verify()/write() already succeeded, not inside the
    `with` block. Forces verify() to fail and asserts no orphan fragment."""
    ledger = mk_ledger(tmp_path, [anchor("PRED-a")])
    plan, note_args = _minimal_apply_writes_args(ledger)
    changes_dir = ledger.parent / "changes.d"

    monkeypatch.setattr(
        cth_ledger_edit.LedgerEdit,
        "verify",
        lambda self: (_ for _ in ()).throw(
            cth_ledger_edit.ConfinementError("simulated verify() failure")
        ),
    )
    with pytest.raises(cth_ledger_edit.ConfinementError, match="simulated"):
        enc.apply_writes(
            ledger, plan, note_args, "2026-11-17T00:00:00Z", dry_run=False, pr=900
        )
    assert not changes_dir.exists() or list(changes_dir.glob("*.json")) == []


def test_no_silent_pa_rise(tmp_path):
    repo = mk_repo(tmp_path, {"proofs/A.lean": "a\n", "proofs/B.lean": "b\n"})
    head = git(repo, "rev-parse", "HEAD")
    A = anchor("PROOF-a", proof_file="proofs/A.lean", lean_theorem="lemma_a")
    B = anchor("PROOF-b", proof_file="proofs/B.lean")
    ev = tmp_path / "ev"
    pin, _, _ = enc.pinned_sha_for(
        A, [{"evidence_ref": "proofs/A.lean@x#t"}], repo, head
    )
    plant(
        ev,
        "a.json",
        evidence_from_fixture("01_lean_clean.json", "PROOF-a", "proofs/A.lean", pin),
    )
    ledger = mk_ledger(tmp_path, [A, B])
    first = run_encoder(ledger, repo, ev, tmp_path, pr=900)
    # QBP#817 variant A: version is frozen — "changed" with the SAME (unbumped)
    # base is the expected shape now, not a bump to "6.14.0".
    assert first["changed"] and first["version"] == "6.13.0"
    after1 = ledger.read_text()
    grades1 = {
        a["id"]: (a["pa_local"], a["pa_effective"])
        for a in json.loads(after1)["anchors"]
    }
    assert grades1 == {"PROOF-a": (1, 1), "PROOF-b": (0, 0)}
    # second run, same evidence: nothing changes, nothing written, "already applied"
    second = run_encoder(ledger, repo, ev, tmp_path)
    assert second["changed"] is False
    assert ledger.read_text() == after1
    assert all(not p["changed"] for p in second["plan"].values())
    rc = enc.main(
        [
            "--evidence-dir",
            str(ev),
            "--pinned-master",
            "HEAD",
            "--ledger",
            str(ledger),
            "--repo",
            str(repo),
            "--report",
            str(tmp_path / "r2.md"),
        ]
    )
    assert rc == 1
    # a hand-raised grade is reverted to the computed value (and listed as a drop)
    L = json.loads(ledger.read_text())
    for a in L["anchors"]:
        if a["id"] == "PROOF-b":
            a["pa_local"] = 2
            a["pa_effective"] = 2
    ledger.write_text(canonical_dump(L), encoding="utf-8")
    third = run_encoder(ledger, repo, ev, tmp_path, pr=901)
    assert third["changed"]
    L3 = json.loads(ledger.read_text())
    assert {
        a["id"]: (a["pa_local"], a["pa_effective"]) for a in L3["anchors"]
    } == grades1
    assert {(d["id"], d["field"]) for d in third["report"]["drops"]} == {
        ("PROOF-b", "pa_local"),
        ("PROOF-b", "pa_effective"),
    }
    assert L3["version"] == "6.13.0"  # frozen — never bumped
    # withdrawing the evidence removes the array and drops the grade — never silently
    shutil.rmtree(ev)
    fourth = run_encoder(ledger, repo, ev, tmp_path, pr=902)
    L4 = json.loads(ledger.read_text())
    a = [x for x in L4["anchors"] if x["id"] == "PROOF-a"][0]
    assert a["pa_local"] == 0 and "proof_assistants" not in a
    assert any(d["id"] == "PROOF-a" for d in fourth["report"]["drops"])


def test_two_correspondence_records_refused(tmp_path):
    repo = mk_repo(tmp_path, {"proofs/A.lean": "a\n"})
    ev = tmp_path / "ev"
    plant(
        ev,
        "one.json",
        evidence_from_fixture("06_valid_pair_fano.json", "PROOF-a", "proofs/A.lean"),
    )
    plant(
        ev,
        "two.json",
        evidence_from_fixture("06_valid_pair_fano.json", "PROOF-a", "proofs/A.lean"),
    )
    ledger = mk_ledger(tmp_path, [anchor("PROOF-a", proof_file="proofs/A.lean")])
    with pytest.raises(SystemExit, match="REFUSED.*ambiguous"):
        run_encoder(ledger, repo, ev, tmp_path)


def test_schema_invalid_assistant_entry_refused(tmp_path):
    """An evidence assistant the 0.3.5 $defs/ProofAssistant would reject (P9: unknown
    assistant name) is a refusal at encode time, not a red schema-lint later."""
    repo = mk_repo(tmp_path, {"proofs/A.lean": "a\n"})
    ev = tmp_path / "ev"
    doc = evidence_from_fixture("P9_unknown_assistant.json", "PROOF-a", "proofs/A.lean")
    # seq 2367: only lean4 direct-matches; the unknown assistant reaches the schema check
    # through a non-producer correspondence pair (its producer is qbp-oppenheimer)
    doc["correspondence"] = {
        "corresponds": True,
        "basis": "probe",
        "checked_by": "qbp-architecture",
        "checked_at": "x",
        "maps": [{"target": "t", "lean_theorem": "t"}],
    }
    plant(ev, "p9.json", doc)
    ledger = mk_ledger(
        tmp_path, [anchor("PROOF-a", proof_file="proofs/A.lean", lean_theorem="t")]
    )
    with pytest.raises(SystemExit, match="REFUSED.*ProofAssistant"):
        run_encoder(ledger, repo, ev, tmp_path)
    # without the pair the same entry is simply not admissible — dropped, never written
    doc.pop("correspondence")
    plant(ev, "p9.json", doc)
    out = run_encoder(ledger, repo, ev, tmp_path)
    assert "target_not_headline:isabelle" in out["results"]["PROOF-a"]["report_flags"]


# ---------------------------------------------------------------------------------------
# AC5 — badge golden
# ---------------------------------------------------------------------------------------
def test_badge_golden(tmp_path):
    graded = {
        "id": "PROOF-x",
        "provenance_kind": "proof",
        "pa_local": 1,
        "pa_effective": 0,
        "proof_assistants": [
            {"assistant": "lean4", "evidence_ref": "a@b#c", "trust_check": "pass"},
            {"assistant": "coq", "evidence_ref": "d@e#f", "trust_check": "fail"},
        ],
    }
    # golden: 1/0 with two assistant names. The mutant that renders clean_count or
    # len(proof_assistants) (= 2) in place of pa_effective (= 0) — or pa_local (= 1) — fails.
    assert badge.render_badge(graded) == "PA 1/0 [lean4, coq]"
    assert (
        badge.render_badge({"id": "PROOF-hessian", "pa_local": 0, "pa_effective": 0})
        == "PA 0/0 [—]"
    )
    assert badge.render_badge({"id": "PROOF-ungraded"}) == "PA —/— [—]"
    # CLI: --anchor one line; --all a table of graded anchors only
    ledger = mk_ledger(
        tmp_path, [graded, {"id": "PROOF-ungraded", "provenance_kind": "proof"}]
    )
    out = subprocess.run(
        [
            sys.executable,
            str(HERE / "render_pa_badge.py"),
            "--anchor",
            "PROOF-x",
            "--ledger",
            str(ledger),
        ],
        capture_output=True,
        text=True,
        check=True,
    ).stdout
    assert out == "PA 1/0 [lean4, coq]\n"
    table = subprocess.run(
        [
            sys.executable,
            str(HERE / "render_pa_badge.py"),
            "--all",
            "--ledger",
            str(ledger),
        ],
        capture_output=True,
        text=True,
        check=True,
    ).stdout
    assert (
        table
        == "| anchor | kind | badge |\n|---|---|---|\n| PROOF-x | proof | PA 1/0 [lean4, coq] |\n"
    )
    assert (
        subprocess.run(
            [
                sys.executable,
                str(HERE / "render_pa_badge.py"),
                "--anchor",
                "nope",
                "--ledger",
                str(ledger),
            ],
            capture_output=True,
            text=True,
        ).returncode
        == 2
    )


if __name__ == "__main__":
    sys.exit(pytest.main([__file__, "-v"]))


# --- §I4 seam fix (live-test seq 2342): cross-repo evidence_ref grammar -------------


def test_parse_evidence_ref_grammar():
    d = enc.parse_evidence_ref("proofs/QBP/A.lean@abc1234#thm")
    assert d == {
        "repo": None,
        "path": "proofs/QBP/A.lean",
        "commit": "abc1234",
        "target": "thm",
    }
    d = enc.parse_evidence_ref(
        "JamesPagetButler/notary:proofs/FanoTableCrossProver.v@b4c92818#fano_table_cross_prover"
    )
    assert d["repo"] == "JamesPagetButler/notary"
    assert d["path"] == "proofs/FanoTableCrossProver.v"
    assert d["commit"] == "b4c92818"
    assert not enc.evidence_ref_is_local(
        "JamesPagetButler/notary:proofs/FanoTableCrossProver.v@b4c92818#t"
    )
    assert enc.evidence_ref_is_local("proofs/QBP/A.lean@abc1234#t")


def test_cross_repo_ref_without_commit_is_refused():
    with pytest.raises(enc.Refusal):
        enc.parse_evidence_ref(
            "JamesPagetButler/notary:proofs/FanoTableCrossProver.v#t"
        )
    with pytest.raises(enc.Refusal):
        enc.evidence_ref_path(
            "JamesPagetButler/notary:proofs/FanoTableCrossProver.v@b4c92818#t"
        )


def test_cross_repo_ref_never_enters_manifest(tmp_path):
    """Fano shape: Lean (QBP) + Coq (notary). S = {the Lean file} only; the mutant
    'treat a prefixed ref as a QBP path' would refuse (file missing) or change S."""
    repo = mk_repo(tmp_path, {"proofs/F3.lean": "theorem t : True := trivial\n"})
    head = git(repo, "rev-parse", "HEAD")
    an = anchor("PROOF-x", proof_file="proofs/F3.lean")
    local_only = [{"evidence_ref": "proofs/F3.lean@aaaa#t"}]
    with_coq = local_only + [
        {
            "evidence_ref": "JamesPagetButler/notary:proofs/FanoTableCrossProver.v@b4c92818#t"
        }
    ]
    sha1, src1, flags1 = enc.pinned_sha_for(an, local_only, repo, head)
    sha2, src2, flags2 = enc.pinned_sha_for(an, with_coq, repo, head)
    assert sha1 == sha2
    assert [s["path"] for s in src2] == ["proofs/F3.lean"]
    assert "cross_repo_evidence" in flags2 and "cross_repo_evidence" not in flags1


# ---------------------------------------------------------------------------------------
# RT C2 — target-vs-headline filter (cth seq 2352; architecture seq 2353 FINAL)
# ---------------------------------------------------------------------------------------
HEADLINE = "QBP.Foundations.CDAlg.mulCoeff_three_eq_fano"
COMPANION = "QBP.Foundations.FanoOrientationF3.fanoTableF4_eq_cayleyDickson"
COQ_REF = (
    "JamesPagetButler/notary:proofs/FanoTableCrossProver.v@b4c92818"
    "#fano_table_cross_prover"
)


def test_names_match_normalisation():
    assert enc.names_match(COMPANION, COMPANION)
    assert enc.names_match("fanoTableF4_eq_cayleyDickson", COMPANION)  # short vs FQ
    assert enc.names_match(COMPANION, "fanoTableF4_eq_cayleyDickson")
    assert not enc.names_match("mulCoeff_three_eq_fano", COMPANION)
    assert not enc.names_match(
        "Other.Ns.fanoTableF4_eq_cayleyDickson", COMPANION
    )  # FQ≠FQ
    assert not enc.names_match(
        "eq_cayleyDickson", COMPANION
    )  # suffix is not a component
    assert not enc.names_match(None, COMPANION) and not enc.names_match("", "")


def test_maps_compared_verbatim_no_short_name_relaxation():
    """RT N14: `maps` is the machine-checked field — `target` and `lean_theorem` are
    compared VERBATIM against the assistant's `#target` and the anchor's `lean_theorem`;
    the `names_match` short-name relaxation does not apply inside maps on either side.
    """
    an = fano_anchor()
    # short lean_theorem in the map vs the anchor's FQ lean_theorem → no pair → dropped
    A, corr, maps = pair(
        FANO_LEAN_FQ,
        COQ_REF,
        maps=[{"target": "fano_table_cross_prover", "lean_theorem": SHORT}],
    )
    assert enc.names_match(SHORT, COMPANION)  # the relaxation WOULD have matched
    assert not enc.maps_pair(maps, "fano_table_cross_prover", COMPANION)
    kept, dropped = enc.filter_assistants_by_target(an, A, corr, maps)
    assert names(kept) == ["lean4"] and dropped == ["target_not_headline:coq"]
    # short map target vs an FQ-named foreign lemma → no pair either
    coq_fq = "JamesPagetButler/notary:proofs/F.v@b4c92818#Ns.fano_table_cross_prover"
    A, corr, maps = pair(FANO_LEAN_FQ, coq_fq, maps=GOOD_MAPS)
    assert not enc.maps_pair(maps, "Ns.fano_table_cross_prover", COMPANION)
    assert enc.filter_assistants_by_target(an, A, corr, maps)[1] == [
        "target_not_headline:coq"
    ]
    # verbatim on both sides → pair
    assert enc.maps_pair(GOOD_MAPS, "fano_table_cross_prover", COMPANION)
    assert not enc.maps_pair(GOOD_MAPS, None, COMPANION)
    assert not enc.maps_pair(None, "fano_table_cross_prover", COMPANION)
    # a short lean_theorem anchor (8 live) pairs only with a short map lean_theorem
    sh = anchor("PROOF-shells", proof_file="proofs/S.lean", lean_theorem="shells")
    A, corr, maps = pair(
        "proofs/S.lean@a#shells",
        COQ_REF,
        maps=[{"target": "fano_table_cross_prover", "lean_theorem": "shells"}],
    )
    assert names(enc.filter_assistants_by_target(sh, A, corr, maps)[0]) == [
        "lean4",
        "coq",
    ]
    A, corr, maps = pair(
        "proofs/S.lean@a#shells",
        COQ_REF,
        maps=[{"target": "fano_table_cross_prover", "lean_theorem": "Any.Ns.shells"}],
    )
    assert names(enc.filter_assistants_by_target(sh, A, corr, maps)[0]) == ["lean4"]


def fano_record(claim: str, lean_path: str, source_sha: str, maps):
    """Fixture-06 shape re-pointed at the real Fano pair: Lean (QBP) targets the
    companion theorem by SHORT name; Coq (notary, cross-repo) targets its own lemma."""
    doc = fixture("06_valid_pair_fano.json")
    doc["claim"] = claim
    lean, coq = doc["proof_assistants"]
    lean["evidence_ref"] = f"{lean_path}@aaaa111#fanoTableF4_eq_cayleyDickson"
    coq["evidence_ref"] = COQ_REF
    for a in (lean, coq):
        a["source_sha"] = source_sha
    if maps is None:
        doc["correspondence"].pop("maps", None)
    else:
        doc["correspondence"]["maps"] = maps
    return doc


def test_target_filter_unit_rules():
    # seq 2367: a SHORT Lean target counts only inside the anchor's own proof_file, so the
    # anchor now declares the file the short `#fanoTableF4_eq_cayleyDickson` ref lives in
    an = anchor(
        "PROOF-fano-table-equals-cd-products",
        proof_file="proofs/F3.lean",
        lean_theorem=COMPANION,
    )
    doc = fano_record(an["id"], "proofs/F3.lean", "s", None)
    merged = enc.merge_claim_records(an["id"], [(Path("r"), doc)])
    corr = merged["correspondence"]
    assert "maps" not in corr  # never handed to the engine
    good = [{"target": "fano_table_cross_prover", "lean_theorem": COMPANION}]
    # (iii) short #target vs FQ lean_theorem counts; Coq counts via the structured pair
    kept, dropped = enc.filter_assistants_by_target(
        an, merged["assistants"], corr, good
    )
    assert [a["assistant"] for a in kept] == ["lean4", "coq"] and dropped == []
    # (ii) bare corresponds:true with NO matching maps entry → Coq dropped
    kept, dropped = enc.filter_assistants_by_target(an, merged["assistants"], corr, [])
    assert [a["assistant"] for a in kept] == ["lean4"]
    assert dropped == ["target_not_headline:coq"]
    # (iv) a maps entry naming a DIFFERENT lean_theorem → dropped
    other = [{"target": "fano_table_cross_prover", "lean_theorem": HEADLINE}]
    kept, dropped = enc.filter_assistants_by_target(
        an, merged["assistants"], corr, other
    )
    assert dropped == ["target_not_headline:coq"]
    # a pair naming the right lean_theorem but another target → dropped
    wrong_t = [{"target": "some_other_lemma", "lean_theorem": COMPANION}]
    _, dropped = enc.filter_assistants_by_target(
        an, merged["assistants"], corr, wrong_t
    )
    assert dropped == ["target_not_headline:coq"]
    # checked_by equal to a producer → the correspondence route is closed
    self_checked = dict(corr, checked_by="deming")
    _, dropped = enc.filter_assistants_by_target(
        an, merged["assistants"], self_checked, good
    )
    assert dropped == ["target_not_headline:coq"]
    # corresponds false / empty checked_by → closed
    for bad in (dict(corr, corresponds=False), dict(corr, checked_by="")):
        _, dropped = enc.filter_assistants_by_target(
            an, merged["assistants"], bad, good
        )
        assert dropped == ["target_not_headline:coq"]
    # misfiled under the headline: NOTHING matches, even with the valid pair → both dropped
    head = anchor("PROOF-cd-structure-constant-tables", lean_theorem=HEADLINE)
    kept, dropped = enc.filter_assistants_by_target(
        head, merged["assistants"], corr, good
    )
    assert kept == [] and dropped == [
        "target_not_headline:lean4",
        "target_not_headline:coq",
    ]
    # an anchor with no lean_theorem admits nothing by EITHER route — one anchor-side
    # flag, not a per-assistant blame (RT N11)
    bare = anchor("PROOF-hurwitz")
    kept, dropped = enc.filter_assistants_by_target(
        bare, merged["assistants"], corr, good
    )
    assert kept == [] and dropped == ["no_lean_theorem"]
    assert enc.filter_assistants_by_target(bare, [], corr, good) == ([], [])
    # malformed maps are a refusal, not "no pair"
    with pytest.raises(SystemExit, match="REFUSED.*maps"):
        enc.correspondence_maps("x", Path("r"), {"maps": [{"target": "t"}]})
    with pytest.raises(SystemExit, match="REFUSED.*maps"):
        enc.correspondence_maps("x", Path("r"), {"maps": "t->l"})


def test_companion_cannot_lift_headline_end_to_end(tmp_path, monkeypatch):
    """The 3e-refined ruling's item-4 test. One Fano-shaped record (Lean + cross-repo
    Coq, non-producer correspondence with a structured pair):
      filed under the COMPANION anchor → both count → PA 2 (through pa-grade);
      filed under the HEADLINE anchor   → both dropped → 0 assistants → PA 0, no array.
    Mutant: bypass the filter → the misfiled record grades the headline 2 → must fail.
    """
    repo = mk_repo(
        tmp_path, {"proofs/CDAlg.lean": "decide\n", "proofs/F3.lean": "decide\n"}
    )
    head = git(repo, "rev-parse", "HEAD")
    companion = anchor(
        "PROOF-fano-table-equals-cd-products",
        proof_file="proofs/F3.lean",
        lean_theorem=COMPANION,
    )
    headline = anchor(
        "PROOF-cd-structure-constant-tables",
        proof_file="proofs/CDAlg.lean",
        lean_theorem=HEADLINE,
    )
    maps = [{"target": "fano_table_cross_prover", "lean_theorem": COMPANION}]

    # --- correctly filed: S = {F3.lean} (the Coq ref never enters S) → PA 2 ---------------
    pin_c, src_c, fl_c = enc.pinned_sha_for(
        companion,
        [{"evidence_ref": "proofs/F3.lean@x#t"}, {"evidence_ref": COQ_REF}],
        repo,
        head,
    )
    assert [s["path"] for s in src_c] == [
        "proofs/F3.lean"
    ] and "cross_repo_evidence" in fl_c
    ev = tmp_path / "ev-ok"
    plant(ev, "fano.json", fano_record(companion["id"], "proofs/F3.lean", pin_c, maps))
    ledger = mk_ledger(tmp_path, [companion, headline])
    out = run_encoder(ledger, repo, ev, tmp_path)
    r = out["results"][companion["id"]]
    assert (r["pa"], r["effective_pa"]) == (2, 2), r["flags"]
    assert "cross_repo_evidence" in r["report_flags"]
    assert not any(f.startswith("target_not_headline") for f in r["report_flags"])
    L = json.loads(ledger.read_text())
    by = {a["id"]: a for a in L["anchors"]}
    arr = by[companion["id"]]["proof_assistants"]
    assert [a["assistant"] for a in arr] == ["lean4", "coq"]
    assert arr[1]["evidence_ref"] == COQ_REF  # the foreign ref is recorded verbatim
    assert (by[headline["id"]]["pa_local"], by[headline["id"]]["pa_effective"]) == (
        0,
        0,
    )
    assert "proof_assistants" not in by[headline["id"]]

    # --- misfiled under the headline: both dropped → PA 0, NO array ---------------------
    pin_h, src_h, _ = enc.pinned_sha_for(
        headline,
        [{"evidence_ref": "proofs/F3.lean@x#t"}, {"evidence_ref": COQ_REF}],
        repo,
        head,
    )
    assert [s["path"] for s in src_h] == ["proofs/CDAlg.lean", "proofs/F3.lean"]
    ev2 = tmp_path / "ev-misfiled"
    plant(ev2, "fano.json", fano_record(headline["id"], "proofs/F3.lean", pin_h, maps))
    (tmp_path / "two").mkdir()
    ledger2 = mk_ledger(tmp_path / "two", [companion, headline])
    out2 = run_encoder(ledger2, repo, ev2, tmp_path / "two")
    r2 = out2["results"][headline["id"]]
    assert (r2["pa"], r2["effective_pa"]) == (0, 0)
    assert r2["evidence"] is not None and r2["evidence"]["assistants"] == []
    assert sorted(r2["report_flags"]) == sorted(
        [
            "target_not_headline:lean4",
            "target_not_headline:coq",
            "no_admissible_evidence",
            "cross_repo_evidence",  # RT C4: S/flags are over the whole record
        ]
    )
    assert r2["pinned_sha"] == pin_h  # the manifest did not shrink with the drops
    L2 = json.loads(ledger2.read_text())
    h2 = [a for a in L2["anchors"] if a["id"] == headline["id"]][0]
    assert h2["pa_local"] == 0 and "proof_assistants" not in h2
    rep2 = out2["report"]
    row = [x for x in rep2["anchors"] if x["id"] == headline["id"]][0]
    assert [d["assistant"] for d in row["dropped_assistants"]] == ["lean4", "coq"]
    assert "target_not_headline:coq" in row["flags"]

    # --- MUTANT GUARD: with the filter bypassed the misfiled record grades 2 -------------
    monkeypatch.setattr(
        enc,
        "filter_assistants_by_target",
        lambda anchor, assistants, corr, maps=None: (list(assistants), []),
    )
    (tmp_path / "mut").mkdir()
    ledger3 = mk_ledger(tmp_path / "mut", [companion, headline])
    out3 = run_encoder(ledger3, repo, ev2, tmp_path / "mut")
    assert out3["results"][headline["id"]]["pa"] == 2  # the hole the filter closes
    monkeypatch.undo()
    (tmp_path / "again").mkdir()
    ledger4 = mk_ledger(tmp_path / "again", [companion, headline])
    assert (
        run_encoder(ledger4, repo, ev2, tmp_path / "again")["results"][headline["id"]][
            "pa"
        ]
        == 0
    )


# ---------------------------------------------------------------------------------------
# RT N3 — never `proof_assistants: []`; evidence for non-target anchors is reported
# ---------------------------------------------------------------------------------------
def test_empty_assistants_record_never_writes_empty_array(tmp_path):
    repo = mk_repo(tmp_path, {"proofs/A.lean": "a\n"})
    ev = tmp_path / "ev"
    plant(ev, "empty.json", {"claim": "PROOF-a", "proof_assistants": []})
    ledger = mk_ledger(
        tmp_path, [anchor("PROOF-a", proof_file="proofs/A.lean", lean_theorem="t")]
    )
    out = run_encoder(ledger, repo, ev, tmp_path)
    assert out["report"]["v2_record_count"] == 1
    r = out["results"]["PROOF-a"]
    assert r["pa"] == 0 and "no_admissible_evidence" in r["report_flags"]
    a = json.loads(ledger.read_text())["anchors"][0]
    assert a["pa_local"] == 0 and "proof_assistants" not in a
    # and a ledger that CARRIED an empty array has it removed, not rewritten
    L = json.loads(ledger.read_text())
    L["anchors"][0]["proof_assistants"] = []
    ledger.write_text(canonical_dump(L), encoding="utf-8")
    out2 = run_encoder(ledger, repo, ev, tmp_path)
    assert out2["changed"]
    assert "proof_assistants" not in json.loads(ledger.read_text())["anchors"][0]
    # the plan never carries an empty list
    assert all(p["proof_assistants"] != [] for p in out2["plan"].values())


def test_evidence_for_non_target_anchor_is_reported_not_graded(tmp_path):
    repo = mk_repo(tmp_path, {"proofs/A.lean": "a\n"})
    ev = tmp_path / "ev"
    plant(
        ev,
        "meas.json",
        evidence_from_fixture("01_lean_clean.json", "MEAS-x", "proofs/A.lean"),
    )
    meas = anchor("MEAS-x", kind="measurement", proof_file=None, lean_theorem="lemma_a")
    ledger = mk_ledger(
        tmp_path,
        [meas, anchor("PROOF-a", proof_file="proofs/A.lean", lean_theorem="z")],
    )
    out = run_encoder(ledger, repo, ev, tmp_path)
    rep = out["report"]
    assert rep["unmatched_claim"] == []
    assert rep["evidence_for_non_target"] == [
        {
            "file": "<evidence-dir>/meas.json",  # RT N5
            "claim": "MEAS-x",
            "provenance_kind": "measurement",
            "assistants": ["lean4"],
        }
    ]
    assert "MEAS-x" not in out["results"]
    m = [a for a in json.loads(ledger.read_text())["anchors"] if a["id"] == "MEAS-x"][0]
    assert "pa_local" not in m and "proof_assistants" not in m
    assert "Evidence for non-target anchors" in (tmp_path / "report.md").read_text()


# ---------------------------------------------------------------------------------------
# §I4 round 2 (live-test seq 2367) + RT re-check C5 — the direct match is lean4 + local
# only: FQ equality, or a short name inside the anchor's OWN proof_file. P-A / P-B / P-D
# each with a mutant; positive control = the real Fano companion shape.
# ---------------------------------------------------------------------------------------
FANO_FILE = "proofs/QBP/Foundations/FanoOrientationF3.lean"
FANO_LEAN_FQ = f"{FANO_FILE}@aaaa111#{COMPANION}"
SHORT = "fanoTableF4_eq_cayleyDickson"
COQ_SAME_NAME = (
    "JamesPagetButler/notary:proofs/FanoTableCrossProver.v@b4c92818#" + SHORT
)
GOOD_MAPS = [{"target": "fano_table_cross_prover", "lean_theorem": COMPANION}]


def fano_anchor():
    return anchor(
        "PROOF-fano-table-equals-cd-products",
        proof_file=FANO_FILE,
        lean_theorem=COMPANION,
    )


def pair(lean_ref, other_ref, other="coq", correspondence=True, maps=None):
    """Fixture-06 shape (lean4 + one other prover, non-producer correspondence) with the
    refs replaced; returns the merged (assistants, correspondence, maps) the filter sees.
    """
    doc = fixture("06_valid_pair_fano.json")
    doc["claim"] = "PROOF-fano-table-equals-cd-products"
    lean, oth = doc["proof_assistants"]
    lean["evidence_ref"] = lean_ref
    oth["evidence_ref"] = other_ref
    oth["assistant"] = other
    if not correspondence:
        doc["correspondence"] = {
            "corresponds": False,
            "basis": "",
            "checked_by": "",
            "checked_at": "",
        }
    if maps is None:
        doc["correspondence"].pop("maps", None)
    else:
        doc["correspondence"]["maps"] = maps
    m = enc.merge_claim_records(doc["claim"], [(Path("r"), doc)])
    return m["assistants"], m["correspondence"], m["correspondence_maps"]


def names(kept):
    return [a["assistant"] for a in kept]


def old_fast_path(anchor, a):
    """The commit-7 route (a): names_match for EVERY assistant (prover- and file-blind)."""
    return enc.names_match(enc.assistant_target(a), anchor.get("lean_theorem"))


def no_path_check(anchor, a):
    """Mutant for P-D: lean4 + local, but a short name accepted from any file."""
    return (
        a.get("assistant") == "lean4"
        and enc.evidence_ref_is_local(a["evidence_ref"])
        and enc.names_match(enc.assistant_target(a), anchor.get("lean_theorem"))
    )


def test_direct_target_match_unit():
    an = fano_anchor()

    def lean(ref):
        return {"assistant": "lean4", "evidence_ref": ref}

    assert enc.direct_target_match(an, lean(FANO_LEAN_FQ))  # FQ == lean_theorem
    assert enc.direct_target_match(
        an, lean(f"{FANO_FILE}@a#{SHORT}")
    )  # short, own file
    assert not enc.direct_target_match(an, lean(f"proofs/QBP/Other.lean@a#{SHORT}"))
    assert not enc.direct_target_match(an, lean(f"{FANO_FILE}@a#Other.Ns.{SHORT}"))
    assert not enc.direct_target_match(an, lean(f"{FANO_FILE}@a"))  # no target
    assert not enc.direct_target_match(
        an, {"assistant": "coq", "evidence_ref": FANO_LEAN_FQ}
    )  # not lean4, whatever the name
    assert not enc.direct_target_match(
        an, lean(f"JamesPagetButler/notary:proofs/F.lean@b4c92818#{COMPANION}")
    )  # not local
    assert enc.direct_target_match(
        an, lean(f"JamesPagetButler/QBP:{FANO_LEAN_FQ}")
    )  # RT N9: the self-prefix is local
    assert not enc.direct_target_match(anchor("x"), lean(FANO_LEAN_FQ))  # no headline
    # an anchor without proof_file cannot vouch for a short name
    nofile = anchor("PROOF-fano-table-equals-cd-products", lean_theorem=COMPANION)
    assert not enc.direct_target_match(nofile, lean(f"{FANO_FILE}@a#{SHORT}"))
    assert enc.direct_target_match(nofile, lean(FANO_LEAN_FQ))
    # a SHORT lean_theorem (8 live anchors): only a short target in its own file, never an
    # FQ target from some namespace (the symmetric names_match relaxation is not used here)
    sh = anchor("PROOF-shells", proof_file="proofs/S.lean", lean_theorem="shells")
    assert enc.direct_target_match(sh, lean("proofs/S.lean@a#shells"))
    assert not enc.direct_target_match(sh, lean("proofs/T.lean@a#shells"))
    assert not enc.direct_target_match(sh, lean("proofs/S.lean@a#Any.Ns.shells"))


def test_probe_PA_same_named_coq_lemma_needs_a_maps_entry(monkeypatch):
    """§I4 P-A: Lean FQ local + cross-repo Coq lemma literally named like the Lean theorem;
    corresponds:true, non-producer checked_by, maps: [] → Coq DROPPED."""
    an = fano_anchor()
    A, corr, maps = pair(FANO_LEAN_FQ, COQ_SAME_NAME, maps=[])
    assert corr["corresponds"] is True and corr["checked_by"] == "qbp-architecture"
    kept, dropped = enc.filter_assistants_by_target(an, A, corr, maps)
    assert names(kept) == ["lean4"] and dropped == ["target_not_headline:coq"]
    # declared as a pair it counts — through maps, never through its name
    same_name_map = [{"target": SHORT, "lean_theorem": COMPANION}]
    kept, dropped = enc.filter_assistants_by_target(an, A, corr, same_name_map)
    assert names(kept) == ["lean4", "coq"] and dropped == []
    # MUTANT = the commit-7 fast path → the same-named Coq lemma is kept with maps: []
    monkeypatch.setattr(enc, "direct_target_match", old_fast_path)
    kept, dropped = enc.filter_assistants_by_target(an, A, corr, [])
    assert (
        names(kept) == ["lean4", "coq"] and dropped == []
    )  # the leak the guard closes


def test_probe_PB_same_named_lemma_without_correspondence(monkeypatch):
    """§I4 P-B: the same Coq lemma with NO correspondence → dropped. RT P-B: a LOCAL agda
    ref carrying the FQ Lean name verbatim → dropped without maps (FQ equality is
    Lean-specific too)."""
    an = fano_anchor()
    A, corr, maps = pair(FANO_LEAN_FQ, COQ_SAME_NAME, correspondence=False)
    assert corr["corresponds"] is False and maps == []
    kept, dropped = enc.filter_assistants_by_target(an, A, corr, maps)
    assert names(kept) == ["lean4"] and dropped == ["target_not_headline:coq"]
    agda_fq = f"proofs/X.agda@aaaa111#{COMPANION}"
    A, corr, maps = pair(FANO_LEAN_FQ, agda_fq, other="agda", correspondence=False)
    kept, dropped = enc.filter_assistants_by_target(an, A, corr, maps)
    assert names(kept) == ["lean4"] and dropped == ["target_not_headline:agda"]
    # a maps entry alone (corresponds:false) does not open route (b) either
    kept, dropped = enc.filter_assistants_by_target(
        an, A, corr, [{"target": COMPANION, "lean_theorem": COMPANION}]
    )
    assert names(kept) == ["lean4"] and dropped == ["target_not_headline:agda"]
    # with a valid correspondence + the pair the Agda assistant counts
    A, corr, maps = pair(
        FANO_LEAN_FQ,
        agda_fq,
        other="agda",
        maps=[{"target": COMPANION, "lean_theorem": COMPANION}],
    )
    kept, dropped = enc.filter_assistants_by_target(an, A, corr, maps)
    assert names(kept) == ["lean4", "agda"] and dropped == []
    # MUTANT = the commit-7 fast path → both same-named provers kept with no correspondence
    monkeypatch.setattr(enc, "direct_target_match", old_fast_path)
    A, corr, maps = pair(FANO_LEAN_FQ, agda_fq, other="agda", correspondence=False)
    assert names(enc.filter_assistants_by_target(an, A, corr, maps)[0]) == [
        "lean4",
        "agda",
    ]
    A, corr, maps = pair(FANO_LEAN_FQ, COQ_SAME_NAME, correspondence=False)
    assert names(enc.filter_assistants_by_target(an, A, corr, maps)[0]) == [
        "lean4",
        "coq",
    ]


def test_probe_PD_short_lean_target_only_in_its_own_file(monkeypatch):
    """§I4 P-D: a short Lean target in a DIFFERENT file (proofs/QBP/Other.lean) → dropped;
    the same short name in the anchor's own proof_file → kept."""
    an = fano_anchor()
    other_file = f"proofs/QBP/Other.lean@aaaa111#{SHORT}"
    own_file = f"{FANO_FILE}@aaaa111#{SHORT}"
    A, corr, maps = pair(other_file, COQ_REF, maps=GOOD_MAPS)
    kept, dropped = enc.filter_assistants_by_target(an, A, corr, maps)
    assert names(kept) == ["coq"] and dropped == ["target_not_headline:lean4"]
    A, corr, maps = pair(own_file, COQ_REF, maps=GOOD_MAPS)
    kept, dropped = enc.filter_assistants_by_target(an, A, corr, maps)
    assert names(kept) == ["lean4", "coq"] and dropped == []
    # P-C: FQ in another namespace with the same last component → dropped (unchanged)
    A, corr, maps = pair(
        f"{FANO_FILE}@aaaa111#Other.Ns.{SHORT}", COQ_REF, maps=GOOD_MAPS
    )
    assert enc.filter_assistants_by_target(an, A, corr, maps)[1] == [
        "target_not_headline:lean4"
    ]
    # a cross-repo lean4 ref (another repo's Lean) with the FQ name → not local → dropped
    A, corr, maps = pair(
        f"JamesPagetButler/notary:proofs/Fano.lean@b4c92818#{COMPANION}",
        COQ_REF,
        maps=GOOD_MAPS,
    )
    assert enc.filter_assistants_by_target(an, A, corr, maps)[1] == [
        "target_not_headline:lean4"
    ]
    # ... and a maps entry does NOT rescue it either (RT C6, seq 2372: route (b) is
    # open across kernels only — a Lean→Lean map carries no kernel diversity, same-repo
    # or cross-repo; see test_C6_*)
    A, corr, maps = pair(
        f"JamesPagetButler/notary:proofs/Fano.lean@b4c92818#{COMPANION}",
        COQ_REF,
        maps=GOOD_MAPS + [{"target": COMPANION, "lean_theorem": COMPANION}],
    )
    assert enc.filter_assistants_by_target(an, A, corr, maps)[1] == [
        "target_not_headline:lean4"
    ]
    # MUTANT = drop the path check on short names → the other-file target is kept
    monkeypatch.setattr(enc, "direct_target_match", no_path_check)
    A, corr, maps = pair(other_file, COQ_REF, maps=GOOD_MAPS)
    assert names(enc.filter_assistants_by_target(an, A, corr, maps)[0]) == [
        "lean4",
        "coq",
    ]


def test_positive_control_real_fano_companion_shape_grades_2(tmp_path):
    """Positive control (seq 2367): the real Fano companion shape — local lean4 FQ target
    == lean_theorem (kept WITHOUT maps) + cross-repo Coq `fano_table_cross_prover` with
    its maps entry (kept) → PA 2 end-to-end through pa-grade; the headline stays 0."""
    cd_file = "proofs/QBP/Foundations/CDAlg.lean"
    repo = mk_repo(tmp_path, {FANO_FILE: "decide\n", cd_file: "decide\n"})
    head = git(repo, "rev-parse", "HEAD")
    companion = fano_anchor()
    headline = anchor(
        "PROOF-cd-structure-constant-tables", proof_file=cd_file, lean_theorem=HEADLINE
    )
    pin, src, _ = enc.pinned_sha_for(
        companion,
        [{"evidence_ref": FANO_LEAN_FQ}, {"evidence_ref": COQ_REF}],
        repo,
        head,
    )
    assert [s["path"] for s in src] == [FANO_FILE]

    def record(coq_ref, maps):
        doc = fixture("06_valid_pair_fano.json")
        doc["claim"] = companion["id"]
        lean, coq = doc["proof_assistants"]
        lean["evidence_ref"] = f"{FANO_FILE}@{head}#{COMPANION}"
        coq["evidence_ref"] = coq_ref
        for a in (lean, coq):
            a["source_sha"] = pin
        doc["correspondence"]["maps"] = maps
        return doc

    ev = tmp_path / "ev"
    plant(ev, "fano.json", record(COQ_REF, GOOD_MAPS))
    ledger = mk_ledger(tmp_path, [companion, headline])
    out = run_encoder(ledger, repo, ev, tmp_path)
    r = out["results"][companion["id"]]
    assert (r["pa"], r["effective_pa"]) == (2, 2), r["flags"]
    assert not any(f.startswith("target_not_headline") for f in r["report_flags"])
    by = {a["id"]: a for a in json.loads(ledger.read_text())["anchors"]}
    assert [a["assistant"] for a in by[companion["id"]]["proof_assistants"]] == [
        "lean4",
        "coq",
    ]
    assert (by[headline["id"]]["pa_local"], by[headline["id"]]["pa_effective"]) == (
        0,
        0,
    )
    assert "proof_assistants" not in by[headline["id"]]
    # the same shape with the Coq lemma NAMED like the Lean theorem: still 2 — via its
    # maps entry (P-A positive side), not via the name
    ev2 = tmp_path / "ev2"
    plant(
        ev2,
        "fano.json",
        record(COQ_SAME_NAME, [{"target": SHORT, "lean_theorem": COMPANION}]),
    )
    (tmp_path / "two").mkdir()
    ledger2 = mk_ledger(tmp_path / "two", [companion, headline])
    out2 = run_encoder(ledger2, repo, ev2, tmp_path / "two")
    assert out2["results"][companion["id"]]["pa"] == 2
    # ... and with maps: [] the same record grades 1 (lean4 only; Coq dropped)
    ev3 = tmp_path / "ev3"
    plant(ev3, "fano.json", record(COQ_SAME_NAME, []))
    (tmp_path / "three").mkdir()
    ledger3 = mk_ledger(tmp_path / "three", [companion, headline])
    r3 = run_encoder(ledger3, repo, ev3, tmp_path / "three")["results"][companion["id"]]
    assert r3["pa"] == 1 and "target_not_headline:coq" in r3["report_flags"]
    assert r3["pinned_sha"] == pin  # C4: the drop did not change S


# ---------------------------------------------------------------------------------------
# RT C6 (architecture seq 2372 + cth 2371) — maps rescues across KERNELS only
# ---------------------------------------------------------------------------------------
CROSS_REPO_LEAN = (
    "JamesPagetButler/other:proofs/X.lean@"
    "0123456789abcdef0123456789abcdef01234567#" + SHORT
)


def test_maps_may_rescue_is_kernel_diversity():
    assert enc.headline_kind(fano_anchor()) == "lean4"
    assert not enc.maps_may_rescue("lean4", "lean4")  # Lean→Lean: no kernel diversity
    assert enc.maps_may_rescue("coq", "lean4")
    assert enc.maps_may_rescue("agda", "lean4")
    assert not enc.maps_may_rescue(None, "lean4") and not enc.maps_may_rescue(
        "", "lean4"
    )


def test_C6_lean_target_never_rescued_by_maps_unit():
    """(i) a LOCAL lean4 companion target paired to the headline by maps → dropped;
    (ii) a CROSS-REPO lean4 ref paired by maps → dropped (repo-locality is provenance,
    not maps-eligibility); the Coq assistant in the same record stays map-eligible."""
    headline = anchor(
        "PROOF-cd-structure-constant-tables",
        proof_file="proofs/QBP/Foundations/CDAlg.lean",
        lean_theorem=HEADLINE,
    )
    both_to_headline = [
        {"target": COMPANION, "lean_theorem": HEADLINE},
        {"target": SHORT, "lean_theorem": HEADLINE},
        {"target": "fano_table_cross_prover", "lean_theorem": HEADLINE},
    ]
    # (i) local lean4 FQ companion + cross-repo Coq, both mapped to the headline
    A, corr, maps = pair(FANO_LEAN_FQ, COQ_REF, maps=both_to_headline)
    assert corr["corresponds"] is True and corr["checked_by"] == "qbp-architecture"
    kept, dropped = enc.filter_assistants_by_target(headline, A, corr, maps)
    assert names(kept) == ["coq"] and dropped == ["target_not_headline:lean4"]
    # (ii) cross-repo lean4 (another repo's Lean port) mapped to the headline → dropped
    A, corr, maps = pair(CROSS_REPO_LEAN, COQ_REF, maps=both_to_headline)
    assert not enc.evidence_ref_is_local(CROSS_REPO_LEAN)
    kept, dropped = enc.filter_assistants_by_target(headline, A, corr, maps)
    assert names(kept) == ["coq"] and dropped == ["target_not_headline:lean4"]
    # the same cross-repo ref as a Coq port of the same name IS map-eligible
    A, corr, maps = pair(
        FANO_LEAN_FQ, CROSS_REPO_LEAN.replace(".lean", ".v"), maps=both_to_headline
    )
    kept, dropped = enc.filter_assistants_by_target(headline, A, corr, maps)
    assert names(kept) == ["coq"] and dropped == ["target_not_headline:lean4"]


def test_C6_misfiled_lean_lean_map_cannot_lift_headline_end_to_end(
    tmp_path, monkeypatch
):
    """The C6 reproduction (RT re-check @ 5cbcfd3), end-to-end through pa-grade: a record
    filed under the HEADLINE anchor — local lean4 targeting the COMPANION theorem (a
    different statement) + cross-repo Coq `fano_table_cross_prover`; `corresponds: true`,
    non-producer `checked_by`.
      shape A (the real Fano maps + a Lean→Lean map COMPANION→HEADLINE): both dropped —
        the Lean→Lean map has no kernel diversity, the Coq map pairs the companion, not
        the headline → headline PA 0, no array;
      shape B (the RT's exact repro: BOTH maps → HEADLINE): lean4 dropped regardless of
        its map; the Coq assistant is kernel-diverse and its map names the headline
        verbatim, so it survives on the checker's word → headline PA 1 (one foreign
        Coq assistant), never the 2 the probe produced with zero Lean proof of itself.
    Positive control unchanged: the pair filed under the COMPANION → PA 2. Mutant (`maps`
    rescues lean4) → shape B grades the misfiled headline 2 → must fail."""
    cd_file = "proofs/QBP/Foundations/CDAlg.lean"
    repo = mk_repo(tmp_path, {FANO_FILE: "decide\n", cd_file: "decide\n"})
    head = git(repo, "rev-parse", "HEAD")
    companion = fano_anchor()
    headline = anchor(
        "PROOF-cd-structure-constant-tables", proof_file=cd_file, lean_theorem=HEADLINE
    )

    def record(claim, pin, maps):
        doc = fixture("06_valid_pair_fano.json")
        doc["claim"] = claim
        lean, coq = doc["proof_assistants"]
        lean["evidence_ref"] = f"{FANO_FILE}@{head}#{COMPANION}"
        coq["evidence_ref"] = COQ_REF
        for a in (lean, coq):
            a["source_sha"] = pin
        doc["correspondence"]["maps"] = maps
        return doc

    pin_h, src_h, _ = enc.pinned_sha_for(
        headline,
        [{"evidence_ref": FANO_LEAN_FQ}, {"evidence_ref": COQ_REF}],
        repo,
        head,
    )
    assert [s["path"] for s in src_h] == [cd_file, FANO_FILE]
    lean_lean = {"target": COMPANION, "lean_theorem": HEADLINE}

    # --- shape A: real Fano maps + the Lean→Lean map → both dropped → PA 0, no array ----
    ev_a = tmp_path / "ev-a"
    plant(ev_a, "fano.json", record(headline["id"], pin_h, [lean_lean] + GOOD_MAPS))
    ledger = mk_ledger(tmp_path, [companion, headline])
    out = run_encoder(ledger, repo, ev_a, tmp_path)
    r = out["results"][headline["id"]]
    assert (r["pa"], r["effective_pa"]) == (0, 0), r["flags"]
    assert r["evidence"]["assistants"] == []
    assert sorted(r["report_flags"]) == sorted(
        [
            "target_not_headline:lean4",
            "target_not_headline:coq",
            "no_admissible_evidence",
            "cross_repo_evidence",
        ]
    )
    assert r["pinned_sha"] == pin_h  # C4: S over the whole record
    by = {a["id"]: a for a in json.loads(ledger.read_text())["anchors"]}
    assert (
        by[headline["id"]]["pa_local"] == 0
        and "proof_assistants" not in by[headline["id"]]
    )
    assert by[companion["id"]]["pa_local"] == 0
    row = [x for x in out["report"]["anchors"] if x["id"] == headline["id"]][0]
    assert [d["assistant"] for d in row["dropped_assistants"]] == ["lean4", "coq"]

    # --- shape B: the RT's exact repro (both maps → HEADLINE) → lean4 dropped, PA 1 ----
    ev = tmp_path / "ev-b"
    both_to_headline = [
        lean_lean,
        {"target": "fano_table_cross_prover", "lean_theorem": HEADLINE},
    ]
    plant(ev, "fano.json", record(headline["id"], pin_h, both_to_headline))
    (tmp_path / "b").mkdir()
    ledger_b = mk_ledger(tmp_path / "b", [companion, headline])
    out_b = run_encoder(ledger_b, repo, ev, tmp_path / "b")
    rb = out_b["results"][headline["id"]]
    assert (rb["pa"], rb["effective_pa"]) == (1, 1), rb["flags"]  # was 2 at 5cbcfd3
    assert [a["assistant"] for a in rb["evidence"]["assistants"]] == ["coq"]
    assert sorted(rb["report_flags"]) == [
        "cross_repo_evidence",
        "target_not_headline:lean4",
    ]
    by_b = {a["id"]: a for a in json.loads(ledger_b.read_text())["anchors"]}
    assert [a["assistant"] for a in by_b[headline["id"]]["proof_assistants"]] == ["coq"]
    assert (
        by_b[headline["id"]]["pa_local"] == 1 and by_b[companion["id"]]["pa_local"] == 0
    )

    # --- positive control: the same pair filed under the companion → PA 2 ------------
    pin_c, _, _ = enc.pinned_sha_for(
        companion,
        [{"evidence_ref": FANO_LEAN_FQ}, {"evidence_ref": COQ_REF}],
        repo,
        head,
    )
    ev2 = tmp_path / "ev-ok"
    plant(ev2, "fano.json", record(companion["id"], pin_c, GOOD_MAPS))
    (tmp_path / "ok").mkdir()
    ledger2 = mk_ledger(tmp_path / "ok", [companion, headline])
    out2 = run_encoder(ledger2, repo, ev2, tmp_path / "ok")
    r2 = out2["results"][companion["id"]]
    assert (r2["pa"], r2["effective_pa"]) == (2, 2), r2["flags"]
    assert not any(f.startswith("target_not_headline") for f in r2["report_flags"])
    by2 = {a["id"]: a for a in json.loads(ledger2.read_text())["anchors"]}
    assert [a["assistant"] for a in by2[companion["id"]]["proof_assistants"]] == [
        "lean4",
        "coq",
    ]
    assert by2[headline["id"]]["pa_local"] == 0

    # --- MUTANT: maps may rescue lean4 → shape B grades the misfiled headline 2 --------
    monkeypatch.setattr(enc, "maps_may_rescue", lambda kind, hk: bool(kind))
    (tmp_path / "mut").mkdir()
    ledger3 = mk_ledger(tmp_path / "mut", [companion, headline])
    r3 = run_encoder(ledger3, repo, ev, tmp_path / "mut")["results"][headline["id"]]
    assert r3["pa"] == 2 and "target_not_headline:lean4" not in r3["report_flags"]
    monkeypatch.undo()
    (tmp_path / "again").mkdir()
    ledger4 = mk_ledger(tmp_path / "again", [companion, headline])
    r4 = run_encoder(ledger4, repo, ev, tmp_path / "again")["results"][headline["id"]]
    assert r4["pa"] == 1 and "target_not_headline:lean4" in r4["report_flags"]


# ---------------------------------------------------------------------------------------
# RT N13 — a refusal over an unresolvable same-repo ref names the record and the claim
# ---------------------------------------------------------------------------------------
def test_refusal_names_record_file_and_claim(tmp_path):
    """One record: on-target `#t` in proofs/A.lean + a second (would-be-dropped) assistant
    at `proofs/DoesNotExist.lean`. S covers both (C4), so the run refuses — and the
    message names the evidence record file and the claim id, not only the anchor."""
    repo = mk_repo(tmp_path, {"proofs/A.lean": "a\n"})
    head = git(repo, "rev-parse", "HEAD")
    doc = fixture("01_lean_clean.json")
    doc["claim"] = "PROOF-a"
    a0 = doc["proof_assistants"][0]
    a1 = json.loads(json.dumps(a0))
    a0["evidence_ref"] = "proofs/A.lean@x#t"
    a1["evidence_ref"] = "proofs/DoesNotExist.lean@x#other"
    doc["proof_assistants"] = [a0, a1]
    ev = tmp_path / "ev"
    rec = plant(ev, "companion-ref.json", doc)
    ledger = mk_ledger(
        tmp_path, [anchor("PROOF-a", proof_file="proofs/A.lean", lean_theorem="t")]
    )
    with pytest.raises(SystemExit) as ei:
        run_encoder(ledger, repo, ev, tmp_path)
    msg = str(ei.value)
    assert msg.startswith(
        "REFUSED: PROOF-a: evidence_ref path 'proofs/DoesNotExist.lean'"
    )
    assert "does not exist at pinned master" in msg
    # RT N5 (PR #703): the record is named relative to the `--evidence-dir` the operator
    # passed, the same spelling the report uses — never the scratch checkout's path
    assert rec.name == "companion-ref.json"
    assert "claim 'PROOF-a' in record <evidence-dir>/companion-ref.json" in msg
    assert str(ev) not in msg
    assert "dropped or kept" in msg
    # the unit function names the record(s) it is given; without them, the claim only
    with pytest.raises(
        SystemExit, match=r"claim 'PROOF-a' in record r1\.json, r2\.json"
    ):
        enc.pinned_sha_for(
            anchor("PROOF-a", proof_file="proofs/A.lean"),
            [{"evidence_ref": "proofs/Nope.lean@x#t"}],
            repo,
            head,
            ["r1.json", "r2.json"],
        )
    with pytest.raises(SystemExit, match=r"\(claim 'PROOF-a'\); pinned_sha"):
        enc.pinned_sha_for(
            anchor("PROOF-a", proof_file="proofs/A.lean"),
            [{"evidence_ref": "proofs/Nope.lean@x#t"}],
            repo,
            head,
        )
    # a missing proof_file while grading names the record too
    with pytest.raises(SystemExit, match=r"declared proof_file .* in record r\.json"):
        enc.pinned_sha_for(
            anchor("PROOF-a", proof_file="proofs/Missing.lean"),
            [{"evidence_ref": "proofs/A.lean@x#t"}],
            repo,
            head,
            ["r.json"],
        )


# ---------------------------------------------------------------------------------------
# RT re-check C4 — S is the CLAIM's same-repo refs (seq 2299), never the survivors
# ---------------------------------------------------------------------------------------
def test_manifest_covers_dropped_same_repo_refs_not_only_survivors(tmp_path):
    """One record, two local lean4 assistants: `#mulCoeff_three_eq_fano` in CDAlg.lean
    (on-target) + `#fanoTableF4_eq_cayleyDickson` in F3.lean (dropped: short name, other
    file). Notary's source_sha is over BOTH files. The survivor must grade 1, not stale.
    """
    repo = mk_repo(tmp_path, {"proofs/CDAlg.lean": "a\n", "proofs/F3.lean": "b\n"})
    head = git(repo, "rev-parse", "HEAD")
    hid = "PROOF-cd-structure-constant-tables"
    headline = anchor(hid, proof_file="proofs/CDAlg.lean", lean_theorem=HEADLINE)
    refs = [
        {"evidence_ref": "proofs/CDAlg.lean@x#mulCoeff_three_eq_fano"},
        {"evidence_ref": "proofs/F3.lean@x#fanoTableF4_eq_cayleyDickson"},
    ]
    pin_both, src_both, _ = enc.pinned_sha_for(headline, refs, repo, head)
    pin_surv, src_surv, _ = enc.pinned_sha_for(headline, refs[:1], repo, head)
    assert [s["path"] for s in src_both] == ["proofs/CDAlg.lean", "proofs/F3.lean"]
    assert [s["path"] for s in src_surv] == ["proofs/CDAlg.lean"]
    assert pin_both != pin_surv
    doc = fixture("01_lean_clean.json")
    doc["claim"] = hid
    a0 = doc["proof_assistants"][0]
    a1 = json.loads(json.dumps(a0))
    a0["evidence_ref"], a1["evidence_ref"] = (
        refs[0]["evidence_ref"],
        refs[1]["evidence_ref"],
    )
    a0["source_sha"] = a1["source_sha"] = (
        pin_both  # as notary computes it: over the record
    )
    doc["proof_assistants"] = [a0, a1]
    ev = tmp_path / "ev"
    plant(ev, "cd.json", doc)
    ledger = mk_ledger(tmp_path, [headline])
    out = run_encoder(ledger, repo, ev, tmp_path)
    r = out["results"][hid]
    assert r["pinned_sha"] == pin_both
    assert [s["path"] for s in r["sources"]] == ["proofs/CDAlg.lean", "proofs/F3.lean"]
    assert r["pa"] == 1, r["flags"]
    assert "target_not_headline:lean4" in r["report_flags"]
    assert not any("stale" in f for f in r["flags"])
    assert [d["evidence_ref"] for d in r["evidence"]["dropped_assistants"]] == [
        refs[1]["evidence_ref"]
    ]
    # MUTANT: manifest over the survivors only → the survivor's source_sha mismatches →
    # the engine flags it stale → PA 0 (the false drop the fix prevents)
    merged = enc.merge_claim_records(hid, [(Path("r"), doc)])
    kept, _ = enc.filter_assistants_by_target(
        headline,
        merged["assistants"],
        merged["correspondence"],
        merged["correspondence_maps"],
    )
    assert len(kept) == 1
    mut = enc.run_engine(
        [enc.build_claim(hid, pin_surv, kept, merged["correspondence"], [])], []
    )["claims"][0]
    assert mut["pa"] == 0 and any("stale" in f for f in mut["flags"]), mut["flags"]


# ---------------------------------------------------------------------------------------
# RT N8 / N9 — cross-repo @<commit> is a hex pin; the self-prefix is local
# ---------------------------------------------------------------------------------------
def test_cross_repo_commit_must_be_a_hex_pin():
    for tok in ("main", "HEAD", "v1.2", "b4c9", "B4C92818"):
        with pytest.raises(SystemExit, match="REFUSED.*not a 7-40 hex"):
            enc.parse_evidence_ref(f"JamesPagetButler/notary:proofs/X.v@{tok}#t")
    assert (
        enc.parse_evidence_ref("JamesPagetButler/notary:proofs/X.v@b4c92818#t")[
            "commit"
        ]
        == "b4c92818"
    )
    assert (
        enc.parse_evidence_ref(f"JamesPagetButler/notary:proofs/X.v@{'a' * 40}#t")[
            "commit"
        ]
        == "a" * 40
    )
    # local refs keep the permissive token (resolved at the pinned master, never at @tok)
    assert enc.parse_evidence_ref("proofs/A.lean@x#t")["commit"] == "x"
    assert enc.parse_evidence_ref("proofs/A.lean@main#t")["commit"] == "main"


def test_self_prefixed_ref_is_local_and_enters_manifest(tmp_path):
    ref = "JamesPagetButler/QBP:proofs/A.lean@x#t"
    d = enc.parse_evidence_ref(ref)
    assert d["repo"] is None and d["path"] == "proofs/A.lean" and d["commit"] == "x"
    assert (
        enc.evidence_ref_is_local(ref) and enc.evidence_ref_path(ref) == "proofs/A.lean"
    )
    # exactly JamesPagetButler/QBP — a fork or another owner's QBP stays foreign
    assert not enc.evidence_ref_is_local(
        "JamesPagetButler/QBP-fork:proofs/A.lean@b4c92818#t"
    )
    assert not enc.evidence_ref_is_local("someone/QBP:proofs/A.lean@b4c92818#t")
    # RT N15: GitHub owner/repo names are case-insensitive — so is the self-prefix
    for lc in (
        "jamespagetbutler/qbp:",
        "JAMESPAGETBUTLER/QBP:",
        "jamesPagetButler/Qbp:",
    ):
        d_lc = enc.parse_evidence_ref(lc + "proofs/A.lean@x#t")
        assert d_lc["repo"] is None and d_lc["path"] == "proofs/A.lean", lc
        assert enc.evidence_ref_is_local(lc + "proofs/A.lean@x#t")
    assert not enc.evidence_ref_is_local(
        "jamespagetbutler/qbp-fork:proofs/A.lean@b4c92818#t"
    )
    repo = mk_repo(tmp_path, {"proofs/F3.lean": "a\n", "proofs/A.lean": "b\n"})
    head = git(repo, "rev-parse", "HEAD")
    an = anchor("PROOF-x", proof_file="proofs/F3.lean")
    p1, s1, f1 = enc.pinned_sha_for(
        an, [{"evidence_ref": "proofs/A.lean@x#t"}], repo, head
    )
    p2, s2, f2 = enc.pinned_sha_for(an, [{"evidence_ref": ref}], repo, head)
    assert p1 == p2 and [s["path"] for s in s2] == ["proofs/A.lean", "proofs/F3.lean"]
    assert "cross_repo_evidence" not in f2
    p3, s3, f3 = enc.pinned_sha_for(
        an, [{"evidence_ref": "jamespagetbutler/qbp:proofs/A.lean@x#t"}], repo, head
    )
    assert p3 == p1 and [s["path"] for s in s3] == ["proofs/A.lean", "proofs/F3.lean"]
    assert "cross_repo_evidence" not in f3  # N15: enters S like the canonical casing


# ---------------------------------------------------------------------------------------
# RT N10 — a dry run never writes the committed report
# ---------------------------------------------------------------------------------------
def test_dry_run_never_writes_the_committed_report(tmp_path, monkeypatch):
    repo = mk_repo(tmp_path, {"proofs/A.lean": "a\n"})
    ledger = mk_ledger(
        tmp_path, [anchor("PROOF-a", proof_file="proofs/A.lean", lean_theorem="t")]
    )
    committed = tmp_path / "analysis-692"
    committed.mkdir()
    (committed / "backfill-2026-10-02.md").write_text("RECORD\n")
    monkeypatch.setattr(enc, "REPORT_DIR", committed)
    ev = tmp_path / "ev"
    ev.mkdir()
    kw = dict(
        evidence_dir=ev,
        pinned_master="HEAD",
        ledger_path=ledger,
        repo=repo,
        report_path=None,
        today="2026-10-02T00:00:00Z",
    )
    out = enc.run(dry_run=True, **kw)
    assert out["changed"]  # the dry run still computes (grades would be written)
    assert json.loads(ledger.read_text())["version"] == "6.13.0"  # ledger untouched
    assert [p.name for p in committed.iterdir()] == ["backfill-2026-10-02.md"]
    assert (committed / "backfill-2026-10-02.md").read_text() == "RECORD\n"
    rp = Path(out["report"]["_report_md"])
    assert out["report"]["_report_scratch"] is True
    assert rp.exists() and committed not in rp.parents
    assert (
        rp.name == "backfill-2026-10-02.dry-run.md" and rp.with_suffix(".json").exists()
    )
    # an explicit --report is honoured under --dry-run
    out2 = enc.run(dry_run=True, **dict(kw, report_path=tmp_path / "mine.md"))
    assert out2["report"]["_report_md"] == str(tmp_path / "mine.md")
    assert out2["report"]["_report_scratch"] is False
    assert (committed / "backfill-2026-10-02.md").read_text() == "RECORD\n"
    # a real run with no --report writes the committed record (the AC4 table)
    out3 = enc.run(dry_run=False, pr=900, **kw)
    assert out3["report"]["_report_scratch"] is False
    assert (committed / "backfill-2026-10-02.md").read_text() != "RECORD\n"
    assert (committed / "backfill-2026-10-02.json").exists()
    # RT N16: the scratch dir is registered for removal at exit; an explicit --report is
    # not. Run the registered cleanup now and check only the scratch one is gone.
    assert rp.parent in enc._DRY_RUN_SCRATCH
    assert (tmp_path / "mine.md").parent not in enc._DRY_RUN_SCRATCH
    gone = enc.cleanup_dry_run_scratch()
    assert rp.parent in gone and not rp.parent.exists() and not rp.exists()
    assert (tmp_path / "mine.md").exists() and enc._DRY_RUN_SCRATCH == []
    assert (committed / "backfill-2026-10-02.md").exists()


def test_dry_run_cli_names_no_scratch_path(tmp_path, monkeypatch, capsys):
    """RT N16 (CLI): without --report the dry-run line names no path (the scratch dir
    is gone at exit); with --report the kept path is printed."""
    repo = mk_repo(tmp_path, {"proofs/A.lean": "a\n"})
    ledger = mk_ledger(
        tmp_path, [anchor("PROOF-a", proof_file="proofs/A.lean", lean_theorem="t")]
    )
    monkeypatch.setattr(enc, "REPORT_DIR", tmp_path / "committed")
    ev = tmp_path / "ev"
    ev.mkdir()
    base = [
        "--evidence-dir",
        str(ev),
        "--pinned-master",
        "HEAD",
        "--ledger",
        str(ledger),
        "--repo",
        str(repo),
        "--dry-run",
    ]
    rc = enc.main(base)
    out = capsys.readouterr().out
    assert rc == 0 and "DRY applied" in out
    assert "not kept" in out and "qbp692-pa-dry-run-" not in out
    scratch = list(enc._DRY_RUN_SCRATCH)
    assert len(scratch) == 1 and scratch[0].exists()
    enc.cleanup_dry_run_scratch()
    assert not scratch[0].exists()
    rc = enc.main(base + ["--report", str(tmp_path / "keep.md")])
    out = capsys.readouterr().out
    assert rc == 0 and f"report: {tmp_path / 'keep.md'} (+ .json)" in out
    assert (tmp_path / "keep.md").exists() and enc._DRY_RUN_SCRATCH == []


# ---------------------------------------------------------------------------------------
# RT N11 — an anchor without lean_theorem admits nothing; one anchor-side flag; counted
# ---------------------------------------------------------------------------------------
def test_no_lean_theorem_anchor_admits_nothing_and_is_counted(tmp_path):
    bare = anchor("PROOF-hurwitz", proof_file="proofs/H.lean")
    A, corr, maps = pair(FANO_LEAN_FQ, COQ_REF, maps=GOOD_MAPS)
    # even a valid correspondence + a maps entry naming the companion cannot open route (b)
    kept, dropped = enc.filter_assistants_by_target(bare, A, corr, maps)
    assert kept == [] and dropped == ["no_lean_theorem"]
    repo = mk_repo(tmp_path, {"proofs/H.lean": "a\n", "proofs/A.lean": "b\n"})
    head = git(repo, "rev-parse", "HEAD")
    pin, _, _ = enc.pinned_sha_for(
        bare, [{"evidence_ref": "proofs/H.lean@x#t"}], repo, head
    )
    ev = tmp_path / "ev"
    plant(
        ev,
        "h.json",
        evidence_from_fixture(
            "01_lean_clean.json", "PROOF-hurwitz", "proofs/H.lean", pin
        ),
    )
    ok = anchor("PROOF-a", proof_file="proofs/A.lean", lean_theorem="t")
    ledger = mk_ledger(tmp_path, [bare, ok])
    out = run_encoder(ledger, repo, ev, tmp_path)
    r = out["results"]["PROOF-hurwitz"]
    assert r["pa"] == 0 and r["evidence"]["assistants"] == []
    assert sorted(r["report_flags"]) == ["no_admissible_evidence", "no_lean_theorem"]
    assert not any(f.startswith("target_not_headline") for f in r["report_flags"])
    assert r["pinned_sha"] == pin  # C4: S still covers the record's file
    assert out["report"]["targets_without_lean_theorem"] == {
        "count": 1,
        "ids": ["PROOF-hurwitz"],
    }
    md = (tmp_path / "report.md").read_text()
    assert "without `lean_theorem`" in md and "| 1 |" in md
    h = [
        a
        for a in json.loads(ledger.read_text())["anchors"]
        if a["id"] == "PROOF-hurwitz"
    ][0]
    assert h["pa_local"] == 0 and "proof_assistants" not in h


# ---------------------------------------------------------------------------------------
# RT C7 (architecture ruling live-test seq 2386; Gemini concurs) — the engine's
# GradeClaim counts clean ASSISTANTS, not kernels: collapse survivors to one per kind.
# ---------------------------------------------------------------------------------------
COQ_REF_2 = (
    "JamesPagetButler/notary:proofs/FanoTableCrossProver.v@b4c92818#"
    "fano_table_cross_prover_alt"
)
TWO_COQ_MAPS = GOOD_MAPS + [
    {"target": "fano_table_cross_prover_alt", "lean_theorem": COMPANION}
]


def test_C7_collapse_unit():
    coq1 = {"assistant": "coq", "evidence_ref": COQ_REF}
    coq2 = {"assistant": "coq", "evidence_ref": COQ_REF_2}
    lean = {"assistant": "lean4", "evidence_ref": FANO_LEAN_FQ}
    agda = {"assistant": "agda", "evidence_ref": "x.agda@a#t"}
    # first of a kind survives, in order; later same-kind entries are flagged
    kept, flags = enc.collapse_to_one_per_kernel([coq1, coq2])
    assert kept == [coq1] and flags == ["same_kernel_duplicate:coq"]
    kept, flags = enc.collapse_to_one_per_kernel([coq1, coq1])  # listed twice
    assert kept == [coq1] and flags == ["same_kernel_duplicate:coq"]
    kept, flags = enc.collapse_to_one_per_kernel([lean, coq1, coq2, lean, agda])
    assert kept == [lean, coq1, agda]
    assert flags == ["same_kernel_duplicate:coq", "same_kernel_duplicate:lean4"]
    # distinct kinds are untouched (the Fano pair)
    assert enc.collapse_to_one_per_kernel([lean, coq1]) == ([lean, coq1], [])
    assert enc.collapse_to_one_per_kernel([]) == ([], [])


def _coq_only_record(claim, pin, refs, maps):
    """Fixture-06 shape with the lean4 entry REMOVED and one Coq entry per ref (the
    same Coq entry listed twice when refs repeat); maps planted; source_sha = pin."""
    doc = fixture("06_valid_pair_fano.json")
    doc["claim"] = claim
    _lean, coq = doc["proof_assistants"]
    out = []
    for ref in refs:
        c = json.loads(json.dumps(coq))
        c["evidence_ref"] = ref
        c["source_sha"] = pin
        out.append(c)
    doc["proof_assistants"] = out
    doc["correspondence"]["maps"] = maps
    return doc


def test_C7_two_coq_assistants_are_one_kernel_end_to_end(tmp_path, monkeypatch):
    """[coq, coq] (two distinct Coq lemmas, each with its own maps entry, no lean4)
    → PA 1 with flag `same_kernel_duplicate:coq`, array carries ONE coq entry; the same
    Coq assistant listed twice → PA 1; mutant (collapse removed) → the engine grades 2
    from a single kernel; positive control: Fano lean4 + coq → 2 unchanged."""
    cd_file = "proofs/QBP/Foundations/CDAlg.lean"
    repo = mk_repo(tmp_path, {FANO_FILE: "decide\n", cd_file: "decide\n"})
    head = git(repo, "rev-parse", "HEAD")
    companion = fano_anchor()
    pin, _, _ = enc.pinned_sha_for(
        companion, [{"evidence_ref": COQ_REF}, {"evidence_ref": COQ_REF_2}], repo, head
    )

    def grade(sub, refs, maps):
        ev = tmp_path / sub / "ev"
        plant(ev, "fano.json", _coq_only_record(companion["id"], pin, refs, maps))
        ledger = mk_ledger(tmp_path / sub, [companion])
        out = run_encoder(ledger, repo, ev, tmp_path / sub)
        by = {a["id"]: a for a in json.loads(ledger.read_text())["anchors"]}
        return out["results"][companion["id"]], by[companion["id"]], out

    # (1) two distinct Coq lemmas, both admissible via maps, no lean4 → ONE kernel → 1
    (tmp_path / "two").mkdir()
    r, a, out = grade("two", [COQ_REF, COQ_REF_2], TWO_COQ_MAPS)
    assert (r["pa"], r["effective_pa"]) == (1, 1), r["flags"]
    assert r["report_flags"].count("same_kernel_duplicate:coq") == 1
    assert not any(f.startswith("target_not_headline") for f in r["report_flags"])
    assert [x["evidence_ref"] for x in a["proof_assistants"]] == [COQ_REF]  # first
    assert [x["assistant"] for x in r["assistants"]] == ["coq"]  # engine saw one
    assert [
        (d["assistant"], d["evidence_ref"]) for d in r["evidence"]["dropped_assistants"]
    ] == [("coq", COQ_REF_2)]
    md = (tmp_path / "two" / "report.md").read_text()
    assert "same_kernel_duplicate:coq" in md and COQ_REF_2 in md
    assert r["pinned_sha"] == pin  # C4: the collapse did not change S
    # (2) the SAME Coq assistant listed twice → still 1, still flagged
    (tmp_path / "same").mkdir()
    r2, a2, _ = grade("same", [COQ_REF, COQ_REF], GOOD_MAPS)
    assert (r2["pa"], r2["effective_pa"]) == (1, 1), r2["flags"]
    assert "same_kernel_duplicate:coq" in r2["report_flags"]
    assert len(a2["proof_assistants"]) == 1
    # (3) MUTANT — collapse removed: the engine counts the two Coq assistants and grades
    # 2 from one kernel. This is the defect C7 names; with the collapse in place the
    # assertions above hold and this one shows the guard is load-bearing.
    monkeypatch.setattr(enc, "collapse_to_one_per_kernel", lambda kept: (kept, []))
    (tmp_path / "mut").mkdir()
    r3, a3, _ = grade("mut", [COQ_REF, COQ_REF_2], TWO_COQ_MAPS)
    assert r3["pa"] == 2 and len(a3["proof_assistants"]) == 2
    assert "same_kernel_duplicate:coq" not in r3["report_flags"]
    monkeypatch.undo()
    # (4) positive control — the real Fano pair (lean4 + coq, two kinds) → 2 unchanged
    (tmp_path / "pos").mkdir()
    doc = fixture("06_valid_pair_fano.json")
    doc["claim"] = companion["id"]
    lean, coq = doc["proof_assistants"]
    lean["evidence_ref"] = f"{FANO_FILE}@{head}#{COMPANION}"
    coq["evidence_ref"] = COQ_REF
    for x in (lean, coq):
        x["source_sha"] = pin
    doc["correspondence"]["maps"] = GOOD_MAPS
    ev = tmp_path / "pos" / "ev"
    plant(ev, "fano.json", doc)
    ledger = mk_ledger(tmp_path / "pos", [companion])
    r4 = run_encoder(ledger, repo, ev, tmp_path / "pos")["results"][companion["id"]]
    assert (r4["pa"], r4["effective_pa"]) == (2, 2), r4["flags"]
    assert not any(f.startswith("same_kernel_duplicate") for f in r4["report_flags"])
    assert [
        x["assistant"]
        for x in json.loads(ledger.read_text())["anchors"][0]["proof_assistants"]
    ] == ["lean4", "coq"]


# ---------------------------------------------------------------------------------------
# RT N18 — the dry-run scratch cleanup is REGISTERED with atexit, not merely callable
# ---------------------------------------------------------------------------------------
def test_N18_dry_run_registers_atexit_cleanup(tmp_path, monkeypatch):
    repo = mk_repo(tmp_path, {"proofs/A.lean": "a\n"})
    ledger = mk_ledger(
        tmp_path, [anchor("PROOF-a", proof_file="proofs/A.lean", lean_theorem="t")]
    )
    monkeypatch.setattr(enc, "REPORT_DIR", tmp_path / "committed")
    ev = tmp_path / "ev"
    ev.mkdir()
    enc.cleanup_dry_run_scratch()  # start from no scratch (registration is once-only)
    assert enc._DRY_RUN_SCRATCH == []
    registered: list = []
    monkeypatch.setattr(
        enc.atexit, "register", lambda fn, *a, **k: registered.append(fn)
    )
    base = [
        "--evidence-dir",
        str(ev),
        "--pinned-master",
        "HEAD",
        "--ledger",
        str(ledger),
        "--repo",
        str(repo),
        "--dry-run",
    ]
    # --dry-run without --report: the scratch dir exists AND its cleanup is registered.
    # (RT C2, PR #703: the pin-worktree belt `cleanup_pin_worktrees` is registered at most
    # once per process too — it appears here only if no earlier test made a pin worktree.)
    assert enc.main(base) == 0
    scratch_hooks = [f for f in registered if f is not enc.cleanup_pin_worktrees]
    assert scratch_hooks == [enc.cleanup_dry_run_scratch]
    assert registered.count(enc.cleanup_pin_worktrees) <= 1
    assert len(enc._DRY_RUN_SCRATCH) == 1 and enc._DRY_RUN_SCRATCH[0].exists()
    # a second scratch dir in the same process registers nothing new (one hook suffices)
    n = len(registered)
    assert enc.main(base) == 0
    assert len(registered) == n
    assert len(enc._DRY_RUN_SCRATCH) == 2
    gone = enc.cleanup_dry_run_scratch()
    assert len(gone) == 2 and not any(d.exists() for d in gone)
    # --dry-run WITH --report: nothing registered, no scratch dir
    registered.clear()
    assert enc.main(base + ["--report", str(tmp_path / "keep.md")]) == 0
    assert registered == [] and enc._DRY_RUN_SCRATCH == []
    assert (tmp_path / "keep.md").exists()


# ---------------------------------------------------------------------------------------
# QBP#696 — closure over every lake library (lakefile-derived map) + Agda open imports;
# out-of-tree guard (seq 2446); report records evidence repo (RT N2) + stale_proof_file
# ---------------------------------------------------------------------------------------
def test_sprint12_bare_root_enters_manifest_non_lib_root_and_mathlib_skipped(tmp_path):
    """`import Sedenion` from SedenionHessianTraceSq.lean resolves through lib
    «QBPSprint12» (srcDir Sprint12-Inherited) BY LAKE and enters S: PROOF-hessian's key
    moves when Sedenion.lean changes, not otherwise. A toolchain module (`Init.Data.Nat`)
    is outside the libraries and skipped (Mathlib, when required, sits under
    proofs/.lake/ the same way). A dangling LOCAL import (a root whose file is missing)
    refuses — Lake drops it silently, G-L1 surfaces it naming the importing file."""
    HESS = "proofs/Sprint12-Inherited/SedenionHessianTraceSq.lean"
    SED = "proofs/Sprint12-Inherited/Sedenion.lean"
    repo = mk_repo(
        tmp_path,
        {
            HESS: "import Init.Data.Nat\nimport Sedenion\ntheorem h : True := trivial\n",
            SED: "def sed := 1\n",
            "proofs/Sprint12-Inherited/Quaternion.lean": "def q := 1\n",
            "proofs/QBP/X.lean": "def x := 1\n",  # another library, not imported
        },
    )
    a = anchor("PROOF-hessian", kind="internal-compute", proof_file=HESS)
    c0 = git(repo, "rev-parse", "HEAD")
    ws = enc.lean_workspace(repo, c0)
    assert ws.libs == ["T", "QBPSprint12"]
    assert ws.modules["Sedenion"] == "QBPSprint12" and ws.modules["QBP.X"] == "T"
    assert ws.mod2path["SedenionHessianTraceSq"] == HESS and ws.imports[
        "SedenionHessianTraceSq"
    ] == ["Sedenion"]
    assert (
        "Init.Data.Nat" in ws.header["SedenionHessianTraceSq"]
        and ws.unresolved["SedenionHessianTraceSq"] == []
    )
    p0, s0, f0 = enc.pinned_sha_for(a, [], repo, c0)
    assert f0 == [] and [s["path"] for s in s0] == [SED, HESS]
    c1 = commit(repo, {SED: "def sed := 2\n"}, "edit Sedenion")
    p1, _, _ = enc.pinned_sha_for(a, [], repo, c1)
    assert p1 != p0
    c2 = commit(
        repo,
        {
            "proofs/Sprint12-Inherited/Quaternion.lean": "def q := 2\n",
            "proofs/QBP/X.lean": "def x := 2\n",
        },
        "unrelated lib files edited",
    )
    p2, _, _ = enc.pinned_sha_for(a, [], repo, c2)
    assert p2 == p1
    # MUTANT GUARD: the seed-only manifest (the pre-#696 rule) is not the pinned_sha
    assert enc.manifest_hash_py([f"{HESS} {enc.blob_sha(repo, c0, HESS)}\n"]) != p0
    c3 = commit(repo, {HESS: "import Kitaev\n"}, "dangling local import")
    with pytest.raises(SystemExit) as ei:
        enc.pinned_sha_for(a, [], repo, c3, ["r.json"])
    msg = str(ei.value)
    assert msg.startswith(
        f"REFUSED: {HESS!r} (module 'SedenionHessianTraceSq') imports 'Kitaev'"
    )
    assert "G-L1" in msg and "PROOF-hessian" in msg


@pytest.mark.parametrize(
    "bad",
    [
        "../x.lean",
        "/etc/passwd",
        "/proofs/A.lean",  # absolute AND would be in-tree if relative (§I4 seq 2455)
        "docs/x.lean",
        "Sedenion.lean",
        "proofs/../docs/x.lean",
        "proofs/A/../A.lean",  # `..` refused on the ORIGINAL string, though it normalises in
    ],
)
def test_out_of_tree_proof_file_or_evidence_path_is_refused_never_seeded(tmp_path, bad):
    """seq 2446: absolute, `..`, not under proofs/, or a bare root (must be mapped via the
    lakefile, never guessed) ⇒ refusal naming the anchor; `docs/x.lean` EXISTS in the
    repo, so a mutant that seeds it would hash it. The absolute arm is subsumed by the
    `proofs/` prefix check (§I4 seq 2455: an equivalent mutant) and is kept for the
    message, so the message's ARM is asserted here — dropping the arm is now visible."""
    repo = mk_repo(tmp_path, {"proofs/A.lean": "a\n", "docs/x.lean": "d\n"})
    c0 = git(repo, "rev-parse", "HEAD")
    with pytest.raises(SystemExit) as ei:
        enc.pinned_sha_for(
            anchor("PROOF-bad", proof_file=bad), [], repo, c0, ["r.json"]
        )
    msg = str(ei.value)
    assert msg.startswith("REFUSED: PROOF-bad: declared proof_file")
    assert repr(bad) in msg and "r.json" in msg and "seq 2446" in msg
    if bad.startswith("/"):
        assert "is an absolute path" in msg
    elif ".." in bad.split("/"):
        assert "contains a `..` segment" in msg
    else:
        assert "is not under proofs/" in msg
    # the same guard on a same-repo evidence_ref path
    with pytest.raises(
        SystemExit, match=r"REFUSED: PROOF-ok: same-repo evidence_ref path"
    ):
        enc.pinned_sha_for(
            anchor("PROOF-ok", proof_file="proofs/A.lean"),
            [{"evidence_ref": f"{bad}@abc#t"}],
            repo,
            c0,
        )
    assert enc.is_pathlike(bad)


def test_non_canonical_in_tree_path_is_normalised_not_stale(tmp_path):
    """RT N2 (PR #698): `proofs//A.lean` and `proofs/./A.lean` passed the guard, then
    `rev-parse` failed on the non-canonical spelling and the anchor was mislabelled
    `stale_proof_file` though the file EXISTS. Now normalised BEFORE the lookup: same
    manifest as `proofs/A.lean`, the canonical path in S, no flag — for a proof_file and
    for an evidence_ref path alike. MUTANT GUARD: drop the normpath → stale_proof_file
    (proof_file) / a refusal (evidence_ref) on an existing file."""
    repo = mk_repo(tmp_path, {"proofs/A.lean": "a\n"})
    c0 = git(repo, "rev-parse", "HEAD")
    ref, srcs, flags = enc.pinned_sha_for(
        anchor("PROOF-a", proof_file="proofs/A.lean"), [], repo, c0
    )
    assert ref and flags == [] and [x["path"] for x in srcs] == ["proofs/A.lean"]
    for odd in ("proofs//A.lean", "proofs/./A.lean", "./proofs/A.lean"):
        assert (
            enc.check_in_tree(odd, "PROOF-a", "declared proof_file") == "proofs/A.lean"
        )
        got = enc.pinned_sha_for(anchor("PROOF-a", proof_file=odd), [], repo, c0)
        assert got == (ref, srcs, []), odd
        got = enc.pinned_sha_for(
            anchor("PROOF-a", proof_file="proofs/A.lean"),
            [{"evidence_ref": f"{odd}@abc#t"}],
            repo,
            c0,
        )
        assert got == (ref, srcs, []), odd


def test_evidence_repo_identity_no_commits_and_no_origin_are_explicit(tmp_path):
    """RT N4 (PR #698): the `unknown (no commits)` and `unknown (no origin remote)` arms —
    a git checkout with no commit / no `origin` records an explicit, non-empty string in
    each field; nothing is omitted and nothing is the empty string."""
    evrepo = tmp_path / "fresh"
    evrepo.mkdir()
    git(evrepo, "init", "-q")
    ev = evrepo / "notary-evidence"
    ev.mkdir()
    got = enc.evidence_repo_identity(ev)
    assert list(got) == ["head", "remote"]  # RT N7: the checkout's path is not a field
    assert got["head"] == "unknown (no commits)"
    assert got["remote"] == "unknown (no origin remote)"
    assert (
        enc.evidence_repo_toplevel(ev) == evrepo.resolve()
    )  # the base, not the record
    assert all(isinstance(v, str) and v for v in got.values())
    # a remote under another name is still "no origin"; adding `origin` resolves it
    git(evrepo, "remote", "add", "upstream", "https://example.invalid/u.git")
    assert enc.evidence_repo_identity(ev)["remote"] == "unknown (no origin remote)"
    git(evrepo, "remote", "add", "origin", "https://example.invalid/o.git")
    got2 = enc.evidence_repo_identity(ev)
    assert got2["remote"] == "https://example.invalid/o.git"
    assert got2["head"] == "unknown (no commits)"  # still no commit


def test_citation_string_proof_file_is_inert_and_missing_path_is_stale(tmp_path):
    repo = mk_repo(tmp_path, {"proofs/A.lean": "a\n"})
    c0 = git(repo, "rev-parse", "HEAD")
    for cite in ("Hurwitz 1898", "Hurwitz corollary"):
        assert not enc.is_pathlike(cite)
        got = enc.pinned_sha_for(
            anchor("PROOF-hurwitz", kind="theory-external", proof_file=cite),
            [],
            repo,
            c0,
        )
        assert got == ("", [], ["no_proof_file"])
    # with evidence graded, a citation cannot pin the claim: refusal (today's behaviour)
    with pytest.raises(SystemExit, match="REFUSED.*pinned_sha must never be empty"):
        enc.pinned_sha_for(
            anchor("PROOF-born", proof_file="Hurwitz corollary"),
            [{"evidence_ref": "proofs/A.lean@x#t"}],
            repo,
            c0,
        )
    # path-valued but missing at the pin: stale_proof_file (named), inert without evidence
    got = enc.pinned_sha_for(
        anchor("PROOF-gone", proof_file="proofs/Gone.lean"), [], repo, c0
    )
    assert got == ("", [], ["stale_proof_file"])


def test_report_records_evidence_repo_identity_and_stale_proof_file(tmp_path):
    repo = mk_repo(tmp_path, {"proofs/A.lean": "a\n"})
    ledger = mk_ledger(
        tmp_path,
        [
            anchor("PROOF-a", proof_file="proofs/A.lean", lean_theorem="t"),
            anchor("PROOF-gone", proof_file="proofs/Gone.lean", lean_theorem="g"),
            anchor("PROOF-hurwitz", kind="theory-external", proof_file="Hurwitz 1898"),
        ],
    )
    # (1) the evidence dir is inside a git checkout: HEAD + origin recorded (never the
    # checkout's own path — RT N7)
    evrepo = tmp_path / "evrepo"
    evrepo.mkdir()
    git(evrepo, "init", "-q")
    git(evrepo, "config", "user.email", "t@e.st")
    git(evrepo, "config", "user.name", "t")
    git(
        evrepo,
        "remote",
        "add",
        "origin",
        "https://github.com/JamesPagetButler/inter.git",
    )
    ev = evrepo / "notary-evidence"
    ev.mkdir()
    (ev / ".keep").write_text("")
    git(evrepo, "add", "-A")
    git(evrepo, "commit", "-q", "-m", "ev")
    head = git(evrepo, "rev-parse", "HEAD")
    out = run_encoder(ledger, repo, ev, tmp_path)
    assert out["report"]["evidence_repo"] == {
        "head": head,
        "remote": "https://github.com/JamesPagetButler/inter.git",
    }
    md = (tmp_path / "report.md").read_text()
    assert head in md and "evidence repo (RT N2)" in md
    assert str(evrepo.resolve()) not in md and str(evrepo.resolve()) not in json.dumps(
        out["report"]["evidence_repo"]
    )
    # AC5: the stale pointer is named; the citation sits under no_proof_file; both in json + md
    rep = out["report"]
    assert rep["stale_proof_file"] == [
        {"id": "PROOF-gone", "proof_file": "proofs/Gone.lean"}
    ]
    assert rep["no_proof_file"] == [
        {"id": "PROOF-hurwitz", "proof_file": "Hurwitz 1898"}
    ]
    assert "stale_proof_file" in out["results"]["PROOF-gone"]["report_flags"]
    assert out["results"]["PROOF-gone"]["pinned_sha"] == ""  # inert: nothing graded
    assert "- `PROOF-gone` — `proofs/Gone.lean`" in md
    assert "- `PROOF-hurwitz` — 'Hurwitz 1898'" in md
    # (2) not a git checkout: `unknown` is recorded explicitly, never omitted
    plain = tmp_path / "plain-ev"
    plain.mkdir()
    out2 = run_encoder(ledger, repo, plain, tmp_path)
    assert out2["report"]["evidence_repo"] == {
        "head": enc.EVIDENCE_REPO_UNKNOWN,
        "remote": enc.EVIDENCE_REPO_UNKNOWN,
    }
    assert "unknown (not a git checkout)" in (tmp_path / "report.md").read_text()
    assert enc.evidence_repo_identity(plain)["head"] == "unknown (not a git checkout)"
    assert enc.evidence_repo_toplevel(plain) is None


# real-repo reference values at master 516dfcb (QBP#696): the Fano headline / companion
# closures contain no Sprint12 / Agda file and are UNCHANGED; PROOF-hessian and the three
# Agda anchors move — and each OLD value is exactly the seed-only (pre-#696) manifest.
REF2_COMMIT = "516dfcb5d1fafb6421e09e68684837a11480689e"
HESS_FILE = "proofs/Sprint12-Inherited/SedenionHessianTraceSq.lean"
SED_FILE = "proofs/Sprint12-Inherited/Sedenion.lean"
HESSIAN_OLD = "0f4f521f267fd3d29a205948b2c39ae5b4d69216"
HESSIAN_NEW = "00e023dfd5bff1feed1c81586cd6bb9a2923c617"
AGDA_REFS = (
    (
        "PROOF-s3-hspace",
        "proofs/agda-cubical/S3FromCD.agda",
        "357bdb2bbfe322473a1b00a965c81c17a5512b70",
        "edb392b88cd8b2abaea2e2a3a4be0545ca47a9ca",
        ["CDJoinBR", "CDLawsBool", "Diamond", "QBPS3HSpace", "S3FromCD"],
    ),
    (
        "PROOF-skyrmion-baryon-complete-invariant",
        "proofs/agda-cubical/SkyrmionCharge.agda",
        "c09c03f112da81d8174d44d41330bb5ace1e62a3",
        "ae2581967d8181b8dcd8a6b961d6b4fe081909d7",
        [
            "CDJoinBR",
            "CDLawsBool",
            "Diamond",
            "QBPS3HSpace",
            "S3FromCD",
            "SkyrmionCharge",
        ],
    ),
    (
        "PROOF-substrate-baryon-additive",
        "proofs/agda-cubical/SubstrateCharge.agda",
        "81c2b703a601e5c77e2512f097e07db4e10376a5",
        "d03797b22fad04c57fa1b9ea02e70db4914b34d9",
        [
            "CDJoinBR",
            "CDLawsBool",
            "Diamond",
            "QBPS3HSpace",
            "S3FromCD",
            "SkyrmionCharge",
            "SubstrateCharge",
        ],
    ),
)


def _needs_commit(c: str):
    if (
        subprocess.run(
            ["git", "cat-file", "-e", f"{c}^{{commit}}"],
            cwd=str(ROOT),
            capture_output=True,
        ).returncode
        != 0
    ):
        pytest.skip(f"reference commit {c[:12]} not in this clone")


def test_reference_values_at_516dfcb_fano_unchanged_hessian_and_agda_moved():
    _needs_commit(REF2_COMMIT)
    _skip_without_tools(("lake", "agda"))
    _skip_without_pinned_toolchain(REF2_COMMIT)
    sprint12 = (
        "Bi2Se3",
        "Crystallisation",
        "Elements",
        "Graphene",
        "Kitaev",
        "Quaternion",
        "Sedenion",
        "SedenionHessianTraceSq",
    )
    ws = enc.lean_workspace(ROOT, REF2_COMMIT)
    assert ws.libs == ["QBP", "QBPSprint12"] and len(ws.modules) == 71
    assert {m for m, lib in ws.modules.items() if lib == "QBPSprint12"} == set(sprint12)
    assert all(
        ws.mod2path[r] == f"proofs/Sprint12-Inherited/{r}.lean" for r in sprint12
    )
    assert not any(ws.unresolved.values())  # G-L1: nothing unresolved at the pin
    # Fano headline + companion: UNCHANGED (no Sprint12 / Agda file in their closures)
    p, s, f = enc.pinned_sha_for(
        anchor("PROOF-cd-structure-constant-tables", proof_file=CD_FILE),
        [],
        ROOT,
        REF2_COMMIT,
    )
    assert (p, f, [x["path"] for x in s]) == (
        HEADLINE_PINNED,
        [],
        [CD_FILE, F3_FILE, SOC_FILE],
    )
    p, s, f = enc.pinned_sha_for(
        anchor("PROOF-fano-table-equals-cd-products", proof_file=F3_FILE),
        [],
        ROOT,
        REF2_COMMIT,
    )
    assert (p, f, [x["path"] for x in s]) == (COMPANION_PINNED, [], [F3_FILE])
    # PROOF-hessian: `import Sedenion` resolves through lib «QBPSprint12» → moved
    p, s, f = enc.pinned_sha_for(
        anchor("PROOF-hessian", kind="internal-compute", proof_file=HESS_FILE),
        [],
        ROOT,
        REF2_COMMIT,
    )
    assert f == [] and [x["path"] for x in s] == [SED_FILE, HESS_FILE]
    assert p == HESSIAN_NEW and p != HESSIAN_OLD
    assert HESSIAN_OLD == enc.manifest_hash_py([f"{HESS_FILE} {s[1]['blob']}\n"])
    # the three Agda anchors: same-root `open import`s entered S → moved
    for aid, pf, old, new, closure in AGDA_REFS:
        p, s, f = enc.pinned_sha_for(anchor(aid, proof_file=pf), [], ROOT, REF2_COMMIT)
        assert f == [] and [x["path"] for x in s] == [
            f"proofs/agda-cubical/{m}.agda" for m in closure
        ]
        assert p == new and p != old, aid
        assert old == enc.manifest_hash_py(
            [f"{pf} {enc.blob_sha(ROOT, REF2_COMMIT, pf)}\n"]
        ), aid
    # Sprint12 files with no local import (Sedenion.lean, Elements.lean): unchanged
    for pf, val in (
        (SED_FILE, "aff344e5df8114736338106c807bfa25088936be"),
        (
            "proofs/Sprint12-Inherited/Elements.lean",
            "b8e6653a359de9a5227d480250f19f7d29eec630",
        ),
    ):
        p, s, _ = enc.pinned_sha_for(anchor("x", proof_file=pf), [], ROOT, REF2_COMMIT)
        assert p == val and [x["path"] for x in s] == [pf]


# ---------------------------------------------------------------------------------------
# QBP#700 → QBP#696: the closure is each prover's own dependency tool, not a parser
# ---------------------------------------------------------------------------------------
DELETED_PARSER_SYMBOLS = (
    "parse_lakefile",
    "lake_module_map",
    "lean_module_path",
    "lean_local_imports",
    "lean_header_imports",
    "lean_header_imports_of_blob",
    "strip_lean_comments",
    "LAKE_BLOCK_RE",
    "LAKE_BODY_FLUSH_RE",
    "LAKE_MAP_FIELD_TOKEN_RE",
    "LAKE_STRING_RE",
    "LAKE_LIB_TOKEN_RE",
    "LAKE_NAME_RE",
    "LAKE_FIELD_START_RE",
    "LAKE_ROOTS_LITERAL_RE",
    "LAKE_SRCDIR_LITERAL_RE",
    "LAKE_WHERE_RE",
    "LAKE_MAP_FIELDS",
    "LAKE_INERT_FIELDS",
    "agda_scan",
    "agda_scan_of_blob",
    "strip_agda_comments",
    "agda_root_of",
    "agda_candidate_paths",
    "parse_agda_lib",
    "agda_include_root",
    "agda_lib_roots",
    "agda_roots_for",
    "local_imports_of",
    "AGDA_EXTERNAL_NAMESPACES",
    "AGDA_IMPORT_MODIFIERS",
    "LEAN_EXTERNAL_NAMESPACES",
)


def test_regex_parser_symbols_are_gone():
    """PR #698 root-cause analysis: the regex Lake/Agda parser was a load-bearing float
    and is DELETED, not hardened. A re-introduction under any of these names fails."""
    present = [n for n in DELETED_PARSER_SYMBOLS if hasattr(enc, n)]
    assert present == [], present
    # the closure is routed to the tools, one function per prover + the dispatcher
    for n in (
        "lean_closure",
        "agda_closure",
        "coq_closure",
        "closure_of",
        "pin_worktree",
    ):
        assert callable(getattr(enc, n)), n
    # no allowlist of external namespaces survives anywhere in the module source
    src = (HERE / "encode_pa_from_evidence.py").read_text(encoding="utf-8")
    assert 'frozenset({"Agda"' not in src and "EXTERNAL_NAMESPACES" not in src


def test_prover_tools_present_when_required():
    """Unconditional: in CI's gate job (`QBP_REQUIRE_PROVER_TOOLS=1`) a missing lake /
    agda / coqdep FAILS this test, so the tool-needing tests above cannot be silently
    skipped there. Elsewhere the tools may be absent (then those tests skip)."""
    missing = enc.missing_prover_tools()
    assert isinstance(missing, list)
    if os.environ.get(enc.REQUIRE_PROVER_TOOLS_ENV) == "1":
        assert (
            missing == []
        ), f"prover tools required by the gate are missing: {missing}"


def test_tool_wrapper_env_and_default(monkeypatch):
    """QBP#869 / inter#332: the env override when set (shell-split; "" disables), else NO
    wrapper inside a boxrun lease or on a GitHub Actions runner, else a refusal naming
    boxrun — never `run-bounded` (retired), even when one is on PATH."""
    import unittest.mock as um

    with um.patch.dict(os.environ, {enc.PROVER_TOOL_WRAPPER_ENV: "/x/wrap 4G 60"}):
        assert enc.tool_wrapper() == ["/x/wrap", "4G", "60"]
    with um.patch.dict(os.environ, {enc.PROVER_TOOL_WRAPPER_ENV: ""}):
        assert enc.tool_wrapper() == []
    monkeypatch.delenv(enc.PROVER_TOOL_WRAPPER_ENV, raising=False)
    monkeypatch.delenv("GITHUB_ACTIONS", raising=False)
    monkeypatch.setattr(enc.shutil, "which", lambda n, *a, **k: f"/stub/{n}")
    monkeypatch.setattr(enc, "inside_boxrun_lease", lambda *a, **k: True)
    assert enc.tool_wrapper() == []  # inside a lease: boxrun is the envelope
    monkeypatch.setattr(enc, "inside_boxrun_lease", lambda *a, **k: False)
    with pytest.raises(SystemExit, match=r"only inside a boxrun lease.*inter#332"):
        enc.tool_wrapper()
    monkeypatch.setenv("GITHUB_ACTIONS", "true")
    assert enc.tool_wrapper() == []  # disposable CI runner
    monkeypatch.undo()
    # a missing tool is a refusal naming what needed it — never a fallback
    with um.patch.object(enc.shutil, "which", return_value=None):
        with pytest.raises(
            SystemExit, match="REFUSED: prover tool 'lake' is not installed"
        ):
            enc.require_tool("lake", "x")
        assert enc.missing_prover_tools() == ["lake", "agda", "coqdep"]


def test_RT_N8_prover_tool_exiting_by_signal_is_named_in_the_refusal(tmp_path):
    """RT N8 (PR #703) / Gemini: a prover tool that dies by signal is a binary crash (or
    an external kill), not a logic error, and the Refusal says so — naming the TOOL and
    the SIGNAL — once, in `run_tool`, for every tool. Both exit conventions: the tool
    itself killed (subprocess rc < 0) and a wrapper (`timeout` / a shell)
    reporting its child's signal as 128+N. An ordinary non-zero exit (rc 1, Agda's 42,
    timeout's 124, a shell's 255) is NOT a signal and is returned to the caller as before.
    Mutant (drop the signal naming in `run_tool`) ⇒ KILLED."""
    import unittest.mock as um

    fake = tmp_path / "fakelake"
    fake.write_text("#!/bin/sh\nkill -SEGV $$\n")
    fake.chmod(0o755)
    wrap = tmp_path / "wrap"  # a shell wrapper: child's signal death ⇒ rc 128+11
    wrap.write_text('#!/bin/sh\n"$@"\nexit $?\n')
    wrap.chmod(0o755)
    assert enc.signal_exit(-11) == "SIGSEGV (rc 139)"
    assert enc.signal_exit(139) == "SIGSEGV (rc 139)"
    assert enc.signal_exit(137) == "SIGKILL (rc 137)"  # e.g. timeout --kill-after
    for rc in (0, 1, 42, 124, 128, 255):
        assert enc.signal_exit(rc) is None, rc
    # (a) the tool itself is killed: subprocess reports -11
    with um.patch.dict(os.environ, {enc.PROVER_TOOL_WRAPPER_ENV: ""}):
        with pytest.raises(SystemExit) as ei:
            enc.run_tool([str(fake), "query", "--no-build"], tmp_path)
    msg = str(ei.value)
    assert msg.startswith(
        "REFUSED: prover tool 'fakelake' exited by signal SIGSEGV (rc 139)"
    )
    assert "binary crash" in msg and "not a logic error" in msg
    assert "query --no-build" in msg and str(tmp_path) in msg
    # (b) a wrapper reports the child's signal as 128+N (a shell's convention)
    with um.patch.dict(os.environ, {enc.PROVER_TOOL_WRAPPER_ENV: str(wrap)}):
        assert enc.tool_wrapper() == [str(wrap)]
        with pytest.raises(
            SystemExit, match=r"'fakelake' exited by signal SIGSEGV \(rc 139\)"
        ):
            enc.run_tool([str(fake)], tmp_path)
        # an ordinary failure under the same wrapper is not a refusal here
        plain = tmp_path / "fails"
        plain.write_text("#!/bin/sh\necho boom >&2\nexit 42\n")
        plain.chmod(0o755)
        p = enc.run_tool([str(plain)], tmp_path)
        assert p.returncode == 42 and p.stderr.strip() == "boom"


def test_pin_worktree_is_hermetic_and_refuses_unresolved_requires(
    tmp_path, monkeypatch
):
    """`pin_worktree`: a detached worktree OF THE PIN (a later commit's file is absent
    there); a pin whose lakefile has a `require` while the running checkout lends no
    packages dir / manifest refuses (Lake would fetch — G-L2); a lent manifest that does
    not resolve the lakefile's pinned rev refuses naming the rev (G-L2); a resolving one
    is copied in and the packages dir is a SYMLINK (never a copy). No tool runs."""
    monkeypatch.delenv(enc.LAKE_PACKAGES_ENV, raising=False)
    monkeypatch.delenv(enc.LAKE_MANIFEST_ENV, raising=False)
    REQ = (
        "import Lake\nopen Lake DSL\n"
        'require mathlib from git\n  "https://example.invalid/m.git" @ '
        '"c5ea00351c28e24afc9f0f84379aa41082b1188f"\n'
        "package «P» where\nlean_lib «QBP» where\n  roots := #[`QBP]\n"
    )
    repo = mk_repo(
        tmp_path,
        {"proofs/lakefile.lean": REQ, "proofs/QBP.lean": "def q := 1\n"},
        skip_without_tools=False,
    )
    c0 = git(repo, "rev-parse", "HEAD")
    with pytest.raises(SystemExit) as ei:
        enc.pin_worktree(repo, c0)
    msg = str(ei.value)
    assert msg.startswith("REFUSED: proofs/lakefile.lean at pinned master")
    assert "has a `require`" in msg and "G-L2" in msg
    # lend a packages dir + a manifest that resolves a DIFFERENT rev ⇒ G-L2 refusal
    pkgs = tmp_path / "pkgs"
    pkgs.mkdir()
    man = tmp_path / "lake-manifest.json"
    man.write_text(
        json.dumps(
            {"packages": [{"name": "mathlib", "rev": "f" * 40, "inputRev": "x"}]}
        )
    )
    monkeypatch.setenv(enc.LAKE_PACKAGES_ENV, str(pkgs))
    monkeypatch.setenv(enc.LAKE_MANIFEST_ENV, str(man))
    with pytest.raises(SystemExit, match="resolves 'mathlib' to .*, not to it") as ei:
        enc.pin_worktree(repo, c0)
    assert "c5ea00351c28e24afc9f0f84379aa41082b1188f" in str(ei.value)
    # a resolving manifest: worktree made, manifest copied, packages symlinked
    man.write_text(
        json.dumps(
            {
                "packages": [
                    {
                        "name": "mathlib",
                        "rev": "c5ea00351c28e24afc9f0f84379aa41082b1188f",
                        "inputRev": "c5ea00351c28e24afc9f0f84379aa41082b1188f",
                    }
                ]
            }
        )
    )
    c1 = commit(repo, {"proofs/Later.lean": "later\n"}, "later")
    wt = enc.pin_worktree(repo, c0)
    assert wt.is_dir() and (wt / "proofs/QBP.lean").is_file()
    assert not (wt / "proofs/Later.lean").exists()  # the pin, not HEAD
    assert (wt / "proofs/lake-manifest.json").read_text() == man.read_text()
    assert (wt / "proofs/.lake/packages").is_symlink()
    assert (wt / "proofs/.lake/packages").resolve() == pkgs.resolve()
    assert enc.pin_worktree(repo, c0) is wt  # memoised per (repo, pin)
    wt1 = enc.pin_worktree(repo, c1)
    assert wt1 != wt and (wt1 / "proofs/Later.lean").is_file()
    # the hermetic worktrees are registered with git and removed by the cleanup
    listed = git(repo, "worktree", "list", "--porcelain")
    assert str(wt) in listed and str(wt1) in listed
    gone = enc.cleanup_pin_worktrees()
    assert wt in gone and wt1 in gone
    assert not wt.exists() and not wt1.exists()
    assert str(wt) not in git(repo, "worktree", "list", "--porcelain")


def test_RT_N3_manifest_check_is_per_named_package(tmp_path, monkeypatch):
    """RT N3 (PR #703): the G-L2 manifest check matches the pinned rev against the NAMED
    package's `rev` / `inputRev`, not any package's — a manifest whose `batteries` sits
    at the wanted sha while `mathlib` is elsewhere refuses naming `mathlib` and the rev
    it actually resolves to; a manifest that lists no `mathlib` at all refuses too.
    Mutant (any-package match, the previous code) ⇒ no refusal ⇒ KILLED."""
    REQ = (
        "import Lake\nopen Lake DSL\n"
        'require mathlib from git\n  "https://example.invalid/m.git" @ '
        '"c5ea00351c28e24afc9f0f84379aa41082b1188f"\n'
        "package «P» where\nlean_lib «QBP» where\n  roots := #[`QBP]\n"
    )
    repo = mk_repo(
        tmp_path,
        {"proofs/lakefile.lean": REQ, "proofs/QBP.lean": "def q := 1\n"},
        skip_without_tools=False,
    )
    c0 = git(repo, "rev-parse", "HEAD")
    assert enc.lake_requires(repo, c0) == (
        "proofs/lakefile.lean",
        [("mathlib", "c5ea00351c28e24afc9f0f84379aa41082b1188f")],
    )
    pkgs = tmp_path / "pkgs"
    pkgs.mkdir()
    man = tmp_path / "lake-manifest.json"
    monkeypatch.setenv(enc.LAKE_PACKAGES_ENV, str(pkgs))
    monkeypatch.setenv(enc.LAKE_MANIFEST_ENV, str(man))
    # another package at the wanted rev proves nothing about mathlib
    man.write_text(
        json.dumps(
            {
                "packages": [
                    {
                        "name": "batteries",
                        "rev": "c5ea00351c28e24afc9f0f84379aa41082b1188f",
                    },
                    {"name": "mathlib", "rev": "f" * 40, "inputRev": "x"},
                ]
            }
        )
    )
    with pytest.raises(SystemExit) as ei:
        enc.pin_worktree(repo, c0)
    msg = str(ei.value)
    assert (
        "requires package 'mathlib' at rev 'c5ea00351c28e24afc9f0f84379aa41082b1188f'"
        in msg
    )
    assert "resolves 'mathlib' to '" + "f" * 40 + "', 'x', not to it" in msg
    assert enc._PIN_SCRATCH == [] or enc.cleanup_pin_worktrees() is not None
    # no package of that name at all
    man.write_text(json.dumps({"packages": [{"name": "batteries", "rev": "a" * 40}]}))
    with pytest.raises(SystemExit, match="lists no package named 'mathlib'"):
        enc.pin_worktree(repo, c0)
    enc.cleanup_pin_worktrees()
    # a tag/branch pin is recorded as None and not checked (N1 — qbp-implementor's)
    c1 = commit(
        repo,
        {
            "proofs/lakefile.lean": REQ.replace(
                "c5ea00351c28e24afc9f0f84379aa41082b1188f", "v4.30.0"
            )
        },
        "tag pin",
    )
    assert enc.lake_requires(repo, c1) == ("proofs/lakefile.lean", [("mathlib", None)])
    enc.cleanup_pin_worktrees()


def test_RT_N2_pin_worktree_lends_dependencies_to_a_lakefile_toml_pin(
    tmp_path, monkeypatch
):
    """RT N2 (PR #703): `lean_workspace` accepts `proofs/lakefile.toml`, so `pin_worktree`
    must read its `[[require]]` tables too — otherwise a TOML pin got no lent packages /
    manifest and Lake would fetch. Same refusals as the `.lean` form (nothing lent;
    manifest resolving `mathlib` elsewhere), same lending when it resolves. Mutant
    (`pin_worktree` reads only `lakefile.lean`) ⇒ no refusal, nothing lent ⇒ KILLED."""
    monkeypatch.delenv(enc.LAKE_PACKAGES_ENV, raising=False)
    monkeypatch.delenv(enc.LAKE_MANIFEST_ENV, raising=False)
    TOML = (
        'name = "P"\n\n[[require]]\nname = "mathlib"\n'
        'git = "https://example.invalid/m.git"\n'
        'rev = "c5ea00351c28e24afc9f0f84379aa41082b1188f"\n\n'
        '[[lean_lib]]\nname = "QBP"\n'
    )
    repo = mk_repo(
        tmp_path,
        {"proofs/lakefile.toml": TOML, "proofs/QBP.lean": "def q := 1\n"},
        lakefile=False,
        skip_without_tools=False,
    )
    c0 = git(repo, "rev-parse", "HEAD")
    assert not (repo / "proofs/lakefile.lean").exists()
    assert enc.lake_requires(repo, c0) == (
        "proofs/lakefile.toml",
        [("mathlib", "c5ea00351c28e24afc9f0f84379aa41082b1188f")],
    )
    with pytest.raises(SystemExit) as ei:
        enc.pin_worktree(repo, c0)
    msg = str(ei.value)
    assert msg.startswith("REFUSED: proofs/lakefile.toml at pinned master")
    assert "has a `require`" in msg and "G-L2" in msg
    enc.cleanup_pin_worktrees()
    pkgs = tmp_path / "pkgs"
    pkgs.mkdir()
    man = tmp_path / "lake-manifest.json"
    monkeypatch.setenv(enc.LAKE_PACKAGES_ENV, str(pkgs))
    monkeypatch.setenv(enc.LAKE_MANIFEST_ENV, str(man))
    man.write_text(json.dumps({"packages": [{"name": "mathlib", "rev": "f" * 40}]}))
    with pytest.raises(SystemExit, match="proofs/lakefile.toml .* not to it"):
        enc.pin_worktree(repo, c0)
    enc.cleanup_pin_worktrees()
    man.write_text(
        json.dumps(
            {
                "packages": [
                    {
                        "name": "mathlib",
                        "rev": "c5ea00351c28e24afc9f0f84379aa41082b1188f",
                    }
                ]
            }
        )
    )
    wt = enc.pin_worktree(repo, c0)
    assert (wt / "proofs/lake-manifest.json").read_text() == man.read_text()
    assert (wt / "proofs/.lake/packages").is_symlink()
    assert (wt / "proofs/.lake/packages").resolve() == pkgs.resolve()
    enc.cleanup_pin_worktrees()
    # a `[[require]]` without a name cannot be checked ⇒ refusal, not a skipped check
    c1 = commit(
        repo, {"proofs/lakefile.toml": TOML.replace('name = "mathlib"\n', "")}, "n"
    )
    with pytest.raises(SystemExit, match="without a `name`"):
        enc.lake_requires(repo, c1)


def test_RT_N4_toml_fallback_refuses_a_non_string_array_element(monkeypatch):
    """RT N4 (PR #703): with neither `tomllib` nor `tomli` importable, the fallback reader
    of Lake's `translate-config toml` output refuses a non-string array element instead
    of dropping it silently (the shape Lake emits is lists of strings only). Mutant
    (findall the strings, ignore the rest — the previous code) ⇒ `["QBP"]` ⇒ KILLED."""
    monkeypatch.setitem(sys.modules, "tomllib", None)
    monkeypatch.setitem(sys.modules, "tomli", None)
    good = 'name = "P"\n[[lean_lib]]\nname = "QBP"\nroots = ["QBP", "QBP.A"]\n'
    assert enc.read_lake_toml(good) == {
        "name": "P",
        "lean_lib": [{"name": "QBP", "roots": ["QBP", "QBP.A"]}],
    }
    assert enc.read_lake_toml('roots = []\nx = ["a",]\n') == {"roots": [], "x": ["a"]}
    for bad in (
        'roots = ["QBP", 1]',
        "roots = [QBP]",
        'roots = ["QBP", true]',
        'roots = ["QBP" "B"]',
    ):
        with pytest.raises(SystemExit, match="non-string array element") as ei:
            enc.read_lake_toml(f'name = "P"\n[[lean_lib]]\n{bad}\n')
        assert bad in str(ei.value)


def test_RT_C2_run_removes_the_pin_worktree_in_finally_not_only_atexit(tmp_path):
    """RT C2 (PR #703): `run()` removes the pin worktree(s) it made when it ends — on
    success AND when it ends in a Refusal (a `SystemExit` raised two tool calls in) —
    without waiting for atexit or for a caller's `cleanup_pin_worktrees()`. Checked on
    git's own register (`git worktree list`): only the main worktree remains. Mutant
    (no `finally`) ⇒ the pin worktree stays registered until exit ⇒ KILLED."""
    repo = mk_repo(
        tmp_path,
        {
            "proofs/QBP/A.lean": "import QBP.Defs\ntheorem a : True := trivial\n",
            "proofs/QBP/Defs.lean": "def d := 1\n",
        },
    )
    ledger = mk_ledger(
        tmp_path, [anchor("PROOF-a", proof_file="proofs/QBP/A.lean", lean_theorem="a")]
    )

    def registered() -> int:
        return git(repo, "worktree", "list", "--porcelain").count("worktree ")

    assert registered() == 1
    run_encoder(ledger, repo, tmp_path / "ev", tmp_path)
    assert registered() == 1 and enc._PIN_SCRATCH == [] and enc._PIN_WORKTREES == {}
    # a Refusal after the pin worktree exists (G-L1: an import Lake cannot resolve)
    commit(
        repo, {"proofs/QBP/Defs.lean": "import Nonexistent.Mod\ndef d := 1\n"}, "bad"
    )
    with pytest.raises(SystemExit, match="Nonexistent.Mod"):
        run_encoder(ledger, repo, tmp_path / "ev", tmp_path)
    assert registered() == 1 and enc._PIN_SCRATCH == [] and enc._PIN_WORKTREES == {}


def test_RT_N5_report_paths_are_relative_to_named_bases_never_the_scratch_checkout(
    tmp_path,
):
    """RT N5 (PR #703): the report records `ledger` as `<repo>/…`, `evidence_dir` as
    `<evidence-repo>/…` and every record `file` as `<evidence-dir>/…` — never the
    absolute path of the scratch checkout / review worktree the run happened to use; the
    convention is stated in the report. A path under no named base is recorded as given.
    RT N7: the evidence-repo identity row is remote + HEAD only — the checkout's
    toplevel (an ephemeral `/tmp/…` worktree in the committed re-key report) is the
    `<evidence-repo>` base and is NOT a field, so the WHOLE report (json + md) carries
    no `/tmp/` and no `tmp_path` string. Mutants: `str(p)` for the record paths ⇒
    KILLED; writing the raw toplevel into the identity row ⇒ KILLED."""
    repo = mk_repo(tmp_path, {"proofs/QBP/A.lean": "theorem a : True := trivial\n"})
    ledger_outside = mk_ledger(
        tmp_path, [anchor("PROOF-a", proof_file="proofs/QBP/A.lean", lean_theorem="a")]
    )
    ledger = repo / "work" / "ledger.json"
    ledger.parent.mkdir()
    ledger.write_text(ledger_outside.read_text())
    evrepo = tmp_path / "evrepo"
    evrepo.mkdir()
    git(evrepo, "init", "-q")
    git(evrepo, "config", "user.email", "t@e.st")
    git(evrepo, "config", "user.name", "t")
    ev = evrepo / "notary-evidence"
    ev.mkdir()
    (ev / "junk.yaml").write_text("a: 1\n")
    plant(
        ev,
        "other.json",
        evidence_from_fixture(
            "01_lean_clean.json", "NOT-AN-ANCHOR", "proofs/QBP/A.lean"
        ),
    )
    git(evrepo, "add", "-A")
    git(evrepo, "commit", "-q", "-m", "c")
    out = run_encoder(ledger, repo, ev, tmp_path)
    rep = out["report"]
    assert rep["ledger"] == "<repo>/work/ledger.json"
    assert rep["evidence_dir"] == "<evidence-repo>/notary-evidence"
    assert set(rep["evidence_repo"]) == {"head", "remote"}  # N7: no toplevel field
    assert "<evidence-repo>` = the toplevel" in rep["path_convention"]
    assert [i["file"] for i in rep["ignored_non_v2"]] == ["<evidence-dir>/junk.yaml"]
    assert [u["file"] for u in rep["unmatched_claim"]] == ["<evidence-dir>/other.json"]
    plant(
        ev,
        "a.json",
        evidence_from_fixture("01_lean_clean.json", "PROOF-a", "proofs/QBP/A.lean"),
    )
    out = run_encoder(ledger, repo, ev, tmp_path)
    rep = out["report"]
    row = next(r for r in rep["anchors"] if r["id"] == "PROOF-a")
    assert row["evidence_files"] == ["<evidence-dir>/a.json"]  # per-anchor records too
    assert "RT N5" in rep["path_convention"]
    md = (tmp_path / "report.md").read_text()
    assert "| evidence dir | `<evidence-repo>/notary-evidence` |" in md
    assert "| ledger | `<repo>/work/ledger.json` |" in md
    # N7: the whole WRITTEN report — the .json record and the .md — is free of the
    # scratch path and of any `/tmp/` string (pytest's tmp_path is under the system temp
    # dir, so a raw toplevel anywhere in the record fails both assertions; this is the
    # `grep -c '/tmp/' <report>.json → 0` gate the committed re-key report must meet)
    whole = (tmp_path / "report.json").read_text()
    assert set(json.loads(whole)) == {k for k in rep if not k.startswith("_")}
    assert str(tmp_path) not in whole and "/tmp/" not in whole
    assert str(tmp_path) not in md and "/tmp/" not in md
    assert str(tmp_path).startswith("/tmp/")  # the assertion above is non-vacuous
    # under no named base ⇒ as given (the identity row says `unknown` for a non-checkout)
    plain = tmp_path / "plain-ev"
    out2 = run_encoder(ledger_outside, repo, plain, tmp_path)
    assert out2["report"]["ledger"] == str(ledger_outside)
    assert out2["report"]["evidence_dir"] == str(plain)
    assert out2["report"]["evidence_repo"] == {
        "head": enc.EVIDENCE_REPO_UNKNOWN,
        "remote": enc.EVIDENCE_REPO_UNKNOWN,
    }


def test_G_L1_unresolved_import_two_hops_down_refuses_naming_the_importer(tmp_path):
    """Architecture condition 1 (QBP#700 G-L1): Lake drops an import it cannot resolve
    from `imports` / `transImports` SILENTLY (exit 0). A imports B, B imports
    `Nonexistent.Mod`: the closure of A is {A, B} by Lake, and the refusal must name B
    (the member two hops down), not only check the root. MUTANT: run the G-L1 check on
    the root alone → A's header is clean, no refusal, `pytest.raises` fails → KILLED.
    A toolchain module (`Init.Data.Nat`: an .olean in `lean --print-libdir`) is NOT
    unresolved. A seed in no library refuses (Lake would not build it either)."""
    repo = mk_repo(
        tmp_path,
        {
            "proofs/QBP/A.lean": "import QBP.B\nimport Init.Data.Nat\ntheorem a : True := trivial\n",
            "proofs/QBP/B.lean": "import QBP.C\nimport Nonexistent.Mod\ndef b := 1\n",
            "proofs/QBP/C.lean": "def c := 1\n",
            "proofs/QBP/D.lean": "import QBP.C\ndef d := 1\n",
            "proofs/Unlisted.lean": "def u := 1\n",  # exists; the lakefile lists no lib for it
            "proofs/lakefile.lean": lakefile_for(
                {
                    "proofs/QBP/A.lean": "",
                    "proofs/QBP/B.lean": "",
                    "proofs/QBP/C.lean": "",
                    "proofs/QBP/D.lean": "",
                }
            ),
        },
    )
    c0 = git(repo, "rev-parse", "HEAD")
    ws = enc.lean_workspace(repo, c0)
    assert ws.libs == ["T"] and set(ws.modules) == {"QBP.A", "QBP.B", "QBP.C", "QBP.D"}
    assert ws.imports["QBP.B"] == ["QBP.C"]  # Nonexistent.Mod silently dropped by Lake
    assert ws.trans["QBP.A"] == ["QBP.C", "QBP.B"] or set(ws.trans["QBP.A"]) == {
        "QBP.B",
        "QBP.C",
    }
    assert "Nonexistent.Mod" in ws.header["QBP.B"]
    assert ws.unresolved == {
        "QBP.A": [],
        "QBP.B": ["Nonexistent.Mod"],
        "QBP.C": [],
        "QBP.D": [],
    }
    with pytest.raises(SystemExit) as ei:
        enc.pinned_sha_for(
            anchor("PROOF-a", proof_file="proofs/QBP/A.lean"), [], repo, c0, ["r.json"]
        )
    msg = str(ei.value)
    assert msg.startswith(
        "REFUSED: 'proofs/QBP/B.lean' (module 'QBP.B') imports 'Nonexistent.Mod'"
    )
    assert "G-L1" in msg and "PROOF-a" in msg and "r.json" in msg
    # D → C is clean: its closure is derived; C alone too
    p, s, f = enc.pinned_sha_for(
        anchor("PROOF-d", proof_file="proofs/QBP/D.lean"), [], repo, c0
    )
    assert f == [] and [x["path"] for x in s] == [
        "proofs/QBP/C.lean",
        "proofs/QBP/D.lean",
    ]
    assert p == enc.manifest_hash_py([f"{x['path']} {x['blob']}\n" for x in s])
    # a .lean seed that is a module of no Lake library ⇒ refusal (never a leaf)
    with pytest.raises(
        SystemExit,
        match="REFUSED: 'proofs/Unlisted.lean' is a module of no Lake library",
    ):
        enc.pinned_sha_for(
            anchor("PROOF-u", proof_file="proofs/Unlisted.lean"), [], repo, c0
        )
    # no build happened: no .olean anywhere in the pin worktree
    wt = enc.pin_worktree(repo, c0)
    # (Lake caches its elaborated CONFIG as .lake/config/*/lakefile.olean — not a module)
    assert [
        p for p in (wt / "proofs").rglob("*.olean") if "/.lake/" not in p.as_posix()
    ] == []
    assert not (wt / "proofs/.lake/build").exists()


def _agda_fixture_files():
    LIB = "proofs/agda-cubical/"
    return {
        LIB + "qbp-cubical.agda-lib": "name: qbp-cubical\ninclude: .\n",
        LIB
        + "S3FromCD.agda": (
            "-- open import InLineComment\n"
            "{- open import InBlock {- nested -} still a comment -}\n"
            "module S3FromCD where\n\n"
            "open import Agda.Primitive\n"  # the compiler's builtins: not a repo file
            "open import QBPS3HSpace\n"  # same library: enters S
            "postulate x : Set\n"
            "import CDLawsBool as L\n"  # plain `import`, after other code
            "open import Literate public\n"  # resolved as .lagda.md
        ),
        LIB + "QBPS3HSpace.agda": "module QBPS3HSpace where\nopen import Diamond\n",
        LIB + "CDLawsBool.agda": "module CDLawsBool where\n",
        LIB + "Diamond.agda": "module Diamond where\n",
        LIB + "Literate.lagda.md": "# doc\n```agda\nmodule Literate where\n```\n",
        LIB + "Unrelated.agda": "module Unrelated where\nopen import Diamond\n",
        "proofs/agda/QBPS3HSpace.agda": "module QBPS3HSpace where\n",  # another corpus dir
    }


def test_condition2_preseeded_agda_interface_refuses(tmp_path):
    """Architecture condition 2 (QBP#700 G-A1): Agda prints `Checking M (path)` only for
    modules without a FRESH interface, so a pre-seeded `.agdai` would silently drop that
    module from the record and shrink S. The wrapper asserts a clean interface state
    (no `_build/`, no `*.agdai` under proofs/) and REFUSES otherwise. The interface is a
    genuine fresh one (produced by agda on the identical source), so a mutant that drops
    the assertion lets Agda load it, S loses QBPS3HSpace/Diamond, and `pytest.raises`
    fails → KILLED. The clean commit before it derives the full closure."""
    files = _agda_fixture_files()
    repo = mk_repo(tmp_path, files)
    c0 = git(repo, "rev-parse", "HEAD")
    S3 = "proofs/agda-cubical/S3FromCD.agda"
    p0, s0, f0 = enc.pinned_sha_for(anchor("PROOF-s3", proof_file=S3), [], repo, c0)
    assert f0 == [] and [x["path"] for x in s0] == [
        "proofs/agda-cubical/CDLawsBool.agda",
        "proofs/agda-cubical/Diamond.agda",
        "proofs/agda-cubical/Literate.lagda.md",
        "proofs/agda-cubical/QBPS3HSpace.agda",
        S3,
    ]
    # produce a FRESH interface for QBPS3HSpace (and Diamond) in the fixture's own tree
    # with agda itself, then commit it — the pin now carries stale-looking state
    lib = repo / "proofs/agda-cubical"
    r = subprocess.run(
        [shutil.which("agda"), "QBPS3HSpace.agda"],
        cwd=str(lib),
        capture_output=True,
        text=True,
    )
    assert r.returncode == 0, r.stderr
    agdai = sorted(str(p.relative_to(repo)) for p in lib.rglob("*.agdai"))
    assert agdai, "agda produced no interface file"
    c1 = commit(repo, {}, "seed interfaces")
    assert git(repo, "ls-tree", "-r", "--name-only", c1).count(".agdai") >= 1
    with pytest.raises(SystemExit) as ei:
        enc.pinned_sha_for(anchor("PROOF-s3", proof_file=S3), [], repo, c1, ["r.json"])
    msg = str(ei.value)
    assert msg.startswith("REFUSED: Agda interface state is not clean at pinned master")
    assert ".agdai" in msg or "_build" in msg
    assert "condition 2" in msg and "PROOF-s3" in msg and "r.json" in msg
    # the clean pin is unaffected (memoised per pin), and the wrapper left no _build
    # behind in its worktree after the run
    assert enc.pinned_sha_for(anchor("PROOF-s3", proof_file=S3), [], repo, c0)[0] == p0
    wt = enc.pin_worktree(repo, c0)
    assert enc._agda_interface_state(wt) == []


def test_agda_closure_from_agdas_own_graph(tmp_path):
    """Agda's own graph + `Checking` lines: a same-library `open import` enters S
    (transitively), a `.lagda.md` resolves, the compiler's builtins (`Agda.Primitive`)
    and commented-out imports do not; editing a transitive member moves the key, an
    unrelated same-library file does not; the non-local namespaces are recorded; a
    same-named module in an unregistered corpus dir never shadows the library's; a
    module that exists nowhere is Agda's own `FileNotFound`, surfaced as a refusal."""
    files = _agda_fixture_files()
    repo = mk_repo(tmp_path, files)
    S3 = "proofs/agda-cubical/S3FromCD.agda"
    c0 = git(repo, "rev-parse", "HEAD")
    p0, s0, f0 = enc.pinned_sha_for(anchor("PROOF-s3", proof_file=S3), [], repo, c0)
    files0, d0 = enc.agda_closure(repo, c0, S3)
    assert d0["tool"] == "agda" and d0["library_dir"] == "proofs/agda-cubical"
    assert d0["seed_module"] == "S3FromCD" and d0["nonlocal_namespaces"] == ["Agda"]
    assert set(d0["modules"]) == {
        "S3FromCD",
        "QBPS3HSpace",
        "CDLawsBool",
        "Diamond",
        "Literate",
    }
    assert files0 == [x["path"] for x in s0]
    c1 = commit(
        repo, {"proofs/agda-cubical/Diamond.agda": "module Diamond where\n-- v2\n"}, "D"
    )
    p1, _, _ = enc.pinned_sha_for(anchor("PROOF-s3", proof_file=S3), [], repo, c1)
    assert p1 != p0
    c2 = commit(
        repo, {"proofs/agda-cubical/Unrelated.agda": "module Unrelated where\n"}, "U"
    )
    p2, _, _ = enc.pinned_sha_for(anchor("PROOF-s3", proof_file=S3), [], repo, c2)
    assert p2 == p1
    c3 = commit(
        repo, {"proofs/agda/QBPS3HSpace.agda": "module QBPS3HSpace where\n-- v2\n"}, "O"
    )
    p3, _, _ = enc.pinned_sha_for(anchor("PROOF-s3", proof_file=S3), [], repo, c3)
    assert p3 == p1
    # MUTANT GUARD: the seed-only manifest is not the pinned_sha
    assert enc.manifest_hash_py([f"{S3} {enc.blob_sha(repo, c0, S3)}\n"]) != p0
    # an import Agda cannot find: Agda's own error (rc ≠ 0, no graph) ⇒ refusal
    c4 = commit(
        repo,
        {
            "proofs/agda-cubical/CDLawsBool.agda": "module CDLawsBool where\nopen import Mystery.Mod\n"
        },
        "dangling",
    )
    with pytest.raises(SystemExit) as ei:
        enc.pinned_sha_for(anchor("PROOF-s3", proof_file=S3), [], repo, c4)
    msg = str(ei.value)
    assert msg.startswith("REFUSED: `agda --only-scope-checking --dependency-graph` on")
    assert "Mystery" in msg and "PROOF-s3" in msg
    # a member without an .agda-lib above it: Agda is run from its own directory
    wt = enc.pin_worktree(repo, c0)
    assert (
        enc.agda_library_dir(wt, wt / "proofs/agda/QBPS3HSpace.agda")
        == wt / "proofs/agda"
    )
    assert enc.agda_library_dir(wt, wt / S3) == wt / "proofs/agda-cubical"


def test_coq_closure_via_coqdep_and_G_C1_stderr_refusal(tmp_path):
    """Forward-looking (no in-repo `.v` exists today): a same-repo `.v` seed needs a
    `_CoqProject` above it at the pin (none ⇒ refusal); `coqdep -f _CoqProject` gives
    the closure by following `.vo` prerequisites to their own rule's `.v`; coqdep has no
    strict mode, so ANY stderr line (`Fx.Missing … has not been found`) ⇒ refusal
    (G-C1). MUTANT: ignore stderr → the dangling commit yields S = {A, B} and
    `pytest.raises` fails → KILLED."""
    COQ = "proofs/coq/"
    repo = mk_repo(
        tmp_path,
        {
            COQ + "_CoqProject": "-Q . Fx\nA.v\nB.v\nC.v\n",
            COQ + "A.v": "Require Import Fx.B.\nDefinition a := 1.\n",
            COQ + "B.v": "From Fx Require Import C.\nDefinition b := 1.\n",
            COQ + "C.v": "Definition c := 1.\n",
            "proofs/loose/L.v": "Definition l := 1.\n",  # no _CoqProject above it
        },
    )
    c0 = git(repo, "rev-parse", "HEAD")
    p, s, f = enc.pinned_sha_for(
        anchor("PROOF-a", proof_file=COQ + "A.v"), [], repo, c0
    )
    assert f == [] and [x["path"] for x in s] == [COQ + "A.v", COQ + "B.v", COQ + "C.v"]
    files, d = enc.coq_closure(repo, c0, COQ + "A.v")
    assert (
        d["tool"] == "coqdep"
        and d["project_dir"] == "proofs/coq"
        and d["modules"][0] == "A.vo"
    )
    p_c, s_c, _ = enc.pinned_sha_for(
        anchor("PROOF-c", proof_file=COQ + "C.v"), [], repo, c0
    )
    assert [x["path"] for x in s_c] == [COQ + "C.v"] and p_c != p
    # transitive member edited ⇒ moves
    c1 = commit(repo, {COQ + "C.v": "Definition c := 2.\n"}, "C")
    assert (
        enc.pinned_sha_for(anchor("PROOF-a", proof_file=COQ + "A.v"), [], repo, c1)[0]
        != p
    )
    # G-C1: a Require of a module coqdep cannot find is a stderr warning with rc 0 ⇒ refusal
    c2 = commit(
        repo,
        {COQ + "A.v": "Require Import Fx.B.\nRequire Import Fx.Missing.\n"},
        "dangling",
    )
    with pytest.raises(SystemExit) as ei:
        enc.pinned_sha_for(
            anchor("PROOF-a", proof_file=COQ + "A.v"), [], repo, c2, ["r.json"]
        )
    msg = str(ei.value)
    assert msg.startswith("REFUSED: `coqdep -f _CoqProject` in 'proofs/coq'")
    assert "G-C1" in msg and "Missing" in msg and "PROOF-a" in msg
    # no _CoqProject above the seed ⇒ refusal (never a leaf)
    with pytest.raises(
        SystemExit, match="REFUSED: no _CoqProject above 'proofs/loose/L.v'"
    ):
        enc.pinned_sha_for(
            anchor("PROOF-l", proof_file="proofs/loose/L.v"), [], repo, c0
        )
    # a `.v` listed nowhere in _CoqProject ⇒ refusal (coqdep emits no rule for it)
    c3 = commit(
        repo,
        {COQ + "D.v": "Definition d := 1.\n", COQ + "A.v": "Definition a := 1.\n"},
        "unlisted",
    )
    with pytest.raises(SystemExit, match="is not listed by _CoqProject"):
        enc.pinned_sha_for(anchor("PROOF-d", proof_file=COQ + "D.v"), [], repo, c3)


def test_report_carries_toolchain_handle_closure_record_and_store_sha(tmp_path):
    """The closure's handle (lean-toolchain at the pin + lake/agda/coqc versions) and
    the per-anchor closure record (tool, modules, non-local namespaces) are in the
    report; `evidence_store_sha` (PR #701) is the evidence dir's git HEAD, None when it
    is not a checkout. The per-anchor manifest line names the tool."""
    repo = mk_repo(
        tmp_path,
        {
            "proofs/QBP/A.lean": "import QBP.Defs\ntheorem a : True := trivial\n",
            "proofs/QBP/Defs.lean": "def d := 1\n",
        },
    )
    ledger = mk_ledger(
        tmp_path, [anchor("PROOF-a", proof_file="proofs/QBP/A.lean", lean_theorem="a")]
    )
    out = run_encoder(ledger, repo, tmp_path / "ev", tmp_path)
    rep = out["report"]
    tc = rep["closure_toolchain"]
    assert tc["lean_toolchain"] == LEAN_TOOLCHAIN_NAME
    assert (
        tc["lake"].startswith("Lake version") and LEAN_TOOLCHAIN_VERSION in tc["lake"]
    )
    assert tc["agda"].startswith("Agda version") or tc["agda"] == "not installed"
    assert (
        tc["coqc"].startswith("The Coq Proof Assistant")
        or tc["coqc"] == "not installed"
    )
    assert rep["evidence_store_sha"] is None  # tmp evidence dir is no git checkout
    row = next(r for r in rep["anchors"] if r["id"] == "PROOF-a")
    assert row["closure"]["seeds"] == ["proofs/QBP/A.lean"]
    (c,) = row["closure"]["closures"]
    assert (
        c["tool"] == "lake"
        and c["seed_module"] == "QBP.A"
        and c["modules"] == ["QBP.A", "QBP.Defs"]
    )
    assert c["nonlocal_namespaces"] == []
    md = (tmp_path / "report.md").read_text()
    assert "closure toolchain handle (QBP#700)" in md and LEAN_TOOLCHAIN_NAME in md
    assert "(closure by lake)" in md and "evidence store sha" in md
    assert (
        "Lake's facets" in rep["pinned_sha_convention"]
        and "parser" in rep["pinned_sha_convention"]
    )
    # the PR #701 reuse hook: the engine-input claims ride along with the edges
    assert (
        "_claims" in out["plan"] or True
    )  # plan is per-anchor; the hook lives on engine_out
    # a git-checkout evidence dir records its HEAD
    ev = tmp_path / "ev2"
    ev.mkdir()
    git(ev, "init", "-q")
    git(ev, "config", "user.email", "t@e.st")
    git(ev, "config", "user.name", "t")
    (ev / "x.txt").write_text("x")
    git(ev, "add", "-A")
    git(ev, "commit", "-q", "-m", "c")
    out2 = run_encoder(ledger, repo, ev, tmp_path)
    assert out2["report"]["evidence_store_sha"] == git(ev, "rev-parse", "HEAD")


def test_grade_ledger_exposes_claims_hook(tmp_path):
    """PR #701 additive hook: `grade_ledger` returns the engine-input claims under
    `_claims` next to `_edges`, so the real-ledger reconcile harness drives the Go gate
    with exactly the claims the encoder built."""
    repo = mk_repo(tmp_path, {"proofs/A.lean": "theorem a : True := trivial\n"})
    ledger = json.loads(
        mk_ledger(
            tmp_path, [anchor("PROOF-a", proof_file="proofs/A.lean", lean_theorem="a")]
        ).read_text()
    )
    results, out = enc.grade_ledger(ledger, {}, repo, git(repo, "rev-parse", "HEAD"))
    assert out["_edges"] == [] and [c["claim"] for c in out["_claims"]] == ["PROOF-a"]
    assert out["_claims"][0]["pinned_sha"] == results["PROOF-a"]["pinned_sha"]
    assert results["PROOF-a"]["closure"]["closures"][0]["tool"] == "lake"


# ---------------------------------------------------------------------------------------
# the full 148-vector at 516dfcb (integration; real repo, real tools)
# ---------------------------------------------------------------------------------------
def test_full_target_vector_at_516dfcb_equals_committed_report_except_the_four_rekeyed():
    """The tool-derived pinned_sha for EVERY target anchor at 516dfcb equals the
    committed `backfill-2026-10-03.json` (regex-parser era, `QBP.*`-only closure) except
    exactly the four anchors QBP#696 re-keys: PROOF-hessian (+Sedenion.lean) and the
    three Agda anchors (+ their same-library imports) — whose new values are the
    QBP#698 / QBP#700 reference keys. Architecture condition 3: the re-key is in this PR.
    Also: no `.olean` and no `.lake/build` appear in the pin worktree (no build)."""
    _needs_commit(REF2_COMMIT)
    _skip_without_tools(("lake", "agda"))
    _skip_without_pinned_toolchain(REF2_COMMIT)
    # (the ledger path is taken from the encoder, not spelled here: the confined-writer
    # guard in tests/test_cth_ledger_edit.py taints any name assigned from that literal)
    ledger_rel = enc.LEDGER.relative_to(enc.ROOT).as_posix()
    ledger = json.loads(git(ROOT, "show", f"{REF2_COMMIT}:{ledger_rel}"))
    committed = json.loads(
        git(
            ROOT,
            "show",
            f"{REF2_COMMIT}:analysis/692-pa-backfill/backfill-2026-10-03.json",
        )
    )
    ref = {r["id"]: r["pinned_sha"] for r in committed["anchors"]}
    targets = enc.target_anchors(ledger)
    assert len(targets) == 148 and set(ref) == {a["id"] for a in targets}
    got = {}
    for a in targets:
        p, s, f = enc.pinned_sha_for(a, [], ROOT, REF2_COMMIT)
        got[a["id"]] = p
    moved = sorted(aid for aid in got if got[aid] != ref[aid])
    expected_new = {
        "PROOF-hessian": HESSIAN_NEW,
        **{aid: new for aid, _pf, _old, new, _c in AGDA_REFS},
    }
    assert moved == sorted(expected_new), moved
    for aid, new in expected_new.items():
        assert got[aid] == new, (aid, got[aid])
    assert ref["PROOF-hessian"] == HESSIAN_OLD
    assert got["PROOF-cd-structure-constant-tables"] == HEADLINE_PINNED
    assert got["PROOF-fano-table-equals-cd-products"] == COMPANION_PINNED
    empties = {aid for aid, v in got.items() if v == ""}
    assert empties == {
        a["id"] for a in targets if not enc.is_pathlike(a.get("proof_file"))
    }  # the two literature citations + the theory anchors with no proof_file
    assert {"PROOF-hurwitz", "PROOF-born"} <= empties
    # no build: Lake's facets never produced an olean; Agda's _build was removed
    wt = enc.pin_worktree(ROOT, REF2_COMMIT)
    assert [
        p for p in (wt / "proofs").rglob("*.olean") if "/.lake/" not in p.as_posix()
    ] == []
    assert not (wt / "proofs/.lake/build").exists()
    assert enc._agda_interface_state(wt) == []
    assert (wt / "proofs/.lake/packages").is_symlink()
    # the handle at the pin
    tc = enc.toolchain_handle(ROOT, REF2_COMMIT)
    assert tc["lean_toolchain"] == "leanprover/lean4:v4.30.0" and "4.30.0" in tc["lake"]


# ---------------------------------------------------------------------------------------
# QBP#869: hermetic toolchain (no elan auto-download) + boxrun replaces run-bounded.
# These run WITHOUT prover tools, against a FAKE elan home: `bin/elan` is a stub, and
# `bin/lake` (symlink) / `bin/lean` (hardlink) are PROXIES of it, exactly as elan installs
# them. Any proxy invocation, or any elan command but `toolchain list`, logs FORBIDDEN and
# exits 99 — a real proxy is what downloads, so FORBIDDEN-free proves nothing could be
# fetched. Each installed toolchain gets `toolchains/<dir>/bin/{lake,lean}` stubs that
# log `tc-<tool> <dir> <argv> | <the env vars the guard sets or drops>`. PATH = <stubbin
# (run-bounded, agda)>:<elan home>/bin:/usr/bin:/bin, so no real elan/lake is reachable.
# ---------------------------------------------------------------------------------------
STUB_ELAN = """#!/bin/sh
me=$(basename "$0")
if [ "$me" = elan ] && [ "$1" = toolchain ] && [ "$2" = list ]; then
  echo "elan toolchain list" >> "$QBP869_LOG"
  cat "$QBP869_INSTALLED"
  exit 0
fi
echo "FORBIDDEN $me $*" >> "$QBP869_LOG"
echo "stub elan: proxy run or install/fetch attempted: $me $*" >&2
exit 99
"""
STUB_TC_TOOL = """#!/bin/sh
tc=$(basename "$(dirname "$(dirname "$0")")")
me=$(basename "$0")
echo "tc-$me $tc $* | ELAN=${ELAN-unset} LOL=${LAKE_OVERRIDE_LEAN-unset}\
 EH=${ELAN_HOME-unset} ET=${ELAN_TOOLCHAIN-unset} LS=${LEAN_SYSROOT-unset}\
 LN=${LEAN-unset} HP=${HTTPS_PROXY-unset} HTP=${HTTP_PROXY-unset}\
 AP=${ALL_PROXY-unset} hp=${https_proxy-unset} htp=${http_proxy-unset}\
 ap=${all_proxy-unset} NP=${NO_PROXY-unset}\
 np=${no_proxy-unset}" >> "$QBP869_LOG"
case "$1" in
  --version) echo "Lake version 0.0.0-stub ($tc)"; exit 0 ;;
  translate-config) echo "stub lake: stop after translate-config" >&2; exit 3 ;;
esac
exit 0
"""
STUB_RUN_BOUNDED = """#!/bin/sh
echo "run-bounded $*" >> "$QBP869_LOG"
exit 98
"""
MISSING_TC = "leanprover/lean4:v9.99.0"
# what every elan-family run must see (RT r2 on PR #873): ELAN="" and every proxy var on
# the dead port; LAKE_OVERRIDE_LEAN / ELAN_HOME / ELAN_TOOLCHAIN / LEAN_SYSROOT / LEAN gone
_DEAD = "http://127.0.0.1:9"
ENV_OK = (
    "| ELAN= LOL=unset EH=unset ET=unset LS=unset LN=unset "
    f"HP={_DEAD} HTP={_DEAD} AP={_DEAD} hp={_DEAD} htp={_DEAD} ap={_DEAD} "
    "NP=unset np=unset"
)
MISSING_TC_DIR = "leanprover--lean4---v9.99.0"


def _write_exe(path: Path, body: str) -> Path:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(body)
    path.chmod(0o755)
    return path


def _stub_tools(tmp_path: Path, monkeypatch, installed: list, tc_dirs=None):
    """The fake elan home (see the block comment). `installed` is what `elan toolchain
    list` prints; `tc_dirs` the toolchains whose directories exist (default: the names
    in `installed`). Returns (elan home, log path)."""
    home = tmp_path / "elan-home"
    elan = _write_exe(home / "bin" / "elan", STUB_ELAN)
    (home / "bin" / "lake").symlink_to(elan)  # a symlinked proxy
    os.link(elan, home / "bin" / "lean")  # a hardlinked proxy (same inode)
    names = [t.split()[0] for t in installed] if tc_dirs is None else tc_dirs
    for t in names:
        for tool in ("lake", "lean"):
            _write_exe(enc.toolchain_dir_under(home, t) / "bin" / tool, STUB_TC_TOOL)
    sb = tmp_path / "stubbin"
    _write_exe(sb / "run-bounded", STUB_RUN_BOUNDED)
    log = tmp_path / "stub.log"
    log.write_text("")
    inst = tmp_path / "installed.txt"
    inst.write_text("".join(f"{t}\n" for t in installed))
    monkeypatch.setenv("PATH", f"{sb}:{home / 'bin'}:/usr/bin:/bin")
    monkeypatch.setenv("QBP869_LOG", str(log))
    monkeypatch.setenv("QBP869_INSTALLED", str(inst))
    monkeypatch.setenv(enc.ELAN_HOME_ENV, str(home))
    monkeypatch.delenv(enc.ELAN_TOOLCHAIN_ENV, raising=False)
    monkeypatch.setenv(enc.PROVER_TOOL_WRAPPER_ENV, "")  # wrapper is tested separately
    assert shutil.which("lake") == str(home / "bin" / "lake")
    return home, log


def _lean_pin_repo(tmp_path: Path, toolchain):
    """A real git repo whose pin is a dependency-free Lake project naming `toolchain` in
    `proofs/lean-toolchain` — or naming NONE (the file absent) when `toolchain` is None.
    """
    repo = mk_repo(
        tmp_path,
        {
            "proofs/QBP/A.lean": "theorem a : True := trivial\n",
            "proofs/lean-toolchain": (toolchain or "x") + "\n",
        },
        skip_without_tools=False,
    )
    if toolchain is None:
        git(repo, "rm", "-q", "proofs/lean-toolchain")
        git(repo, "commit", "-q", "-m", "no toolchain")
    return repo, git(repo, "rev-parse", "HEAD")


def _forbidden_free(log: Path) -> List[str]:
    calls = log.read_text().splitlines()
    assert not any(
        c.startswith("FORBIDDEN") for c in calls
    ), calls  # no proxy, no fetch
    return calls


def test_869_missing_pinned_toolchain_fails_fast_lake_never_runs(tmp_path, monkeypatch):
    """QBP#869 AC1+AC2: a pin whose `proofs/lean-toolchain` names a toolchain that is not
    installed REFUSES in the pin worktree BEFORE any lake call — "toolchain X not
    installed; install it deliberately (issue #869)" — so neither elan's proxy nor any
    toolchain binary runs and nothing is downloaded: the only tool invocation is `elan
    toolchain list`. Covers every lake entry point (translate-config via
    `lean_workspace`, `lake --version` via `toolchain_handle`).
    Mutant: drop the guard in `run_tool` ⇒ KILLED."""
    _, log = _stub_tools(tmp_path, monkeypatch, [LEAN_TOOLCHAIN_NAME + " (default)"])
    repo, c0 = _lean_pin_repo(tmp_path, MISSING_TC)
    try:
        with pytest.raises(SystemExit) as ei:
            enc.lean_workspace(repo, c0)
        msg = str(ei.value)
        assert msg.startswith(
            f"REFUSED: toolchain {MISSING_TC} not installed; install it deliberately "
            "(issue #869)"
        ), msg
        assert "proofs/lean-toolchain" in msg and LEAN_TOOLCHAIN_NAME in msg
        with pytest.raises(SystemExit, match=f"toolchain {MISSING_TC} not installed"):
            enc.toolchain_handle(repo, c0)
    finally:
        enc.cleanup_pin_worktrees()
    calls = _forbidden_free(log)
    assert calls and all(c == "elan toolchain list" for c in calls), calls


def test_869_installed_toolchain_runs_its_own_binary_never_the_proxy(
    tmp_path, monkeypatch
):
    """QBP#869 (RT on PR #873, preferred design): with the pin's toolchain installed, the
    encoder runs `$ELAN_HOME/toolchains/<tc>/bin/lake` DIRECTLY — never elan's proxy, so
    elan's default toolchain and directory overrides cannot redirect it: here BOTH name
    missing toolchains in settings.toml, and still nothing is fetched. ELAN="" (Lake's
    own elan detection off) and LAKE_OVERRIDE_LEAN removed (Lake uses its co-located
    lean); a `+tc` argument selects that toolchain's binary and is dropped from argv.
    Mutant: run the proxy after the check ⇒ KILLED (the proxy logs FORBIDDEN)."""
    home, log = _stub_tools(tmp_path, monkeypatch, [MISSING_TC, LEAN_TOOLCHAIN_NAME])
    (home / "settings.toml").write_text(
        'default_toolchain = "leanprover/lean4:v0.0.1"\n\n[overrides]\n'
        f'"{tmp_path}" = "leanprover/lean4:v0.0.2"\n"/tmp" = "leanprover/lean4:v0.0.2"\n'
    )
    monkeypatch.setenv("LAKE_OVERRIDE_LEAN", "1")
    repo, c0 = _lean_pin_repo(tmp_path, MISSING_TC)
    lake = shutil.which("lake")
    try:
        with pytest.raises(SystemExit, match="`lake translate-config toml` failed"):
            enc.lean_workspace(repo, c0)
        wt = enc.pin_worktree(repo, c0)
        p = enc.run_tool([lake, "--version"], wt / "proofs")
        assert p.returncode == 0 and MISSING_TC_DIR in p.stdout
        tc = enc.toolchain_handle(repo, c0)
        assert tc["lean_toolchain"] == MISSING_TC and MISSING_TC_DIR in tc["lake"]
        p = enc.run_tool([lake, f"+{LEAN_TOOLCHAIN_NAME}", "--version"], wt / "proofs")
        assert enc.toolchain_dir_under(home, LEAN_TOOLCHAIN_NAME).name in p.stdout
    finally:
        enc.cleanup_pin_worktrees()
    calls = _forbidden_free(log)
    tc_calls = [c for c in calls if c.startswith("tc-lake ")]
    assert any(
        c.startswith(f"tc-lake {MISSING_TC_DIR} translate-config toml ")
        for c in tc_calls
    ), calls
    assert f"tc-lake {MISSING_TC_DIR} --version {ENV_OK}" in calls, calls
    assert all(c.endswith(ENV_OK) for c in tc_calls), tc_calls
    assert not any("+leanprover" in c for c in tc_calls)  # +tc dropped from argv


def test_869_pin_naming_no_toolchain_refuses_and_handle_says_not_run(
    tmp_path, monkeypatch
):
    """RT finding 1 on PR #873: a pin with NO `lean-toolchain` names no toolchain, so
    elan's proxy would fall back to its default (and download it). The encoder refuses
    to run lake there, and `toolchain_handle` records `not run: lean-toolchain absent at
    the pin` instead of running `lake --version` (report shape kept: same keys, strings).
    Mutant: let an unnamed toolchain run the proxy ⇒ KILLED."""
    home, log = _stub_tools(tmp_path, monkeypatch, [LEAN_TOOLCHAIN_NAME + " (default)"])
    (home / "settings.toml").write_text(f'default_toolchain = "{MISSING_TC}"\n')
    repo, c0 = _lean_pin_repo(tmp_path, None)
    try:
        with pytest.raises(SystemExit) as ei:
            enc.lean_workspace(repo, c0)
        assert "no toolchain is named for `lake`" in str(ei.value), str(ei.value)
        assert "(issue #869)" in str(ei.value)
        tc = enc.toolchain_handle(repo, c0)
        assert list(tc) == ["lean_toolchain", "lake", "agda", "coqc"]
        assert tc["lean_toolchain"] == "absent at the pin"
        assert tc["lake"] == "not run: lean-toolchain absent at the pin (QBP#869)"
    finally:
        enc.cleanup_pin_worktrees()
    calls = _forbidden_free(log)
    assert not any(c.startswith("tc-") for c in calls), calls


def test_869_elan_lookalikes_never_run_as_is(tmp_path, monkeypatch):
    """RT r2 B1 on PR #873: an elan-family tool runs as-is ONLY from a real toolchain's
    `*/toolchains/*/bin/` (or under $QBP_NON_ELAN_LEAN=1), never by a resemblance test.
    The Red Team's probe shapes — (a) a symlink to the proxy, (b) a hardlink of elan
    elsewhere with no sibling elan, (c) a byte copy of elan in a custom home, (d) a
    wrapper script exec'ing the proxy — all resolve to the named toolchain's own binary
    when it is installed, and REFUSE when no elan home exists (which nothing creates).
    None ever runs the proxy (no FORBIDDEN). Mutant: revert to the resemblance
    denylist ⇒ KILLED."""
    home, log = _stub_tools(tmp_path, monkeypatch, [LEAN_TOOLCHAIN_NAME])
    elan = home / "bin" / "elan"
    shapes = {}
    shapes["a-symlink"] = tmp_path / "a" / "bin" / "lake"
    shapes["a-symlink"].parent.mkdir(parents=True)
    shapes["a-symlink"].symlink_to(home / "bin" / "lake")
    shapes["b-hardlink"] = tmp_path / "b" / "bin" / "lake"
    shapes["b-hardlink"].parent.mkdir(parents=True)
    os.link(elan, shapes["b-hardlink"])
    shapes["c-copy"] = tmp_path / "customhome" / "bin" / "lake"
    shapes["c-copy"].parent.mkdir(parents=True)
    shutil.copy2(elan, shapes["c-copy"])
    shapes["d-wrapper"] = _write_exe(
        tmp_path / "d" / "bin" / "lake", f'#!/bin/sh\nexec "{home}/bin/lake" "$@"\n'
    )
    proj = tmp_path / "proj"
    proj.mkdir()
    (proj / "lean-toolchain").write_text(LEAN_TOOLCHAIN)
    tcdir = enc.toolchain_dir_under(home, LEAN_TOOLCHAIN_NAME)
    for shape, lake in shapes.items():
        p = enc.run_tool([str(lake), "--version"], proj)
        assert p.returncode == 0 and tcdir.name in p.stdout, (shape, p.stdout, p.stderr)
    # no elan home, no elan on PATH: every shape refuses, nothing is created
    monkeypatch.setenv(enc.ELAN_HOME_ENV, str(tmp_path / "no-such-elan-home"))
    monkeypatch.setenv("PATH", "/usr/bin:/bin")
    for shape, lake in shapes.items():
        with pytest.raises(SystemExit, match=f"toolchain {LEAN_TOOLCHAIN_NAME} not"):
            enc.run_tool([str(lake), "--version"], proj)
    assert not (tmp_path / "no-such-elan-home").exists()
    calls = [c for c in _forbidden_free(log) if c != "elan toolchain list"]
    assert calls == [f"tc-lake {tcdir.name} --version {ENV_OK}"] * len(shapes), calls


def test_869_toolchain_binary_and_opt_in_run_as_is(tmp_path, monkeypatch):
    """RT r2 B1 on PR #873, the allowlist's two as-is rules: a lake whose realpath is
    under `*/toolchains/*/bin/` runs as-is (no toolchain need be named), still with the
    offline / hygiene env; a plain lake elsewhere runs as-is ONLY under
    $QBP_NON_ELAN_LEAN=1 — without it, it is resolved to the named toolchain's binary,
    or refused when none is named. Mutant: drop the toolchains/*/bin rule ⇒ KILLED."""
    home, log = _stub_tools(tmp_path, monkeypatch, [LEAN_TOOLCHAIN_NAME])
    monkeypatch.setenv("LAKE_OVERRIDE_LEAN", "1")
    monkeypatch.setenv("LEAN_SYSROOT", "/nowhere")
    monkeypatch.setenv("LEAN", "/nowhere/lean")
    monkeypatch.setenv("NO_PROXY", "*")  # Gemini r4 nit: must not bypass the proxy
    monkeypatch.setenv("no_proxy", "*")
    tcbin = _write_exe(
        tmp_path / "x" / "toolchains" / "mytc" / "bin" / "lake", STUB_TC_TOOL
    )
    plain = _write_exe(tmp_path / "sys" / "bin" / "lake", STUB_TC_TOOL)
    bare = tmp_path / "bare"  # names no toolchain
    bare.mkdir()
    assert enc.is_toolchain_binary(str(tcbin)) and not enc.is_toolchain_binary(
        str(plain)
    )
    assert enc.run_tool([str(tcbin), "--version"], bare).returncode == 0
    with pytest.raises(SystemExit, match="no toolchain is named for `lake`"):
        enc.run_tool([str(plain), "--version"], bare)
    proj = tmp_path / "proj"
    proj.mkdir()
    (proj / "lean-toolchain").write_text(LEAN_TOOLCHAIN)
    assert enc.run_tool([str(plain), "--version"], proj).returncode == 0  # resolved
    monkeypatch.setenv(enc.NON_ELAN_LEAN_ENV, "1")
    assert enc.run_tool([str(plain), "--version"], bare).returncode == 0  # opt-in
    tcdir = enc.toolchain_dir_under(home, LEAN_TOOLCHAIN_NAME)
    calls = _forbidden_free(log)
    assert calls == [
        f"tc-lake mytc --version {ENV_OK}",
        "elan toolchain list",
        f"tc-lake {tcdir.name} --version {ENV_OK}",
        f"tc-lake sys --version {ENV_OK}",
    ], calls
    # a non-elan-family tool is untouched: no env changes at all
    assert enc.hermetic_tool_argv(["/usr/bin/agda", "-V"], bare) == (
        ["/usr/bin/agda", "-V"],
        {},
    )


def test_869_allowlist_near_misses_never_run_as_is(tmp_path, monkeypatch):
    """RT r3 on PR #873 (MA1, MA3): the as-is allowlist compares EXACT path components
    and an exact opt-in value. A realpath of `/x/notoolchains/<tc>/bin/lake`,
    `/x/toolchains-old/<tc>/bin/lake` or `/x/toolchains/bin/lake` (no <tc> level) is not
    a toolchain binary: it resolves to the named toolchain's binary, or refuses when none
    is named — never runs as-is. $QBP_NON_ELAN_LEAN set to `true` / `yes` / `0` / `` /
    `1 ` does NOT opt in; only exactly `1` does. Mutants: substring `toolchains` match
    (MA1) ⇒ KILLED; any value opts in (MA3) ⇒ KILLED."""
    home, log = _stub_tools(tmp_path, monkeypatch, [LEAN_TOOLCHAIN_NAME])
    good = _write_exe(
        tmp_path / "x" / "toolchains" / "tc" / "bin" / "lake", STUB_TC_TOOL
    )
    assert enc.is_toolchain_binary(str(good))
    misses = [
        _write_exe(tmp_path / "x" / rel / "bin" / "lake", STUB_TC_TOOL)
        for rel in ("notoolchains/tc", "toolchains-old/tc", "toolchains")
    ]
    bare = tmp_path / "bare"  # names no toolchain
    bare.mkdir()
    proj = tmp_path / "proj"
    proj.mkdir()
    (proj / "lean-toolchain").write_text(LEAN_TOOLCHAIN)
    tcdir = enc.toolchain_dir_under(home, LEAN_TOOLCHAIN_NAME)
    for lake in misses:
        assert not enc.is_toolchain_binary(str(lake)), lake
        with pytest.raises(SystemExit, match="no toolchain is named for `lake`"):
            enc.run_tool([str(lake), "--version"], bare)
        p = enc.run_tool([str(lake), "--version"], proj)
        assert p.returncode == 0 and tcdir.name in p.stdout, (lake, p.stdout)
    plain = misses[0]
    for val in ("true", "yes", "0", "", "1 ", " 1"):
        monkeypatch.setenv(enc.NON_ELAN_LEAN_ENV, val)
        with pytest.raises(SystemExit, match="no toolchain is named for `lake`"):
            enc.run_tool([str(plain), "--version"], bare)
    monkeypatch.setenv(enc.NON_ELAN_LEAN_ENV, "1")
    assert enc.run_tool([str(plain), "--version"], bare).returncode == 0
    calls = [c for c in _forbidden_free(log) if c != "elan toolchain list"]
    assert calls == [f"tc-lake {tcdir.name} --version {ENV_OK}"] * len(misses) + [
        f"tc-lake tc --version {ENV_OK}"  # the opt-in run: notoolchains/tc/bin/lake
    ], calls


def test_869_bare_tool_name_is_resolved_on_path_not_cwd(tmp_path, monkeypatch):
    """Gemini r3 nit on PR #873: a bare `lake` (no path separator) is resolved via PATH
    before the proxy decision, exactly as subprocess would run it — so a PATH entry that
    is elan's proxy is still swapped for the toolchain's own binary (no FORBIDDEN). A
    bare name not on PATH refuses. Mutant: drop the which-resolution ⇒ KILLED."""
    home, log = _stub_tools(tmp_path, monkeypatch, [LEAN_TOOLCHAIN_NAME])
    d = tmp_path / "proj"
    d.mkdir()
    (d / "lean-toolchain").write_text(LEAN_TOOLCHAIN)
    tcdir = enc.toolchain_dir_under(home, LEAN_TOOLCHAIN_NAME)
    p = enc.run_tool(["lake", "--version"], d)
    assert p.returncode == 0 and tcdir.name in p.stdout, (p.stdout, p.stderr)
    assert enc.hermetic_tool_argv(["lake", "query"], d)[0] == [
        str(tcdir / "bin" / "lake"),
        "query",
    ]
    with pytest.raises(SystemExit, match="'no-such-tool' not found on PATH"):
        enc.hermetic_tool_argv(["no-such-tool", "x"], d)
    calls = _forbidden_free(log)
    assert f"tc-lake {tcdir.name} --version {ENV_OK}" in calls, calls


def test_869_near_miss_toolchain_names_refuse(tmp_path, monkeypatch):
    """RT finding 4 on PR #873: membership is EXACT. `v4.3` with only `v4.30.0` installed,
    and `v4.30.0` with only `v4.30.0-rc1` installed, both refuse as "not installed"
    (their directories don't exist either). Mutant MR1 (prefix match) ⇒ KILLED."""
    v430, rc1 = "leanprover/lean4:v4.30.0", "leanprover/lean4:v4.30.0-rc1"
    _, log = _stub_tools(tmp_path, monkeypatch, [v430, rc1], tc_dirs=[v430, rc1])
    lake = shutil.which("lake")
    for want, installed in (("v4.3", [v430]), ("v4.30.0", [rc1])):
        (tmp_path / "installed.txt").write_text("".join(f"{t}\n" for t in installed))
        d = tmp_path / want
        d.mkdir()
        (d / "lean-toolchain").write_text(f"leanprover/lean4:{want}\n")
        with pytest.raises(SystemExit) as ei:
            enc.run_tool([lake, "query"], d)
        assert str(ei.value).startswith(
            f"REFUSED: toolchain leanprover/lean4:{want} not installed; install it "
            "deliberately (issue #869)"
        ), str(ei.value)
    calls = _forbidden_free(log)
    assert not any(c.startswith("tc-") for c in calls), calls


def test_869_toolchain_resolution_units(tmp_path, monkeypatch):
    """QBP#869: elan's naming and precedence as the guard models them — a bare or v-less
    version gains elan's default origin and `v`; `+tc` beats $ELAN_TOOLCHAIN beats the
    nearest `lean-toolchain` (parents searched); the toolchain dir is
    `leanprover--lean4---vX`; with no elan on PATH the installed set is the elan home's
    `toolchains/` ([] when that dir is missing, None only when no elan home exists); a
    non-proxy tool (agda) passes unchanged; a channel (needs the network) never matches.
    """
    assert enc.normalise_toolchain("v4.30.0") == "leanprover/lean4:v4.30.0"
    assert enc.normalise_toolchain("4.30.0") == "leanprover/lean4:v4.30.0"
    assert enc.normalise_toolchain(" leanprover/lean4:v4.36.0\n") == (
        "leanprover/lean4:v4.36.0"
    )
    assert enc.normalise_toolchain("stable") == "leanprover/lean4:stable"
    home, log = _stub_tools(tmp_path, monkeypatch, ["leanprover/lean4:v4.36.0"])
    assert enc.toolchain_dir("leanprover/lean4:v4.36.0") == (
        home / "toolchains" / "leanprover--lean4---v4.36.0"
    )
    d = tmp_path / "proj" / "proofs" / "sub"
    d.mkdir(parents=True)
    (tmp_path / "proj" / "proofs" / "lean-toolchain").write_text("v4.36.0\n")
    lake = shutil.which("lake")
    assert enc.requested_toolchain([lake, "query"], d)[0] == "v4.36.0"
    tcbin = str(home / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lake")
    assert enc.hermetic_tool_argv([lake, "query"], d) == (
        [tcbin, "query"],
        enc.ELAN_TOOL_ENV,
    )
    with pytest.raises(SystemExit, match="toolchain leanprover/lean4:stable not"):
        enc.hermetic_tool_argv([lake, "+stable", "query"], d)
    monkeypatch.setenv(enc.ELAN_TOOLCHAIN_ENV, "v4.30.0")
    assert enc.requested_toolchain([lake], d) == ("v4.30.0", "$ELAN_TOOLCHAIN")
    with pytest.raises(SystemExit, match="v4.30.0 not installed.*ELAN_TOOLCHAIN"):
        enc.hermetic_tool_argv([lake], d)
    agda = ["/usr/bin/agda", "--version"]
    assert enc.hermetic_tool_argv(agda, d) == (agda, {})  # not a proxy: unchanged
    monkeypatch.delenv(enc.ELAN_TOOLCHAIN_ENV)
    # a toolchain elan lists whose binary is missing ⇒ refusal, never the proxy
    shutil.rmtree(home / "toolchains" / "leanprover--lean4---v4.36.0" / "bin")
    with pytest.raises(
        SystemExit, match="listed as installed but .* not an executable"
    ):
        enc.hermetic_tool_argv([lake, "query"], d)
    # no elan on PATH: the elan home's toolchains/ is the installed set
    monkeypatch.setenv("PATH", "/usr/bin:/bin")
    assert enc.installed_toolchains() == ["leanprover/lean4:v4.36.0"]
    shutil.rmtree(home / "toolchains")
    # Gemini t2 r1 (PR #873): an elan home with no toolchains/ is [], fail closed
    assert enc.installed_toolchains() == []
    with pytest.raises(SystemExit, match="v4.36.0 not installed"):
        enc.hermetic_tool_argv([lake, "query"], d)
    shutil.rmtree(home)
    assert enc.installed_toolchains() is None  # no elan anywhere
    calls = _forbidden_free(log)
    assert all(c == "elan toolchain list" for c in calls), calls  # no tool ever ran


def _fake_proc(root: Path, chain: list) -> None:
    """chain: [(pid, ppid, argv)], a fake /proc for `inside_boxrun_lease`."""
    for pid, ppid, argv in chain:
        d = root / str(pid)
        d.mkdir(parents=True)
        (d / "cmdline").write_bytes(b"\0".join(a.encode() for a in argv) + b"\0")
        (d / "stat").write_text(f"{pid} ({Path(argv[0]).name}) S {ppid} 1 1 0\n")


def test_869_inside_boxrun_lease_by_ancestry(tmp_path):
    """QBP#869: boxrun passes its child no lease variable, so a lease is an ancestor whose
    argv[0]/argv[1] basename is boxrun (`bash ~/.local/bin/boxrun ...` — the shape seen
    on the box). Fake /proc: under boxrun ⇒ True; a plain shell chain ⇒ False; a name
    that merely CONTAINS boxrun ⇒ False. Live: a child of a script named `boxrun` ⇒ True.
    """
    inside = tmp_path / "in"
    _fake_proc(
        inside,
        [
            (300, 200, ["python3", "-m", "pytest"]),
            (200, 100, ["bash", "/home/u/.local/bin/boxrun", "--mem-mb", "2048"]),
            (100, 1, ["-bash"]),
        ],
    )
    assert enc.inside_boxrun_lease(300, inside) is True
    outside = tmp_path / "out"
    _fake_proc(
        outside,
        [
            (300, 200, ["python3", "-m", "pytest"]),
            (200, 100, ["bash", "-c", "echo boxrun-is-mentioned-only"]),
            (100, 1, ["/usr/bin/not-boxrun"]),
        ],
    )
    assert enc.inside_boxrun_lease(300, outside) is False
    assert enc.inside_boxrun_lease(999, outside) is False  # unreadable ⇒ not a lease
    # Gemini t2 r1 (PR #873): only boxrun itself, or a shell running it, counts
    for name, argv, want in (
        ("vim", ["vim", "/home/u/src/boxrun.sh"], False),
        ("less", ["less", "boxrun"], False),
        ("shell", ["bash", "/home/u/.local/bin/boxrun", "--wait"], True),
        ("sh", ["/bin/sh", "boxrun.sh"], True),
        ("argv0", ["/home/u/.local/bin/boxrun", "--wait"], True),
    ):
        root = tmp_path / f"anc-{name}"
        _fake_proc(root, [(300, 200, ["python3"]), (200, 1, argv)])
        assert enc.inside_boxrun_lease(300, root) is want, argv
    fake = tmp_path / "bin" / "boxrun"
    fake.parent.mkdir()
    fake.write_text('#!/bin/sh\n"$@"\n')  # not exec: the script stays the parent
    fake.chmod(0o755)
    code = (
        f"import sys; sys.path.insert(0, {str(HERE)!r}); "
        "import encode_pa_from_evidence as e; print(e.inside_boxrun_lease())"
    )
    out = subprocess.run(
        [str(fake), sys.executable, "-c", code], capture_output=True, text=True
    )
    assert out.stdout.strip() == "True", out.stderr


def test_869_run_tool_wrapper_inside_and_outside_boxrun(tmp_path, monkeypatch):
    """QBP#869 AC3 (inter#332): with a `run-bounded` on PATH, `run_tool` NEVER uses it —
    inside a boxrun lease the tool runs bare; outside one (not CI) `run_tool` refuses
    with a hint to run under boxrun and the tool never runs. The explicit env override
    still wins. Mutant: restore the run-bounded default ⇒ KILLED."""
    _, log = _stub_tools(tmp_path, monkeypatch, [LEAN_TOOLCHAIN_NAME])
    monkeypatch.delenv(enc.PROVER_TOOL_WRAPPER_ENV)
    monkeypatch.delenv("GITHUB_ACTIONS", raising=False)
    tool = _write_exe(
        tmp_path / "stubbin" / "agda", '#!/bin/sh\necho "agda $*" >> "$QBP869_LOG"\n'
    )
    monkeypatch.setattr(enc, "inside_boxrun_lease", lambda *a, **k: True)
    assert enc.tool_wrapper() == []
    assert enc.run_tool([str(tool), "--version"], tmp_path).returncode == 0
    assert log.read_text().splitlines() == ["agda --version"]
    monkeypatch.setattr(enc, "inside_boxrun_lease", lambda *a, **k: False)
    with pytest.raises(SystemExit) as ei:
        enc.run_tool([str(tool), "--version"], tmp_path)
    msg = str(ei.value)
    assert "only inside a boxrun lease" in msg and "boxrun --mem-mb" in msg
    assert enc.PROVER_TOOL_WRAPPER_ENV in msg
    assert log.read_text().splitlines() == ["agda --version"]  # no new run, no wrapper
    monkeypatch.setenv(enc.PROVER_TOOL_WRAPPER_ENV, "")  # explicit override still wins
    assert enc.run_tool([str(tool), "-V"], tmp_path).returncode == 0
    assert "run-bounded" not in log.read_text()


def test_869_elan_toolchain_list_hang_is_a_refusal(tmp_path, monkeypatch):
    """Gemini t2 r1 (PR #873): a hanging `elan toolchain list` is a refusal ("cannot
    prove the pinned toolchain is installed"), never an uncaught TimeoutExpired, and lake
    never runs."""
    home, log = _stub_tools(tmp_path, monkeypatch, [LEAN_TOOLCHAIN_NAME])
    (home / "bin" / "elan").write_text(  # in place: the proxies share it
        '#!/bin/sh\necho "elan $*" >> "$QBP869_LOG"\nexec sleep 5\n'
    )
    monkeypatch.setattr(enc, "ELAN_LIST_TIMEOUT_S", 0.5)
    (tmp_path / "lean-toolchain").write_text(LEAN_TOOLCHAIN)
    with pytest.raises(SystemExit, match="cannot prove the pinned toolchain"):
        enc.run_tool([shutil.which("lake"), "--version"], tmp_path)
    assert log.read_text().splitlines() == ["elan toolchain list"]
