#!/usr/bin/env python3
"""Changed-path detection in the PR gates (issue #870).

Every gate that decides from a PR's changed paths must see BOTH sides of a rename (a proof
moved out of `proofs/` must still be theory) and must read non-ASCII paths exactly (`git`
C-quotes them as `"proofs/\\303\\251.lean"` unless `-z`).  These tests run the REAL command
text taken from each workflow file, in a real temporary git repository, and feed its output
to the real gate script; each mutant edits that same command text and must be KILLED.

Run: python3 -m pytest -q scripts/test_changed_path_detection.py
"""

import json
import os
import re
import shutil
import subprocess
import sys
import tempfile

import yaml

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
WF = os.path.join(ROOT, ".github", "workflows")
sys.path.insert(0, HERE)
import check_cth_anchor_impact as cai  # noqa: E402

TIER3 = os.path.join(HERE, "check_tier3_label.py")


def _runs(workflow):
    with open(os.path.join(WF, workflow), encoding="utf-8") as fh:
        doc = yaml.safe_load(fh)
    for job in doc["jobs"].values():
        for step in job.get("steps", []):
            if "run" in step:
                yield step["run"]


def _git_diff_command(workflow):
    """The one `git diff …` command line of a workflow, as written."""
    found = [
        ln.strip()
        for run in _runs(workflow)
        for ln in run.splitlines()
        if ln.strip().startswith("git diff")
    ]
    assert len(found) == 1, (workflow, found)
    return found[0]


def _git(repo, *args):
    subprocess.run(
        ["git", "-C", repo, "-c", "user.email=t@t", "-c", "user.name=t", *args],
        check=True,
        capture_output=True,
    )


def _repo(setup_base, setup_head):
    d = tempfile.mkdtemp(prefix="t870-")
    subprocess.run(["git", "init", "-q", d], check=True)
    setup_base(d)
    _git(d, "add", "-A")
    _git(d, "commit", "-q", "-m", "base")
    base = subprocess.run(
        ["git", "-C", d, "rev-parse", "HEAD"], capture_output=True, text=True
    ).stdout.strip()
    setup_head(d)
    _git(d, "add", "-A")
    _git(d, "commit", "-q", "-m", "head")
    head = subprocess.run(
        ["git", "-C", d, "rev-parse", "HEAD"], capture_output=True, text=True
    ).stdout.strip()
    return d, base, head


def _write(repo, rel, text="theorem t : True := trivial\n"):
    p = os.path.join(repo, rel)
    os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p, "w", encoding="utf-8") as fh:
        fh.write(text)


def _rename_repo():
    return _repo(
        lambda d: _write(d, "proofs/QBP/X.lean"),
        lambda d: (
            os.makedirs(os.path.join(d, "scratch")),
            os.rename(
                os.path.join(d, "proofs/QBP/X.lean"), os.path.join(d, "scratch/X.lean")
            ),
        ),
    )


def _inventory_rename_repo():
    """A repo whose head commit renames the ledger file out of its directory. It RETURNS the
    `_repo(...)` call instead of binding the names here, so the ledger-path literal never
    reaches an assignment: tests/test_cth_ledger_edit.py's D7 guard taints names assigned from
    an expression naming the inventory, and would then read the `open(..., "w")` calls of the
    generic fixtures below as direct ledger writes."""
    return _repo(
        lambda d: _write(
            d, "archive/cth-inventory/confluent-trust-inventory.json", "{}\n"
        ),
        lambda d: (
            os.makedirs(os.path.join(d, "misc")),
            os.rename(
                os.path.join(d, "archive/cth-inventory/confluent-trust-inventory.json"),
                os.path.join(d, "misc/inv.json"),
            ),
        ),
    )


def _nonascii_repo():
    return _repo(
        lambda d: _write(d, "README.md", "x\n"),
        lambda d: _write(d, "proofs/é.lean"),
    )


def _run_diff(command, repo, base, head, out):
    """Run a workflow's git diff line with its shell variables bound, output to `out`."""
    cmd = re.sub(r"\$\{\{[^}]*head[^}]*\}\}", head, command)
    cmd = cmd.replace('"$MB"', base).replace('"$BASE_REF"', base)
    cmd = cmd.replace('"$HEAD_REF"', head)
    cmd = re.sub(r">\s*/tmp/\S+\s*$", "", cmd).strip()
    assert "$" not in cmd and "{{" not in cmd, cmd
    with open(out, "wb") as fh:
        subprocess.run(["bash", "-c", cmd], cwd=repo, stdout=fh, check=True)


def _tier3_rc(changed_file, nul=True):
    with tempfile.TemporaryDirectory() as d:
        labels = os.path.join(d, "labels.txt")
        comments = os.path.join(d, "comments.json")
        open(labels, "w").close()
        open(comments, "w").write("[]")
        cmd = [sys.executable, TIER3, "--changed-files", changed_file]
        cmd += ["--nul"] if nul else []
        cmd += ["--labels-file", labels, "--comments-json", comments]
        return subprocess.run(cmd, capture_output=True, text=True).returncode


def _paths_nul(path):
    return [
        x.decode("utf-8", "surrogateescape")
        for x in open(path, "rb").read().split(b"\0")
        if x
    ]


def _outside_theory_gate_passes(changed_file, nul=True):
    """rc 0 = the gate saw no theory file (the failure mode this issue is about)."""
    return _tier3_rc(changed_file, nul) == 0


# ── AC1: both sides of a rename ──────────────────────────────────────────────


def test_tier3_gate_command_lists_both_sides_and_gate_flags_it():
    repo, base, head = _rename_repo()
    out = os.path.join(repo, "changed.bin")
    _run_diff(_git_diff_command("tier-3-review-gate.yml"), repo, base, head, out)
    assert sorted(_paths_nul(out)) == ["proofs/QBP/X.lean", "scratch/X.lean"]
    assert not _outside_theory_gate_passes(out), "rename out of proofs/ must be theory"
    shutil.rmtree(repo)


def test_tier3_gate_rename_into_proofs_is_still_theory():
    repo, base, head = _repo(
        lambda d: _write(d, "scratch/X.lean"),
        lambda d: (
            os.makedirs(os.path.join(d, "proofs")),
            os.rename(
                os.path.join(d, "scratch/X.lean"), os.path.join(d, "proofs/X.lean")
            ),
        ),
    )
    out = os.path.join(repo, "changed.bin")
    _run_diff(_git_diff_command("tier-3-review-gate.yml"), repo, base, head, out)
    assert not _outside_theory_gate_passes(out)
    shutil.rmtree(repo)


def test_mutant_dropping_no_renames_is_killed():
    cmd = _git_diff_command("tier-3-review-gate.yml")
    assert "--no-renames" in cmd
    mutant = cmd.replace(" --no-renames", "")
    repo, base, head = _rename_repo()
    out = os.path.join(repo, "changed.bin")
    _run_diff(mutant, repo, base, head, out)
    # destination only: the theory source is never seen, the gate passes (the bug)
    assert "proofs/QBP/X.lean" not in _paths_nul(out)
    assert _outside_theory_gate_passes(out), "mutant must reproduce the miss"
    shutil.rmtree(repo)


def test_anchor_impact_command_lists_both_sides():
    repo, base, head = _inventory_rename_repo()
    out = os.path.join(repo, "changed.bin")
    _run_diff(_git_diff_command("cth-anchor-impact.yml"), repo, base, head, out)
    paths = cai.parse_changed_files(out, nul=True)
    assert sorted(paths) == [
        "archive/cth-inventory/confluent-trust-inventory.json",
        "misc/inv.json",
    ]
    assert any(cai.is_cth_inventory_path(p) for p in paths)
    shutil.rmtree(repo)


def test_anchor_impact_mutant_dropping_no_renames_is_killed():
    cmd = _git_diff_command("cth-anchor-impact.yml")
    mutant = cmd.replace(" --no-renames", "")
    repo, base, head = _inventory_rename_repo()
    out = os.path.join(repo, "changed.bin")
    _run_diff(mutant, repo, base, head, out)
    assert not any(
        cai.is_cth_inventory_path(p) for p in cai.parse_changed_files(out, True)
    )
    shutil.rmtree(repo)


# ── AC2: NUL-separated, non-ASCII paths exact ────────────────────────────────


def _gate_invocation(wf, script):
    """The `python3 scripts/<script>` command of a workflow, with its `\\` continuations."""
    text = "\n".join(_runs(wf))
    m = re.search(rf"python3 scripts/{script}(?:[^\n]*\\\n)*[^\n]*", text)
    assert m, (wf, script)
    return m.group(0)


def test_workflows_pass_dash_z_and_the_scripts_get_nul():
    for wf, script in (
        ("tier-3-review-gate.yml", "check_tier3_label.py"),
        ("cth-anchor-impact.yml", "check_cth_anchor_impact.py"),
    ):
        assert re.search(r"git diff -z ", _git_diff_command(wf)), wf
        inv = _gate_invocation(wf, script)
        assert "--nul" in inv and "--changed-files" in inv, (wf, inv)


def test_non_ascii_path_under_proofs_is_theory():
    repo, base, head = _nonascii_repo()
    out = os.path.join(repo, "changed.bin")
    _run_diff(_git_diff_command("tier-3-review-gate.yml"), repo, base, head, out)
    assert _paths_nul(out) == ["proofs/é.lean"]
    assert not _outside_theory_gate_passes(out)
    shutil.rmtree(repo)


def test_mutant_dropping_z_is_killed():
    cmd = _git_diff_command("tier-3-review-gate.yml")
    mutant = cmd.replace("git diff -z ", "git diff ")
    repo, base, head = _nonascii_repo()
    out = os.path.join(repo, "changed.bin")
    _run_diff(mutant, repo, base, head, out)
    raw = open(out, "rb").read()
    assert raw.startswith(b'"proofs/\\303\\251.lean"'), raw  # C-quoted: the bug
    assert _outside_theory_gate_passes(out), "mutant must reproduce the miss"
    shutil.rmtree(repo)


def test_ascii_paths_are_unchanged_and_non_theory_stays_non_theory():
    repo, base, head = _repo(
        lambda d: _write(d, "docs/a.md", "x\n"),
        lambda d: _write(d, "docs/b.md", "y\n"),
    )
    out = os.path.join(repo, "changed.bin")
    _run_diff(_git_diff_command("tier-3-review-gate.yml"), repo, base, head, out)
    assert _paths_nul(out) == ["docs/b.md"]
    assert _outside_theory_gate_passes(out)
    shutil.rmtree(repo)


def test_nul_reader_is_exact_and_legacy_newline_reader_unchanged():
    import check_tier3_label as t3

    with tempfile.TemporaryDirectory() as d:
        f = os.path.join(d, "c")
        open(f, "wb").write("proofs/é.lean\0a b.md\0\0".encode())
        assert t3.read_paths(f, nul=True) == ["proofs/é.lean", "a b.md"]
        assert cai.parse_changed_files(f, nul=True) == ["proofs/é.lean", "a b.md"]
        open(f, "w").write("proofs/a.lean\n\n  b.md  \n")
        assert t3.read_paths(f) == ["proofs/a.lean", "b.md"]
        assert cai.parse_changed_files(f) == ["proofs/a.lean", "b.md"]
        for nul in (True, False):  # a missing list is an error now (§I4 M1), not []
            try:
                t3.read_paths(os.path.join(d, "missing"), nul=nul)
            except SystemExit as exc:
                assert "::error::" in str(exc.code)
            else:
                raise AssertionError("a missing changed-files list was accepted")


# ── pr-process-lints.yml: pulls-API read with previous_filename ──────────────


def _lints_jq():
    text = "\n".join(_runs("pr-process-lints.yml"))
    m = re.search(r"--jq '(\.\[\] \| \[\.filename[^']*)'", text)
    assert m, "the files read must emit filename and previous_filename"
    return m.group(1), text


def _tsv_to_paths(jq_expr, payload):
    jq = shutil.which("jq")
    assert jq, "jq is required for this test (present on the CI runner)"
    tsv = subprocess.run(
        [jq, "-r", jq_expr],
        input=json.dumps(payload),
        capture_output=True,
        text=True,
        check=True,
    ).stdout
    # the workflow's own `tr '\t' '\n' | grep -v '^$'`
    return [x for x in tsv.replace("\t", "\n").splitlines() if x]


API = [
    {
        "filename": "scratch/X.lean",
        "previous_filename": "proofs/X.lean",
        "status": "renamed",
    },
    {"filename": "docs/a.md", "status": "modified"},
]


def test_pr_process_lints_reads_both_sides_of_a_rename():
    expr, text = _lints_jq()
    assert "previous_filename" in expr
    assert "tr '\\t' '\\n'" in text and "grep -c . /tmp/files.tsv" in text
    assert _tsv_to_paths(expr, API) == ["scratch/X.lean", "proofs/X.lean", "docs/a.md"]


def test_pr_process_lints_mutant_dropping_previous_filename_is_killed():
    expr, _ = _lints_jq()
    mutant = expr.replace(', (.previous_filename // "")', "")
    assert mutant != expr and "previous_filename" not in mutant, mutant
    assert "proofs/X.lean" not in _tsv_to_paths(mutant, API)
    assert "proofs/X.lean" in _tsv_to_paths(expr, API)


# ── §I4 M1: an unreadable changed-files list is an error, never "no theory change" ──

CAI = os.path.join(HERE, "check_cth_anchor_impact.py")


def _run_gate(script, missing, extra=()):
    with tempfile.TemporaryDirectory() as d:
        labels = os.path.join(d, "labels.txt")
        comments = os.path.join(d, "comments.json")
        body = os.path.join(d, "body.md")
        open(labels, "w").close()
        open(comments, "w").write("[]")
        open(body, "w").write("## CTH anchor impact\n- [x] N/A\n")
        if script.endswith("check_tier3_label.py"):
            cmd = [sys.executable, script, "--changed-files", missing]
            cmd += ["--labels-file", labels, "--comments-json", comments, *extra]
        else:
            cmd = [sys.executable, script, "--changed-files", missing]
            cmd += [
                "--pr-body-file",
                body,
                "--summary-out",
                os.path.join(d, "s.md"),
                *extra,
            ]
        return subprocess.run(cmd, capture_output=True, text=True)


def test_missing_changed_files_list_is_an_error_in_both_scripts():
    for script in (TIER3, CAI):
        for extra in ((), ("--nul",)):
            r = _run_gate(script, "/nonexistent/changed.bin", extra)
            assert r.returncode != 0, (script, extra, r.stdout, r.stderr)
            assert "::error::" in (r.stdout + r.stderr), (script, extra, r)


def test_mutant_missing_list_reads_as_empty_is_killed():
    """The old behaviour (missing file -> [] -> a silent pass) reproduced on a copy of the
    script; the shipped script exits non-zero where the mutant exits 0."""
    src = open(TIER3, encoding="utf-8").read()
    assert 'raise SystemExit(f"::error::cannot read the changed-files list' in src
    mutant = re.sub(
        r"raise SystemExit\(f\"::error::cannot read the changed-files list[^\n]*\n",
        "return []\n",
        src,
    )
    assert mutant != src
    with tempfile.TemporaryDirectory() as d:
        m = os.path.join(d, "check_tier3_label.py")
        open(m, "w", encoding="utf-8").write(mutant)
        rm = _run_gate(m, "/nonexistent/changed.bin", ("--nul",))
        assert rm.returncode == 0, "the mutant must reproduce the silent pass"
    assert _run_gate(TIER3, "/nonexistent/changed.bin", ("--nul",)).returncode != 0


def test_an_empty_but_present_list_is_a_legitimate_no_change():
    with tempfile.TemporaryDirectory() as d:
        f = os.path.join(d, "c.bin")
        open(f, "wb").close()
        assert _tier3_rc(f, nul=True) == 0


# ── Red Team M2: the anchor-impact lint end to end, 2+ paths, the substantive one not first ──


def _cai_run(script, changed_bytes, body, extra=("--nul",)):
    with tempfile.TemporaryDirectory() as d:
        c = os.path.join(d, "changed.bin")
        open(c, "wb").write(changed_bytes)
        b = os.path.join(d, "body.md")
        open(b, "w").write(body)
        s = os.path.join(d, "summary.md")
        r = subprocess.run(
            [sys.executable, script, "--changed-files", c, "--pr-body-file", b]
            + ["--summary-out", s, *extra],
            capture_output=True,
            text=True,
        )
        summary = open(s).read() if os.path.exists(s) else ""
        return r, summary


NO_SECTION = "just a PR body, no anchor impact section\n"
MULTI = "docs/a.md\0notes/b.md\0proofs/é.lean\0".encode()


def test_anchor_impact_nul_end_to_end_sees_a_later_non_ascii_proofs_path():
    r, summary = _cai_run(CAI, MULTI, NO_SECTION)
    assert r.returncode == 1, (r.stdout, r.stderr)
    assert "BLOCKING" in summary and "proofs/é.lean" in summary, summary


def test_anchor_impact_nul_end_to_end_inventory_path_not_first():
    changed = "docs/a.md\0archive/cth-inventory/x.json\0".encode()
    r, summary = _cai_run(CAI, changed, NO_SECTION)
    assert r.returncode == 1, (r.stdout, r.stderr)
    assert "archive/cth-inventory/x.json" in summary, summary


def test_anchor_impact_nul_end_to_end_non_substantive_list_passes():
    r, _ = _cai_run(CAI, "docs/a.md\0notes/b.md\0".encode(), NO_SECTION)
    assert r.returncode == 0, (r.stdout, r.stderr)


def test_mutant_anchor_impact_ignoring_nul_is_killed():
    """Red Team M2: read the legacy way, a NUL list is ONE line, so every path after the
    first is missed and the lint fails open. The mutant reproduces that; the shipped script
    does not."""
    src = open(CAI, encoding="utf-8").read()
    assert "parse_changed_files(args.changed_files, args.nul)" in src
    mutant = src.replace(
        "parse_changed_files(args.changed_files, args.nul)",
        "parse_changed_files(args.changed_files, False)",
    )
    with tempfile.TemporaryDirectory() as d:
        m = os.path.join(d, "check_cth_anchor_impact.py")
        open(m, "w", encoding="utf-8").write(mutant)
        rm, _ = _cai_run(m, MULTI, NO_SECTION)
        assert rm.returncode == 0, "the mutant must reproduce the fail-open"
    assert _cai_run(CAI, MULTI, NO_SECTION)[0].returncode == 1


if __name__ == "__main__":
    failures = 0
    for name, fn in sorted(globals().items()):
        if name.startswith("test_") and callable(fn):
            try:
                fn()
                print(f"PASS {name}")
            except AssertionError as exc:
                failures += 1
                print(f"FAIL {name}: {exc}")
    print(f"\n{failures} test(s) FAILED" if failures else "\nAll tests passed.")
    sys.exit(1 if failures else 0)
