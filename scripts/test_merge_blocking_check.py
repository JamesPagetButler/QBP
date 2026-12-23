#!/usr/bin/env python3
"""Tests for scripts/merge_blocking_check.py (#507 §7 required check — exit codes + output).

Run: python3 scripts/test_merge_blocking_check.py   (also pytest-collectable)
"""

import contextlib
import json
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import merge_blocking_check as c  # noqa: E402

SCRIPT = os.path.join(HERE, "merge_blocking_check.py")

ALL_TICKED = "## §I4 review\nSign-off required (merge-blocking):\n- [x] @a\n- [X] @b\n"
ONE_UNTICKED = (
    "Sign-off required (merge-blocking):\n- [ ] @qbp-architecture — coherence\n"
    "- [x] @cth-implementor — eval-side\nInformational readers (non-blocking):\n"
    "- [ ] @qbp-oppenheimer — theory shape\n"
)
ABSENT = "## Summary\nx\n\n## Test plan\n- [ ] CI green\n- [x] unit tests\n"
NILD = (
    "<!-- merge-blocking -->\n- [x] @a\n- [ ] ~~schema co-sign~~ ⊘ n/a\n"
    "- [ ] ⊘ two-axis\n<!-- /merge-blocking -->\n- [ ] informational\n"
)


def run(body, *flags):
    return subprocess.run(
        [sys.executable, SCRIPT, *flags], input=body, capture_output=True, text=True
    )


def test_all_ticked_passes():
    r = run(ALL_TICKED)
    assert r.returncode == 0, r.stdout
    assert r.stdout.startswith("unticked=0 ticked=2 nil=0 region=present"), r.stdout
    assert "::notice::" in r.stdout and "::error::" not in r.stdout, r.stdout


def test_one_unticked_fails_and_names_the_box():
    r = run(ONE_UNTICKED)
    assert r.returncode == 1, r.stdout
    assert "::error::unticked merge-blocking box: @qbp-architecture — coherence" in (
        r.stdout
    ), r.stdout
    assert "- [ ] @qbp-architecture — coherence" in r.stdout, r.stdout
    assert "@qbp-oppenheimer" not in r.stdout.split("::error::", 1)[1], r.stdout
    assert c.DOC_URL in r.stdout and "⊘-nil" in r.stdout, r.stdout


def test_absent_region_passes_with_warning():
    r = run(ABSENT)
    assert r.returncode == 0, r.stdout
    assert "region=absent" in r.stdout.splitlines()[0], r.stdout
    assert "::warning::" in r.stdout and "::error::" not in r.stdout, r.stdout
    assert "Sign-off required (merge-blocking):" in r.stdout, r.stdout
    assert "<!-- merge-blocking -->" in r.stdout, r.stdout


def test_absent_region_blocks_with_flip():
    r = run(ABSENT, "--absent-blocks")
    assert r.returncode == 1, r.stdout
    assert "::error::" in r.stdout and "::warning::" not in r.stdout, r.stdout


def test_nil_boxes_pass():
    r = run(NILD)
    assert r.returncode == 0, r.stdout
    assert r.stdout.startswith("unticked=0 ticked=1 nil=2 region=present"), r.stdout


def test_empty_body_is_absent_not_fail():
    assert run("").returncode == 0
    assert run("", "--absent-blocks").returncode == 1


def test_mixed_counts_every_unticked_box():
    body = "Sign-off required (merge-blocking):\n- [ ] @a\n- [x] @b\n- [ ] @c\n"
    r = run(body)
    assert r.returncode == 1
    assert r.stdout.count("::error::") == 2, r.stdout
    assert "unticked=2 ticked=1 nil=0 region=present" in r.stdout, r.stdout


def test_unticked_outside_region_does_not_fail():
    body = (
        "Sign-off required (merge-blocking):\n- [x] @a\n\n## Test plan\n- [ ] later\n"
    )
    assert run(body).returncode == 0


def test_annotations_are_single_line():
    body = "Sign-off required (merge-blocking):\n- [ ] @a\n"
    for line in run(body).stdout.splitlines():
        if line.startswith("::"):
            assert "\n" not in line and line.count("::") >= 2, line


def test_annotation_escapes_percent_and_newline():
    import contextlib
    import io

    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        c._annot("error", "100% done\r\nsecond line")
    assert buf.getvalue() == "::error::100%25 done%0D%0Asecond line\n", buf.getvalue()
    body = "Sign-off required (merge-blocking):\n- [ ] @a — 50% coverage\n"
    r = run(body)
    assert r.returncode == 1 and "50%25 coverage" in r.stdout, r.stdout
    assert "- [ ] @a — 50% coverage" in r.stdout, r.stdout  # human listing unescaped


def test_body_file_and_unreadable_file():
    import tempfile

    with tempfile.NamedTemporaryFile("w", suffix=".md", delete=False) as fh:
        fh.write(ONE_UNTICKED)
    try:
        assert run("", "--body-file", fh.name).returncode == 1
    finally:
        os.unlink(fh.name)
    r = run("", "--body-file", fh.name)  # now missing
    assert r.returncode == 2 and "::error::" in r.stdout, r.stdout


def test_check_function_parity_with_cli():
    import contextlib
    import io

    for body, want in ((ALL_TICKED, 0), (ONE_UNTICKED, 1), (ABSENT, 0), (NILD, 0)):
        with contextlib.redirect_stdout(io.StringIO()):
            assert c.check(body) == want == run(body).returncode, body


def test_never_edits_anything():
    src = open(SCRIPT, encoding="utf-8").read()
    assert "gh pr edit" not in src and "gh api" not in src
    # two reads only (#835 added the changed-file list); no write mode anywhere
    # three reads only (body, changed-file list, workflow files for the R2 lane
    # derivation); no write mode anywhere
    assert src.count("open(") == 3, src.count("open(")
    assert "open(args.body_file" in src and "open(args.changed_file" in src
    assert '"w"' not in src and "'w'" not in src


# ---- #835 beekeeper-box scope guard (ruling 2026-11-24, QBP#714 issuecomment-7147354671)

HK = ["housekeeping", "tier-2-review"]
HVR_NILD = (
    "Sign-off required (merge-blocking):\n- [x] Red Team review\n- [x] Gemini review\n"
    "- [ ] ~~Human Visual Review (beekeeper)~~ ⊘ pure housekeeping\n"
    "- [ ] ~~Merge authorized (beekeeper; QBP lane)~~ ⊘ pure housekeeping\n"
)
BK_TICKED = (
    "Sign-off required (merge-blocking):\n- [x] Red Team review\n- [x] Gemini review\n"
    "- [x] Human Visual Review (beekeeper)\n- [x] Merge authorized (beekeeper; QBP lane)\n"
)
OTHER_NILD = (
    "Sign-off required (merge-blocking):\n- [x] Red Team review\n"
    "- [ ] ~~schema co-sign~~ ⊘ n/a\n- [x] Human Visual Review (beekeeper)\n"
    "- [x] Merge authorized (beekeeper; QBP lane)\n"
)
NO_BK_BOXES = (
    "Sign-off required (merge-blocking):\n- [x] Red Team review\n- [x] Gemini review\n"
)


REPO = os.path.dirname(HERE)


def _scoped(body, labels, changed, head_root=None):
    import tempfile

    with tempfile.NamedTemporaryFile("w", suffix=".txt", delete=False) as fh:
        fh.write("\n".join(changed) + "\n")
        path = fh.name
    try:
        extra = [f"--head-root={head_root}"] if head_root else []
        return run(
            body, f"--labels={','.join(labels)}", f"--changed-file={path}", *extra
        )
    finally:
        os.unlink(path)


def test_hvr_nil_passes_on_pure_housekeeping():
    r = _scoped(HVR_NILD, HK, ["scripts/x.py", "docs/notes.md"])
    assert r.returncode == 0, r.stdout


def test_hvr_nil_fails_without_housekeeping_label():
    r = _scoped(HVR_NILD, ["tier-2-review"], ["scripts/x.py"])
    assert r.returncode == 1 and "no `housekeeping` label" in r.stdout, r.stdout
    assert r.stdout.count("::error::⊘-nil'd beekeeper box") == 2, r.stdout


def test_housekeeping_label_match_is_exact():
    # near-miss labels fail closed; surrounding whitespace is stripped
    assert _scoped(HVR_NILD, ["Housekeeping"], ["scripts/x.py"]).returncode == 1
    assert _scoped(HVR_NILD, ["housekeeping "], ["scripts/x.py"]).returncode == 0


def test_hvr_nil_fails_on_every_theory_path_even_if_housekeeping():
    for path in (
        "proofs/QBP/Foo.lean",
        "docs/foundations/a.md",
        "docs/theory/b.md",
        "paper/main.tex",
        "archive/cth-inventory/x.json",
    ):
        r = _scoped(HVR_NILD, ["housekeeping"], ["scripts/x.py", path])
        assert r.returncode == 1 and "theory-bearing" in r.stdout, (path, r.stdout)


def test_rename_out_of_proofs_counts_as_theory():
    # the workflow writes BOTH filename and previous_filename for a rename (F1)
    r = _scoped(HVR_NILD, ["housekeeping"], ["archive/X.lean", "proofs/QBP/X.lean"])
    assert r.returncode == 1 and "theory-bearing" in r.stdout, r.stdout


def test_hvr_nil_fails_on_tier3_label_case_folded():
    for lab in ("tier-3-review", "Tier-3-Review", " tier-3-review "):
        r = _scoped(HVR_NILD, ["housekeeping", lab], ["scripts/x.py"])
        assert r.returncode == 1 and "theory-bearing" in r.stdout, (lab, r.stdout)


def test_theory_status_never_depends_on_a_missing_label():
    # no tier-3 label yet (GITHUB_TOKEN auto-label race, F2): paths alone decide
    r = _scoped(HVR_NILD, ["housekeeping"], ["paper/a.tex"])
    assert r.returncode == 1, r.stdout


def test_lane_files_are_never_pure_housekeeping():
    for path in (
        "CONTRIBUTING.md",
        "docs/workflows/review_tiers.md",
        ".github/PULL_REQUEST_TEMPLATE/tier-2.md",
        ".github/workflows/merge-blocking-boxes.yml",
        ".github/workflows/tier-3-review-gate.yml",
        ".github/workflows/pr-check-status.yml",
        "scripts/merge_blocking_check.py",
        "scripts/pr_merge_blocking_boxes.py",
        "scripts/merge_blocking_verdict_source.py",
        "scripts/check_tier3_label.py",
        ".github/CODEOWNERS",
    ):
        r = _scoped(HVR_NILD, ["housekeeping"], [path])
        assert r.returncode == 1 and "merge-lane" in r.stdout, (path, r.stdout)
    # a similarly-named file that is not a lane file stays housekeeping
    assert _scoped(HVR_NILD, HK, ["docs/CONTRIBUTING-notes.md"]).returncode == 0


def test_pr_838_itself_cannot_nil_the_boxes():
    changed = [
        ".github/PULL_REQUEST_TEMPLATE/tier-2.md",
        ".github/workflows/merge-blocking-boxes.yml",
        "CONTRIBUTING.md",
        "docs/workflows/review_tiers.md",
        "scripts/merge_blocking_check.py",
    ]
    assert _scoped(HVR_NILD, HK, changed).returncode == 1


def test_hvr_nil_fails_closed_without_scope_inputs():
    r = run(HVR_NILD)
    assert r.returncode == 1 and "fail closed" in r.stdout, r.stdout


def test_nil_name_variants_are_all_caught():
    for box in (
        "HVR",
        "HVRs",
        "H.V.R.",
        "Human-Visual-Review",
        "Human\u200bVisual Review",
        "ＨＶＲ",  # fullwidth → NFKC (kills a dropped normalize)
        "Mer\u200bge author\u200bised",  # zero-width inside words (kills a dropped _ZW_RE)
        "Visual review (beekeeper)",
        "Beekeeper review",
        "Merge authorised",
        "Merge approval (beekeeper)",
    ):
        # both canonical boxes ticked, so only the nil rule can turn this red
        body = BK_TICKED + f"- [ ] ~~{box}~~ ⊘ pure housekeeping\n"
        r = _scoped(body, ["tier-2-review"], ["scripts/x.py"])
        assert r.returncode == 1 and "⊘-nil'd beekeeper box" in r.stdout, (
            box,
            r.stdout,
        )
        assert "required beekeeper box missing" not in r.stdout, (box, r.stdout)


def test_ordinary_nils_stay_ordinary():
    # M4e: the wide nil match must not swallow unrelated nils
    for box in ("schema co-sign", "Red Team review", "Gemini review", "two-axis"):
        body = BK_TICKED + f"- [ ] ~~{box}~~ ⊘ n/a\n"
        r = _scoped(body, ["tier-2-review"], ["scripts/x.py"])
        assert r.returncode == 0, (box, r.stdout)


def test_other_nils_unaffected_by_guard():
    assert run(OTHER_NILD).returncode == 0
    assert _scoped(OTHER_NILD, ["tier-3-review"], ["proofs/a.lean"]).returncode == 0


def test_tier2_requires_ticked_bk_boxes_present():
    # F5: a deleted HVR / merge-authorized box cannot pass on a Tier 2+ PR
    r = _scoped(NO_BK_BOXES, ["tier-2-review"], ["scripts/x.py"])
    assert r.returncode == 1 and r.stdout.count("required beekeeper box missing") == 2
    assert _scoped(BK_TICKED, ["tier-2-review"], ["scripts/x.py"]).returncode == 0


def test_theory_pr_requires_ticked_bk_boxes_even_with_lookalike_nil():
    # a Cyrillic-а lookalike evades the name match, but the positive rule catches it
    body = NO_BK_BOXES + "- [ ] ~~Humаn Visuаl Rеviеw~~ ⊘ x\n"
    r = _scoped(body, ["tier-3-review"], ["proofs/a.lean"])
    assert r.returncode == 1 and "required beekeeper box missing" in r.stdout, r.stdout


def test_box_moved_out_of_region_is_missing():
    body = (
        NO_BK_BOXES
        + "\nSome prose.\n- [x] Human Visual Review\n- [x] Merge authorized\n"
    )
    assert _scoped(body, ["tier-2-review"], ["scripts/x.py"]).returncode == 1


def test_unticked_bk_box_reported_once_as_unticked():
    body = (
        NO_BK_BOXES + "- [ ] Human Visual Review (beekeeper)\n- [x] Merge authorized\n"
    )
    r = _scoped(body, ["tier-2-review"], ["scripts/x.py"])
    assert r.returncode == 1 and "unticked merge-blocking box: Human Visual" in r.stdout
    assert "required beekeeper box missing" not in r.stdout, r.stdout


def test_plain_tier1_and_pure_housekeeping_need_no_bk_boxes():
    assert _scoped(NO_BK_BOXES, ["tier-1-review"], ["docs/x.md"]).returncode == 0
    assert _scoped(NO_BK_BOXES, HK, ["scripts/x.py"]).returncode == 0
    # a tier-1 label cannot exempt theory or lane files
    assert _scoped(NO_BK_BOXES, ["tier-1-review"], ["paper/a.tex"]).returncode == 1
    assert _scoped(NO_BK_BOXES, ["tier-1-review"], ["CONTRIBUTING.md"]).returncode == 1


def test_label_starting_with_dash_is_parsed():
    r = _scoped(BK_TICKED, ["-x", "tier-2-review"], ["scripts/x.py"])
    assert r.returncode == 0, (r.returncode, r.stdout, r.stderr)


def test_theory_definition_is_superset_of_both_gates():
    import check_pr_prose_claims as lint
    import check_tier3_label as t3

    for p in lint.THEORY_PATHS:
        assert p.startswith(c.THEORY_PATHS), p
    assert c.THEORY_LABEL == lint.THEORY_LABEL == t3.TIER3_LABEL
    for g in t3.THEORY_GLOBS:
        prefix = g.split("*", 1)[0]
        assert prefix.startswith(c.THEORY_PATHS), g


def test_workflow_scope_wiring():
    """F6: pin the #835 wiring in merge-blocking-boxes.yml."""
    import yaml

    wf = yaml.safe_load(open(WORKFLOW, encoding="utf-8"))
    on = wf.get("on", wf.get(True))
    types = on["pull_request"]["types"]
    assert "labeled" in types and "unlabeled" in types, types
    steps = wf["jobs"]["merge-blocking-boxes"]["steps"]
    scope = [s for s in steps if s.get("id") == "scope"]
    assert len(scope) == 1, steps
    run_ = scope[0]["run"]
    assert "--paginate" in run_, run_
    assert (
        """--jq '.[] | [.filename, (.previous_filename // "")] | @tsv'""" in run_
    ), run_
    assert '[ "$n_api" != "$n_pr" ]' in run_, run_
    mism = run_.split('[ "$n_api" != "$n_pr" ]', 1)[1].split("\nfi", 1)[0]
    assert "exit 1" in mism, mism
    assert 'echo "proofs/__enumeration_incomplete__" >> /tmp/changed.txt' in run_, run_
    assert "-gt 3000" in run_, run_
    verdict = steps[-1]
    assert (
        '${SCOPE:+"--labels=$LABELS" --changed-file=/tmp/changed.txt --head-root=.}'
        in verdict["run"]
    ), verdict["run"]
    assert verdict["env"]["SCOPE"] == "${{ steps.scope.outputs.supported }}"
    assert verdict["env"]["LABELS"] == "${{ steps.scope.outputs.labels }}"


def test_tier3_gate_sees_both_sides_of_a_rename():
    wf = open(
        os.path.join(
            os.path.dirname(HERE), ".github", "workflows", "tier-3-review-gate.yml"
        ),
        encoding="utf-8",
    ).read()
    assert (
        "git diff -z --name-only --no-renames" in wf
    ), "tier-3 gate must list rename sources (and be NUL-separated, issue #870)"


# ---- round 3 (delta Red Team at eaaaa86, PR #838)

PR828_BODY = (
    "## Follow-ups (not forced, not done here)\n\n- x\n\n## Review / merge\n\n"
    "- [ ] Security check (Thompson via deming) PASS\n"
    "- [x] Red Team review — APPROVE\n- [x] Gemini review (real API)\n"
    "- [ ] Human Visual Review (beekeeper)\n- [ ] merge authorized\n\n---\n*Tier 2*\n"
)
PR828_LABELS = ["housekeeping", "tier-2-review", "tier-3-review", "review-ready"]
PR828_FILES = [f"proofs/QBP/File{i}.lean" for i in range(16)]


def test_r1_pr828_shape_no_region_on_theory_pr_is_red():
    r = _scoped(PR828_BODY, PR828_LABELS, PR828_FILES)
    assert (
        r.returncode == 1 and "no §2.2 region on a theory / merge-lane PR" in r.stdout
    )
    # empty body, no labels, theory paths: still red
    assert _scoped("", [], PR828_FILES).returncode == 1


def test_r1_no_region_on_lane_pr_is_red():
    assert _scoped(ABSENT, ["housekeeping"], ["CONTRIBUTING.md"]).returncode == 1


def test_r1_no_region_elsewhere_stays_warn_only():
    for labels, changed in ((["tier-2-review"], ["src/x.py"]), (HK, ["docs/x.md"])):
        r = _scoped(ABSENT, labels, changed)
        assert r.returncode == 0 and "::warning::" in r.stdout, (labels, r.stdout)
    # unscoped (no inputs) keeps the #781 policy too
    assert run(ABSENT).returncode == 0


R2_FILES = (
    "scripts/notifier_review_state.py",
    ".github/workflows/pr-process-lints.yml",
    "scripts/check_pr_prose_claims.py",
    "scripts/check_notifier_workflow_list.py",
    ".github/workflows/closing-ac-guard.yml",
    ".github/workflows/reopen-falsely-closed.yml",
)
# the hand list as of round 2 + the six R2 names: the structural set must cover it
HAND_LIST = (
    "CONTRIBUTING.md",
    "docs/workflows/review_tiers.md",
    ".github/PULL_REQUEST_TEMPLATE/tier-2.md",
    ".github/CODEOWNERS",
    "CODEOWNERS",
    "docs/CODEOWNERS",
    ".github/workflows/merge-blocking-boxes.yml",
    ".github/workflows/tier-3-review-gate.yml",
    ".github/workflows/pr-check-status.yml",
    "scripts/merge_blocking_check.py",
    "scripts/pr_merge_blocking_boxes.py",
    "scripts/merge_blocking_verdict_source.py",
    "scripts/check_tier3_label.py",
    "scripts/pr_box_evidence.py",
) + R2_FILES


def test_r2_missing_gate_files_are_lane():
    # with the real head checkout, so the backstop's fail-closed default can't mask
    # a lane workflow that is lane only by NAME (no write grant of its own)
    for path in R2_FILES:
        for hr in (None, REPO):
            r = _scoped(HVR_NILD, ["housekeeping"], [path], head_root=hr)
            assert r.returncode == 1 and "merge-lane" in r.stdout, (path, hr, r.stdout)


def test_r2_structural_set_covers_the_hand_list():
    for path in HAND_LIST:
        assert c.touches_lane([path]), path
    derived = c.workflow_scripts()
    assert derived is not None and len(derived) > 20, derived
    for path in HAND_LIST:
        if path.startswith("scripts/"):
            assert path in derived, f"{path} not derived from any workflow"


def test_r4_fixed_lane_files_and_codeowners():
    for path in (
        ".github/PULL_REQUEST_TEMPLATE/tier-1.md",
        "CONTRIBUTING.md",
        "docs/workflows/review_tiers.md",
        ".github/CODEOWNERS",
        "sub/CODEOWNERS",
    ):
        assert c.touches_lane([path]), path
    # a script no lane workflow references stays housekeeping
    assert not c.touches_lane(["scripts/some_unreferenced_helper.py"])


def test_r4_narrow_set_is_the_lane_workflows_and_their_scripts():
    derived = c.workflow_scripts()
    assert derived is not None
    for s_ in (
        "scripts/audit_closed_acs.py",
        "scripts/check_closing_acs.py",
        "scripts/check_pending_upgrades.py",
        "scripts/check_job_display_names.py",
    ):
        assert s_ in derived, s_
    # ordinary CI / content-lint scripts are NOT in the narrow set
    for s_ in (
        "scripts/agda_forbidden_tokens.py",
        "scripts/tenancy_xref_linter.py",
        "scripts/root_audit.py",
        "scripts/list_numeric_anchors.py",
    ):
        assert s_ not in derived, s_


# PR #826 (Agda CI) and PR #778 (Lean CI): named housekeeping by the ruling
PR826_FILES = [
    ".github/workflows/agda-cubical.yml",
    ".github/workflows/agda-substrate.yml",
    "scripts/agda_forbidden_tokens.py",
    "scripts/test_agda_forbidden_tokens.py",
]
PR778_FILES = [".github/workflows/ci.yml", ".github/workflows/lean-foundations.yml"]


def test_r4_pr826_and_pr778_stay_pure_housekeeping():
    old, c._HEAD_ROOT = c._HEAD_ROOT, REPO
    try:
        for files in (PR826_FILES, PR778_FILES):
            assert not c.touches_lane(files), files
    finally:
        c._HEAD_ROOT = old
    for files in (PR826_FILES, PR778_FILES):
        r = _scoped(HVR_NILD, HK, files, head_root=REPO)
        assert r.returncode == 0, (files, r.stdout)


def test_r4_backstop_workflow_gaining_power_is_lane():
    import tempfile

    for grant in (
        "permissions:\n  pull-requests: write\n",
        "permissions:\n  issues: write\n",
        "permissions:\n  contents: write\n",
        "permissions: write-all\n",
        "run: gh pr merge 1 --squash\n",
        "run: gh pr edit 1 --add-label x\n",
        "run: gh pr close 1\n",
        "run: gh issue close 2\n",
        "run: gh issue reopen 2\n",
        "run: gh issue edit 2 --add-label y\n",
    ):
        with tempfile.TemporaryDirectory() as head:
            os.makedirs(os.path.join(head, ".github", "workflows"))
            with open(os.path.join(head, ".github", "workflows", "ci.yml"), "w") as fh:
                fh.write("name: CI\n" + grant)
            r = _scoped(HVR_NILD, HK, [".github/workflows/ci.yml"], head_root=head)
            assert r.returncode == 1 and "merge-lane" in r.stdout, (grant, r.stdout)
    # a read-only workflow edit stays housekeeping; a deleted workflow too
    with tempfile.TemporaryDirectory() as head:
        os.makedirs(os.path.join(head, ".github", "workflows"))
        with open(os.path.join(head, ".github", "workflows", "ci.yml"), "w") as fh:
            fh.write("name: CI\npermissions:\n  contents: read\n")
        assert (
            _scoped(
                HVR_NILD, HK, [".github/workflows/ci.yml"], head_root=head
            ).returncode
            == 0
        )
        assert (
            _scoped(
                HVR_NILD, HK, [".github/workflows/gone.yml"], head_root=head
            ).returncode
            == 0
        )


def test_r4_backstop_fails_closed_without_head_root():
    r = _scoped(HVR_NILD, HK, PR778_FILES)
    assert r.returncode == 1 and "merge-lane" in r.stdout, r.stdout


def test_r2_derivation_fails_closed_without_workflows():
    import tempfile

    with tempfile.TemporaryDirectory() as d:
        assert c.workflow_scripts(d) is None
        assert c.touches_lane(["scripts/some_unreferenced_helper.py"], root=d)
        assert c.touches_lane([".github/workflows/ci.yml"], root=d)
        assert not c.touches_lane(["docs/x.md"], root=d)
        # cannot derive → a read-only workflow edit is still lane (fails closed even
        # when the backstop, given a head copy, would say "no power")
        old, c._HEAD_ROOT = c._HEAD_ROOT, REPO
        try:
            assert c.touches_lane([".github/workflows/ci.yml"], root=d)
            assert not c.touches_lane([".github/workflows/ci.yml"])
        finally:
            c._HEAD_ROOT = old
        wf = os.path.join(d, ".github", "workflows")
        os.makedirs(wf)
        os.makedirs(os.path.join(d, "scripts"))
        # every lane workflow present but one → still None (partial read fails open)
        for n in c.LANE_WORKFLOWS[1:]:
            with open(os.path.join(wf, n), "w") as fh:
                fh.write("name: x\n")
        assert c.workflow_scripts(d) is None
        # all present, one references a gate script that imports a helper
        with open(os.path.join(wf, c.LANE_WORKFLOWS[0]), "w") as fh:
            fh.write('run: python3 "$SRC_DIR/scripts/gate_x.py"\n')
        with open(os.path.join(d, "scripts", "gate_x.py"), "w") as fh:
            fh.write("import helper_y\nimport os\n")
        with open(os.path.join(d, "scripts", "helper_y.py"), "w") as fh:
            fh.write("X = 1\n")
        assert c.workflow_scripts(d) == {"scripts/gate_x.py", "scripts/helper_y.py"}
        assert c.touches_lane(["scripts/helper_y.py"], root=d)
        assert not c.touches_lane(["scripts/other.py"], root=d)
        # a non-UTF-8 lane workflow → None, not a crash
        with open(os.path.join(wf, c.LANE_WORKFLOWS[1]), "wb") as fh:
            fh.write(b"\xff\xfe\x00bad")
        assert c.workflow_scripts(d) is None
        with open(os.path.join(wf, c.LANE_WORKFLOWS[1]), "w") as fh:
            fh.write("name: x\n")
        # an unparseable lane script → None
        with open(os.path.join(d, "scripts", "gate_x.py"), "w") as fh:
            fh.write("def (:\n")
        assert c.workflow_scripts(d) is None


def test_r3_n12_merge_blocking_box_is_not_merge_authorized():
    body = (
        NO_BK_BOXES
        + "- [x] Human Visual Review (beekeeper)\n- [x] Merge-blocking boxes green\n"
    )
    r = _scoped(body, ["tier-2-review"], ["src/x.py"])
    assert (
        r.returncode == 1 and "Merge authorized (beekeeper; QBP lane)" in r.stdout
    ), r.stdout


def test_r3_m4f_n9_nil_variants():
    for box in ("Merge approval", "Human_Visual_Review"):
        body = BK_TICKED + f"- [ ] ~~{box}~~ ⊘ pure housekeeping\n"
        r = _scoped(body, ["tier-2-review"], ["src/x.py"])
        assert r.returncode == 1 and "⊘-nil'd beekeeper box" in r.stdout, (
            box,
            r.stdout,
        )


def _head_with(rel, content, binary=False):
    import tempfile

    d = tempfile.mkdtemp()
    full = os.path.join(d, rel)
    os.makedirs(os.path.dirname(full), exist_ok=True)
    with open(full, "wb" if binary else "w") as fh:
        fh.write(content)
    return d


def test_r5_f2_backstop_catches_every_write_form():
    import shutil

    for grant in (
        'permissions:\n  "pull-requests": write\n',
        'permissions:\n  pull-requests: "write"\n',
        "permissions:\n  'issues': 'write'\n",
        "permissions:\n  statuses: write\n",
        "permissions:\n  checks: write\n",
        "permissions:\n  actions: write\n",
        "permissions: {pull-requests: write}\n",
        "env:\n  GH_TOKEN: ${{ secrets.SIBLING_READ_TOKEN }}\n",
        "env:\n  T: ${{ secrets['OTHER_PAT'] }}\n",
        "jobs:\n  x:\n    uses: ./.github/workflows/y.yml\n    secrets: inherit\n",
    ):
        head = _head_with(".github/workflows/new.yml", "name: N\n" + grant)
        try:
            r = _scoped(HVR_NILD, HK, [".github/workflows/new.yml"], head_root=head)
            assert r.returncode == 1 and "merge-lane" in r.stdout, (grant, r.stdout)
        finally:
            shutil.rmtree(head)


def test_r5_f2_non_merge_scopes_and_github_token_are_not_power():
    import shutil

    for ok in (
        "permissions:\n  contents: read\n  security-events: write\n",
        "env:\n  GH_TOKEN: ${{ secrets.GITHUB_TOKEN }}\n",
        "env:\n  GH_TOKEN: ${{ github.token }}\n",
    ):
        head = _head_with(".github/workflows/new.yml", "name: N\n" + ok)
        try:
            r = _scoped(HVR_NILD, HK, [".github/workflows/new.yml"], head_root=head)
            assert r.returncode == 0, (ok, r.stdout)
        finally:
            shutil.rmtree(head)


def test_r5_f3_composite_action_backstop():
    import shutil

    for name in ("action.yml", "action.yaml"):
        rel = f".github/actions/m/{name}"
        head = _head_with(
            rel, "runs:\n  using: composite\n  steps:\n    - run: gh pr merge 1\n"
        )
        try:
            r = _scoped(HVR_NILD, HK, [rel], head_root=head)
            assert r.returncode == 1 and "merge-lane" in r.stdout, (rel, r.stdout)
        finally:
            shutil.rmtree(head)
    head = _head_with(".github/actions/m/action.yml", "runs:\n  using: composite\n")
    try:
        r = _scoped(HVR_NILD, HK, [".github/actions/m/action.yml"], head_root=head)
        assert r.returncode == 0, r.stdout
    finally:
        shutil.rmtree(head)
    # no head copy → fail closed for actions too
    assert _scoped(HVR_NILD, HK, [".github/actions/m/action.yml"]).returncode == 1


def _child_cpu():
    """CPU seconds (user + sys) used so far by waited-for child processes.
    Timing checks compare this, not wall clock: boxrun's thermal guard
    SIGSTOPs the run, and a pause must not read as a slow judge (#877)."""
    import resource

    ru = resource.getrusage(resource.RUSAGE_CHILDREN)
    return ru.ru_utime + ru.ru_stime


# a wall-clock bound only to catch a true hang; generous, so a thermal pause
# cannot trip it.  The real timing limit is the CPU assertion beside it.
HANG_GUARD_S = 120


def test_r5_f4_f6_symlink_and_unreadable_head_workflow_are_lane():
    import shutil
    import tempfile

    # F4: symlink → lane without reading (a /dev/zero target would hang a read)
    d = tempfile.mkdtemp()
    try:
        os.makedirs(os.path.join(d, ".github", "workflows"))
        os.symlink("/dev/zero", os.path.join(d, ".github", "workflows", "z.yml"))
        cpu0 = _child_cpu()
        r = subprocess.run(
            [
                sys.executable,
                SCRIPT,
                "--labels=housekeeping",
                f"--changed-file={_write_tmp('.github/workflows/z.yml')}",
                f"--head-root={d}",
            ],
            input=HVR_NILD,
            capture_output=True,
            text=True,
            timeout=HANG_GUARD_S,
        )
        # was a 30 s wall-clock timeout: now 30 s of the judge's CPU
        assert _child_cpu() - cpu0 < 30, _child_cpu() - cpu0
        assert r.returncode == 1 and "merge-lane" in r.stdout, r.stdout
    finally:
        shutil.rmtree(d)
    # F6 (kills B5): a non-UTF-8 head workflow counts as power
    head = _head_with(
        ".github/workflows/bad.yml", b"\xff\xfe\x00name: x\n", binary=True
    )
    try:
        r = _scoped(HVR_NILD, HK, [".github/workflows/bad.yml"], head_root=head)
        assert r.returncode == 1 and "merge-lane" in r.stdout, r.stdout
    finally:
        shutil.rmtree(head)


def _write_tmp(text):
    import tempfile

    fh = tempfile.NamedTemporaryFile("w", suffix=".txt", delete=False)
    fh.write(text + "\n")
    fh.close()
    return fh.name


def test_r5_f1_verdict_job_runs_no_head_code():
    """F1: no step in the verdict job executes a head-side file; head self-tests
    run in a separate job (another runner), so head code cannot rewrite base/."""
    import yaml

    wf = yaml.safe_load(open(WORKFLOW, encoding="utf-8"))
    jobs = wf["jobs"]
    verdict_job = jobs["merge-blocking-boxes"]
    assert verdict_job["name"] == "Merge-blocking boxes"
    for st in verdict_job["steps"]:
        run_ = st.get("run", "")
        # every python3 invocation must target the judging copy ($SRC_DIR or base/)
        for m in re.finditer(r"python3\s+(\S+)", run_):
            target = m.group(1).strip('"')
            assert target.startswith(("$SRC_DIR/", "base/", '"$SEL"', "$SEL", "-")), (
                st,
                target,
            )
        assert "SEL=scripts/" not in run_, st  # no head selector fallback
    sel = [st for st in verdict_job["steps"] if st.get("id") == "src"][0]["run"]
    assert "SEL=base/scripts/merge_blocking_verdict_source.py" in sel, sel
    # the head self-tests live in their own job with a distinct display name
    head_jobs = [
        (k, j)
        for k, j in jobs.items()
        if k != "merge-blocking-boxes"
        and any(
            "python3 scripts/test_merge_blocking_check.py" in s.get("run", "")
            for s in j["steps"]
        )
    ]
    assert len(head_jobs) == 1, list(jobs)
    k, j = head_jobs[0]
    assert j.get("name") != "Merge-blocking boxes" and "needs" not in j, (k, j)


def _power_rc(rel, content, binary=False):
    import shutil

    head = _head_with(rel, content, binary=binary)
    try:
        return _scoped(HVR_NILD, HK, [rel], head_root=head)
    finally:
        shutil.rmtree(head)


def test_r6_g2_yaml_bypasses_are_power():
    for body in (
        # anchor + alias
        "x-perm: &w write\npermissions:\n  pull-requests: *w\n",
        # folded / literal block scalars
        "permissions:\n  pull-requests: >-\n    write\n",
        "permissions:\n  pull-requests: |-\n    write\n",
        # double-quoted escape
        'permissions:\n  pull-requests: "\\x77rite"\n',
        # anchored mapping, escaped key, complex key, job level
        "x: &p\n  statuses: write\npermissions: *p\n",
        'permissions:\n  "pull\\x2drequests": write\n',
        "permissions:\n  ? pull-requests\n  : write\n",
        "jobs:\n  a:\n    runs-on: x\n    permissions:\n      checks: write\n",
        # explicit write-all (G6 / B4)
        "permissions: write-all\n",
        "jobs:\n  a:\n    permissions: write-all\n",
        # only the structural walk sees these (kills G2d / G2f): escaped write-all,
        # and an escaped grant nested at job level
        'permissions: "write\\x2dall"\n',
        'x-a: &a "write\\x2dall"\npermissions: *a\n',
        'jobs:\n  a:\n    runs-on: x\n    permissions:\n      checks: "\\x77rite"\n',
    ):
        r = _power_rc(".github/workflows/new.yml", "name: N\n" + body)
        assert r.returncode == 1 and "merge-lane" in r.stdout, (body, r.stdout)


def test_r6_g2_computed_secret_access_is_power():
    for body in (
        "env:\n  T: ${{ secrets[format('{0}', 'SIBLING_READ_TOKEN')] }}\n",
        "env:\n  T: ${{ toJSON(secrets) }}\n",
        "env:\n  T: ${{ secrets.GITHUB_TOKENX }}\n",
        'env:\n  T: ${{ secrets[ "X" ] }}\n',
    ):
        r = _power_rc(".github/workflows/new.yml", "name: N\n" + body)
        assert r.returncode == 1 and "merge-lane" in r.stdout, (body, r.stdout)
    for ok in (
        "env:\n  T: ${{ secrets.GITHUB_TOKEN }}\n",
        "env:\n  T: ${{ secrets['GITHUB_TOKEN'] }}\n",
    ):
        assert (
            _power_rc(".github/workflows/new.yml", "name: N\n" + ok).returncode == 0
        ), ok


def test_r6_g2_unparseable_yaml_is_power():
    r = _power_rc(".github/workflows/new.yml", "name: N\npermissions: [unclosed\n")
    assert r.returncode == 1 and "merge-lane" in r.stdout, r.stdout
    r = _power_rc(".github/workflows/new.yml", "- just\n- a list\n")
    assert r.returncode == 1, r.stdout


def test_r6_g3_only_security_events_is_exempt():
    for scope in ("id-token", "attestations"):
        r = _power_rc(
            ".github/workflows/new.yml", f"name: N\npermissions:\n  {scope}: write\n"
        )
        assert r.returncode == 1, (scope, r.stdout)
    ok = "name: N\npermissions:\n  contents: read\n  security-events: write\n"
    assert _power_rc(".github/workflows/new.yml", ok).returncode == 0
    assert c.NON_MERGE_WRITE_SCOPES == frozenset({"security-events"})
    # PR #778 (Lean CI; ci.yml grants security-events: write for CodeQL) stays housekeeping
    assert _scoped(HVR_NILD, HK, PR778_FILES, head_root=REPO).returncode == 0


def test_r6_g5_composite_helper_files():
    import shutil
    import tempfile

    d = tempfile.mkdtemp()
    try:
        os.makedirs(os.path.join(d, ".github", "actions", "m"))
        with open(os.path.join(d, ".github", "actions", "m", "action.yml"), "w") as fh:
            fh.write("runs:\n  using: composite\n  steps:\n    - run: ./run.sh\n")
        with open(os.path.join(d, ".github", "actions", "m", "run.sh"), "w") as fh:
            fh.write("echo hi\n")
        helper = [".github/actions/m/run.sh"]
        # plain action + plain helper → housekeeping
        assert _scoped(HVR_NILD, HK, helper, head_root=d).returncode == 0
        # helper itself gains a merge verb → lane
        with open(os.path.join(d, ".github", "actions", "m", "run.sh"), "w") as fh:
            fh.write("gh pr merge 1\n")
        assert _scoped(HVR_NILD, HK, helper, head_root=d).returncode == 1
        # helper plain again, but the enclosing action.yml is powerful → lane
        with open(os.path.join(d, ".github", "actions", "m", "run.sh"), "w") as fh:
            fh.write("echo hi\n")
        with open(os.path.join(d, ".github", "actions", "m", "action.yml"), "w") as fh:
            fh.write(
                "runs:\n  using: composite\n  steps:\n    - run: gh issue close 1\n"
            )
        assert _scoped(HVR_NILD, HK, helper, head_root=d).returncode == 1
        # a file under .github/actions/ with no enclosing action file → fail closed
        os.makedirs(os.path.join(d, ".github", "actions", "orphan"))
        with open(os.path.join(d, ".github", "actions", "orphan", "x.sh"), "w") as fh:
            fh.write("echo hi\n")
        orphan = [".github/actions/orphan/x.sh"]
        assert _scoped(HVR_NILD, HK, orphan, head_root=d).returncode == 1
    finally:
        shutil.rmtree(d)


def test_r6_g6_actions_fail_closed_when_derivation_fails():
    # kills F3b: derivation None → a changed composite action is lane even when
    # its head copy has no power
    import shutil
    import tempfile

    head = _head_with(".github/actions/x/action.yml", "runs:\n  using: composite\n")
    root = tempfile.mkdtemp()
    old, c._HEAD_ROOT = c._HEAD_ROOT, head
    try:
        assert c.workflow_scripts(root) is None
        assert c.touches_lane([".github/actions/x/action.yml"], root=root)
        assert not c.touches_lane([".github/actions/x/action.yml"])
    finally:
        c._HEAD_ROOT = old
        shutil.rmtree(head)
        shutil.rmtree(root)


def test_r7_read_is_bounded_and_oversize_fails_closed():
    """2026-11-26 host OOM: _read must never slurp a whole file. Over
    MAX_READ_BYTES → None (power / lane); at the limit → read normally."""
    import shutil
    import tempfile

    d = tempfile.mkdtemp()
    try:
        big = os.path.join(d, "big.yml")
        with open(big, "w") as fh:
            fh.write("# x\n" * (c.MAX_READ_BYTES // 4 + 8))
        assert c._read(big) is None
        ok = os.path.join(d, "ok.yml")
        with open(ok, "w") as fh:
            fh.write("a" * c.MAX_READ_BYTES)
        assert c._read(ok) == "a" * c.MAX_READ_BYTES
    finally:
        shutil.rmtree(d)
    # an oversized, otherwise harmless head workflow counts as lane
    body = "name: N\n" + "# padding\n" * (c.MAX_READ_BYTES // 10 + 8)
    r = _power_rc(".github/workflows/new.yml", body)
    assert r.returncode == 1 and "merge-lane" in r.stdout, r.stdout[:300]


def test_r7_symlink_to_harmless_file_is_still_lane():
    """Kills P7 without any endless device: a symlinked workflow is lane by the
    islink guard alone, even when its target is a small, powerless file."""
    import shutil
    import tempfile

    d = tempfile.mkdtemp()
    try:
        wf = os.path.join(d, ".github", "workflows")
        os.makedirs(wf)
        with open(os.path.join(d, "plain.yml"), "w") as fh:
            fh.write("name: plain\npermissions:\n  contents: read\n")
        os.symlink(os.path.join(d, "plain.yml"), os.path.join(wf, "z.yml"))
        r = _scoped(HVR_NILD, HK, [".github/workflows/z.yml"], head_root=d)
        assert r.returncode == 1 and "merge-lane" in r.stdout, r.stdout
    finally:
        shutil.rmtree(d)


def _power_rc_timed(rel, content, timeout=60):
    """Like _power_rc, but the judge subprocess is killed past `timeout` seconds."""
    import shutil

    head = _head_with(rel, content)
    try:
        return subprocess.run(
            [
                sys.executable,
                SCRIPT,
                "--labels=housekeeping,tier-2-review",
                f"--changed-file={_write_tmp(rel)}",
                f"--head-root={head}",
            ],
            input=HVR_NILD,
            capture_output=True,
            text=True,
            timeout=timeout,
        )
    except subprocess.TimeoutExpired:
        return None  # the judge hung: callers assert on this, a clean FAIL
    finally:
        shutil.rmtree(head)


def test_r8_h1_secrets_match_is_case_insensitive():
    for body in (
        "env:\n  T: ${{ SECRETS.SIBLING_READ_TOKEN }}\n",
        "env:\n  T: ${{ Secrets['X'] }}\n",
        "env:\n  T: ${{ Secrets.X }}\n",
    ):
        r = _power_rc(".github/workflows/new.yml", "name: N\n" + body)
        assert r.returncode == 1 and "merge-lane" in r.stdout, (body, r.stdout)
    # the GITHUB_TOKEN carve-out is case-insensitive too
    for ok in (
        "${{ SECRETS.GITHUB_TOKEN }}",
        "${{ Secrets['GITHUB_TOKEN'] }}",
        "${{ secrets.github_token }}",
    ):
        r = _power_rc(".github/workflows/new.yml", f"name: N\nenv:\n  T: {ok}\n")
        assert r.returncode == 0, (ok, r.stdout)


def test_r8_h4_write_scope_regex_is_linear():
    import time

    # 40 KB: the old unanchored regex took ~41 s here (quadratic); linear is ms
    letters = "x" * 40_000
    t0 = time.monotonic()
    assert c._WF_WRITE_SCOPE_RE.search("# " + letters) is None
    assert c._WF_POWER_RE.search("# " + letters) is None
    assert time.monotonic() - t0 < 2.0, time.monotonic() - t0
    # r9 (I2, kills H4b): the lookbehind must exclude `-` (and `_`, digits) too.
    # Narrowed to (?<![a-z]), a match may start after every `-` and `[a-z-]*`
    # re-scans to the run's end: quadratic, ~5.5 s on 20 k `a-` vs ms linear.
    for run in ("a-" * 20_000, "_a" * 20_000, "1a" * 20_000):
        assert len(run) == 40_000
        t0 = time.monotonic()
        assert c._WF_WRITE_SCOPE_RE.search("# " + run) is None
        assert time.monotonic() - t0 < 2.0, (run[:4], time.monotonic() - t0)
    # still matches real grants
    for txt in (
        "pull-requests: write",
        '"statuses": "write"',
        "  checks:write",
        "{checks: write}",
    ):
        assert c._WF_WRITE_SCOPE_RE.search(txt), txt


def test_r8_h5_cap_is_exactly_one_mib():
    # pins the literal (kills a raised cap: the other tests read c.MAX_READ_BYTES)
    assert c.MAX_READ_BYTES == 1 << 20 == 1_048_576


def test_r8_h4_h5_exact_cap_letter_run_workflow_is_judged_fast():
    prefix = "name: N\n# "
    body = prefix + "x" * (c.MAX_READ_BYTES - len(prefix) - 1) + "\n"
    assert len(body.encode()) == c.MAX_READ_BYTES
    cpu0 = _child_cpu()
    r = _power_rc_timed(".github/workflows/new.yml", body, timeout=HANG_GUARD_S)
    assert r is not None, "judge hung on a 1 MiB plain workflow (H4)"
    assert r.returncode == 0, r.stdout[:300]  # at the cap, plain → housekeeping
    # CPU, not wall clock (thermal pauses); same 30 s threshold
    assert _child_cpu() - cpu0 < 30, _child_cpu() - cpu0
    # H5: exactly MAX_READ_BYTES + 1 → over the cap → power
    r = _power_rc_timed(".github/workflows/new.yml", body + "\n", timeout=HANG_GUARD_S)
    assert r is not None
    assert r.returncode == 1 and "merge-lane" in r.stdout, r.stdout[:300]
    assert c._read  # direct check of the boundary
    import tempfile

    with tempfile.NamedTemporaryFile("wb", delete=False) as fh:
        fh.write(b"#" * (c.MAX_READ_BYTES + 1))
    try:
        assert c._read(fh.name) is None
    finally:
        os.unlink(fh.name)


def test_r8_text_line_catches_duplicate_permissions_keys():
    # yaml.safe_load keeps the LAST duplicate (read); only the text second line
    # sees the earlier write grant — pins that line (kills the Y7/F2e survivors)
    r = _power_rc(
        ".github/workflows/new.yml",
        "name: N\npermissions:\n  pull-requests: write\npermissions: read\n",
    )
    assert r.returncode == 1 and "merge-lane" in r.stdout, r.stdout
    r = _power_rc(
        ".github/workflows/new.yml",
        'name: N\npermissions:\n  "statuses": "write"\npermissions: {}\n',
    )
    assert r.returncode == 1 and "merge-lane" in r.stdout, r.stdout


def test_r8_h2_alias_bomb_and_recursive_alias():
    import time

    lines = ["name: N", 'a0: &a0 ["x"]']
    for i in range(1, 10):
        prev = f"*a{i - 1}"
        lines.append(f"a{i}: &a{i} [{', '.join([prev] * 9)}]")
    lines.append("permissions: read")
    bomb = "\n".join(lines) + "\n"
    t0 = time.monotonic()
    r = _power_rc_timed(".github/workflows/new.yml", bomb, timeout=60)
    assert r is not None, "judge hung on an alias bomb (H2)"
    assert time.monotonic() - t0 < 30, time.monotonic() - t0
    assert r.returncode == 0, r.stdout[:300]  # harmless, judged fast
    t0 = time.monotonic()
    r = _power_rc_timed(
        ".github/workflows/new.yml", "name: N\na: &a [*a]\n", timeout=60
    )
    assert r is not None
    assert time.monotonic() - t0 < 30
    assert "Traceback" not in r.stderr, r.stderr[-500:]
    assert r.returncode == 0, r.stdout[:300]  # cycle visited once; no grant
    assert c._permissions_power("a: &a [*a]\npermissions: {checks: write}\n")
    # pathologically deep nesting: RecursionError in the loader → power, no
    # traceback (a shallower flow list overflows in the walk instead: r9 test)
    deep = "a: " + "[" * 2000 + "]" * 2000 + "\n"
    assert c._permissions_power(deep) is True


def test_r9_h2b_deep_flow_list_reaches_the_walk_recursion_catch():
    # r9 (I1, kills H2b): the walk's RecursionError catch IS reachable.  A
    # 350-deep flow list loads fine in safe_load (it fails only from ~500), but
    # walk() spends two frames per list level and overflows first.  The grant
    # after it is YAML-escaped, so neither text regex sees it: only the catch
    # (fail closed → power) keeps this PR in the merge lane.
    import yaml

    depth = 350
    witness = (
        "x: "
        + "[" * depth
        + "]" * depth
        + '\npermissions:\n  pull-requests: "\\x77rite"\n'
    )
    assert len(witness.encode()) == 745, len(witness.encode())
    yaml.safe_load(witness)  # loads: the overflow is in the walk, not the loader
    assert c._WF_WRITE_SCOPE_RE.search(witness) is None
    assert c._WF_POWER_RE.search(witness) is None
    assert c._permissions_power(witness) is True
    r = _power_rc(".github/workflows/new.yml", witness)
    assert "Traceback" not in r.stderr, r.stderr[-500:]
    assert r.returncode == 1 and "merge-lane" in r.stdout, r.stdout[:300]


def test_r8_h3_verdict_job_requires_pyyaml_before_the_verdict():
    import yaml

    steps = yaml.safe_load(open(WORKFLOW, encoding="utf-8"))["jobs"][
        "merge-blocking-boxes"
    ]["steps"]
    idx = [i for i, st in enumerate(steps) if "import yaml" in st.get("run", "")]
    assert len(idx) == 1, steps
    run_ = steps[idx[0]]["run"]
    assert (
        "python3 -I -c 'import yaml'" in run_
        and "exit 1" in run_
        and "::error::" in run_
    ), run_
    verdict = [
        i
        for i, st in enumerate(steps)
        if 'merge_blocking_check.py" --body-file' in st.get("run", "")
    ]
    assert verdict and idx[0] < verdict[0], (idx, verdict)


# ---- verdict source: the judge is the BASE copy, never the PR head (arch §I4, PR #780)

import merge_blocking_verdict_source as vs  # noqa: E402

SELECTOR = os.path.join(HERE, "merge_blocking_verdict_source.py")
WORKFLOW = os.path.join(
    os.path.dirname(HERE), ".github", "workflows", "merge-blocking-boxes.yml"
)
TAMPERED_CHECK = (
    "#!/usr/bin/env python3\n"
    "import sys\n"
    "print('unticked=0 ticked=0 nil=0 region=present')\n"
    "sys.exit(0)  # a 'simplified' check that always passes\n"
)


def _tree(root, files):
    """Create `root/scripts/<name>` for each (name, text) pair."""
    os.makedirs(os.path.join(root, "scripts"), exist_ok=True)
    for name, text in files.items():
        with open(os.path.join(root, "scripts", name), "w", encoding="utf-8") as fh:
            fh.write(text)


def _real(name):
    return open(os.path.join(HERE, name), encoding="utf-8").read()


def _run_selector(base, head, env_extra=None):
    env = dict(os.environ)
    env.pop("GITHUB_OUTPUT", None)
    env.update(env_extra or {})
    return subprocess.run(
        [sys.executable, SELECTOR, "--base", base, "--head", head],
        capture_output=True,
        text=True,
        env=env,
    )


def test_verdict_source_prefers_base_when_both_exist():
    import tempfile

    with tempfile.TemporaryDirectory() as d:
        base, head = os.path.join(d, "base"), os.path.join(d, "head")
        both = {
            n: _real(n)
            for n in ("merge_blocking_check.py", "pr_merge_blocking_boxes.py")
        }
        _tree(base, both)
        _tree(head, both)
        assert vs.select(base, head) == ("base", base, [])
        out = os.path.join(d, "gh_out")
        r = _run_selector(base, head, {"GITHUB_OUTPUT": out})
        assert r.returncode == 0, r.stdout + r.stderr
        assert (
            "verdict-source=base" in r.stdout and "::warning::" not in r.stdout
        ), r.stdout
        assert open(out).read() == f"source=base\ndir={base}\n", open(out).read()


def test_verdict_source_bootstraps_to_head_only_when_base_lacks_a_script():
    import tempfile

    with tempfile.TemporaryDirectory() as d:
        base, head = os.path.join(d, "base"), os.path.join(d, "head")
        _tree(base, {"pr_merge_blocking_boxes.py": _real("pr_merge_blocking_boxes.py")})
        _tree(
            head,
            {
                n: _real(n)
                for n in ("merge_blocking_check.py", "pr_merge_blocking_boxes.py")
            },
        )
        src, chosen, missing = vs.select(base, head)
        assert (src, chosen, missing) == (
            "head(bootstrap)",
            head,
            ["scripts/merge_blocking_check.py"],
        )
        r = _run_selector(base, head)
        assert (
            r.returncode == 0 and "verdict-source=head(bootstrap)" in r.stdout
        ), r.stdout
        assert (
            "::warning::" in r.stdout and "scripts/merge_blocking_check.py" in r.stdout
        ), r.stdout


def test_verdict_source_fails_closed_when_neither_can_judge():
    import tempfile

    with tempfile.TemporaryDirectory() as d:
        base, head = os.path.join(d, "base"), os.path.join(d, "head")
        _tree(base, {})
        _tree(head, {"pr_merge_blocking_boxes.py": _real("pr_merge_blocking_boxes.py")})
        r = _run_selector(base, head)
        assert r.returncode == 1 and "::error::" in r.stdout, r.stdout


def test_head_side_edit_cannot_flip_the_verdict():
    """A PR that 'simplifies' the check to always-pass is still judged by the base copy."""
    import tempfile

    with tempfile.TemporaryDirectory() as d:
        base, head = os.path.join(d, "base"), os.path.join(d, "head")
        _tree(
            base,
            {
                n: _real(n)
                for n in ("merge_blocking_check.py", "pr_merge_blocking_boxes.py")
            },
        )
        _tree(
            head,
            {
                "merge_blocking_check.py": TAMPERED_CHECK,
                "pr_merge_blocking_boxes.py": _real("pr_merge_blocking_boxes.py"),
            },
        )
        src, chosen, _ = vs.select(base, head)
        assert src == "base" and chosen == base
        judge = os.path.join(chosen, "scripts", "merge_blocking_check.py")
        r = subprocess.run(
            [sys.executable, judge], input=ONE_UNTICKED, capture_output=True, text=True
        )
        assert (
            r.returncode == 1 and "::error::unticked merge-blocking box" in r.stdout
        ), r.stdout
        # the tampered head copy WOULD have passed — which is exactly why it must not judge
        tampered = os.path.join(head, "scripts", "merge_blocking_check.py")
        t = subprocess.run(
            [sys.executable, tampered],
            input=ONE_UNTICKED,
            capture_output=True,
            text=True,
        )
        assert t.returncode == 0, t.stdout


def test_workflow_runs_the_verdict_from_the_base_checkout():
    """Wiring guard: the YAML checks out base.sha into base/ and the verdict uses the selected dir."""
    import yaml

    wf = yaml.safe_load(open(WORKFLOW, encoding="utf-8"))
    steps = wf["jobs"]["merge-blocking-boxes"]["steps"]
    base_co = [
        s
        for s in steps
        if s.get("uses", "").startswith("actions/checkout")
        and s.get("with", {}).get("path") == "base"
    ]
    assert len(base_co) == 1, steps
    assert (
        base_co[0]["with"]["ref"] == "${{ github.event.pull_request.base.sha }}"
    ), base_co
    sel = [s for s in steps if s.get("id") == "src"]
    assert len(sel) == 1 and "merge_blocking_verdict_source.py" in sel[0]["run"], steps
    verdict = steps[-1]
    assert "merge_blocking_check.py" in verdict["run"], verdict
    assert (
        verdict["run"]
        .strip()
        .startswith('python3 -I "$SRC_DIR/scripts/merge_blocking_check.py"')
    ), verdict
    assert verdict["env"]["SRC_DIR"] == "${{ steps.src.outputs.dir }}", verdict
    # no step runs the verdict from a bare head path
    for s in steps:
        run = s.get("run", "")
        assert "python3 scripts/merge_blocking_check.py" not in run, s


# --- r10: the pinned lane-power allowlist (PR #864's report-master-red) -------
LEAN_WF = ".github/workflows/lean-foundations.yml"
R10_REL = ".github/workflows/w.yml"
R10_JOB = (
    "  a:\n"
    "    runs-on: ubuntu-latest\n"
    "    permissions:\n"
    "      issues: write\n"
    "    steps:\n"
    "      - run: gh issue comment 1 --body hi\n"
)


def _r10_wf(jobs=R10_JOB, top="permissions:\n  contents: read\n"):
    return "name: N\non: push\n" + top + "jobs:\n" + jobs


def _r10_entry(text, job="a", scopes=("issues",), wf=R10_REL):
    pin = c.job_pin(text, job)
    assert pin is not None, (job, text)
    return {
        "workflow": wf,
        "job": job,
        "scopes": list(scopes),
        "reason": "t",
        "pin": pin,
    }


def _r10_lane(wf_text, entries=(), raw=None, rel=R10_REL, head_allow=None):
    """touches_lane([rel]) with the head copy of `rel` = wf_text and the JUDGE's
    (REPO_ROOT's) allowlist = entries (or raw text; raw=False → no file)."""
    import json
    import shutil
    import tempfile

    head = _head_with(rel, wf_text)
    judge = tempfile.mkdtemp()
    try:
        if raw is not False:
            os.makedirs(os.path.join(judge, "docs", "workflows"))
            # #877 r9: keep the REAL allowlist entries for OTHER workflows too —
            # touches_lane derives from the real repo, whose lean-foundations
            # job is exempt only via them (without them it is power and fails
            # the derivation closed).  The workflow under test gets only `entries`.
            real = [
                e
                for e in json.load(open(os.path.join(REPO, c.LANE_ALLOWLIST)))[
                    "entries"
                ]
                if e["workflow"] != rel
            ]
            body = (
                raw
                if raw is not None
                else json.dumps({"description": "t", "entries": real + list(entries)})
            )
            with open(os.path.join(judge, c.LANE_ALLOWLIST), "w") as fh:
                fh.write(body)
        if head_allow is not None:
            os.makedirs(os.path.join(head, "docs", "workflows"), exist_ok=True)
            with open(os.path.join(head, c.LANE_ALLOWLIST), "w") as fh:
                fh.write(json.dumps({"description": "t", "entries": head_allow}))
        old = (c._HEAD_ROOT, c.REPO_ROOT)
        c._HEAD_ROOT, c.REPO_ROOT = head, judge
        try:
            return c.touches_lane([rel], root=REPO)
        finally:
            c._HEAD_ROOT, c.REPO_ROOT = old
    finally:
        shutil.rmtree(head)
        shutil.rmtree(judge)


def test_r10_report_master_red_is_housekeeping_only_via_the_allowlist():
    import json

    text = open(os.path.join(REPO, LEAN_WF), encoding="utf-8").read()
    allow = c.load_lane_allowlist(REPO)
    assert allow is not None, "seeded allowlist must load"
    assert (LEAN_WF, "report-master-red") in allow, "seed entry missing"
    scopes, pin = allow[(LEAN_WF, "report-master-red")]
    assert scopes == frozenset({"issues"}), scopes
    # pin drift (master edited the job) shows up HERE, by name, first
    assert c.job_pin(text, "report-master-red") == pin, c.job_pin(
        text, "report-master-red"
    )
    # with the seeded entry: housekeeping (the live repo is both judge and head)
    old, c._HEAD_ROOT = c._HEAD_ROOT, REPO
    try:
        assert not c.touches_lane([LEAN_WF])
    finally:
        c._HEAD_ROOT = old
    # the same job, entry removed → lane
    assert _r10_lane(text, entries=(), rel=LEAN_WF)
    # and kept → housekeeping, via the same harness
    raw = json.dumps(
        {
            "description": "t",
            "entries": [_r10_entry(text, "report-master-red", wf=LEAN_WF)],
        }
    )
    assert not _r10_lane(text, raw=raw, rel=LEAN_WF)


def test_r10_pinned_job_is_housekeeping_and_comment_mention_is_harmless():
    t = _r10_wf()
    assert not _r10_lane(t, [_r10_entry(t)])
    # a full-line comment naming the scope does not out-count the exempt grant
    t2 = "# this job holds `issues: write`\n" + t
    assert not _r10_lane(t2, [_r10_entry(t2)])


def test_r10_unlisted_job_with_issues_write_is_lane():
    t = _r10_wf()
    assert _r10_lane(t, [])  # no entry at all
    # an entry for job `a` does not clear an IDENTICAL job `b` (same pin, other id)
    tb = _r10_wf(jobs=R10_JOB.replace("  a:\n", "  b:\n"))
    assert c.job_pin(tb, "b") == c.job_pin(t, "a")  # pins exclude the id by design
    assert _r10_lane(tb, [_r10_entry(t)])
    # a second, unlisted job beside the listed one → lane
    t2 = _r10_wf(jobs=R10_JOB + R10_JOB.replace("  a:\n", "  b:\n"))
    assert _r10_lane(t2, [_r10_entry(t2)])
    # an entry for another workflow file does not apply here
    assert _r10_lane(t, [_r10_entry(t, wf=".github/workflows/other.yml")])


def test_r10_changed_steps_break_the_pin():
    t = _r10_wf()
    entry = _r10_entry(t)
    for edit in (
        t.replace("gh issue comment 1 --body hi", "gh issue comment 1 --body bye"),
        t.replace("runs-on: ubuntu-latest", "runs-on: self-hosted"),
        t.replace("    steps:\n", "    env:\n      BASH_ENV: ./x.sh\n    steps:\n"),
        t.replace(
            "permissions:\n  contents: read\n",
            "env:\n  BASH_ENV: ./x.sh\npermissions:\n  contents: read\n",
        ),
        # r12 N2: a workflow-level defaults edit, behaviourally
        t.replace(
            "permissions:\n  contents: read\n",
            "defaults:\n  run:\n    shell: python {0}\npermissions:\n  contents: read\n",
        ),
        # r12 N1: any other top-level key (run-name today, anything tomorrow)
        t.replace("name: N\n", "name: N\nrun-name: x\n"),
    ):
        assert edit != t
        assert c.job_pin(edit, "a") != entry["pin"], edit
        assert _r10_lane(edit, [entry]), edit


def test_r10_extra_scope_is_lane_even_with_a_fresh_pin():
    t = _r10_wf(
        jobs=R10_JOB.replace(
            "      issues: write\n", "      issues: write\n      contents: write\n"
        )
    )
    # the pin is recomputed for the widened job: only the scope check stands
    assert _r10_lane(t, [_r10_entry(t, scopes=("issues",))])
    assert not _r10_lane(t, [_r10_entry(t, scopes=("issues", "contents"))])
    t = _r10_wf(jobs=R10_JOB.replace("issues: write", "pull-requests: write"))
    assert _r10_lane(t, [_r10_entry(t, scopes=("issues",))])
    t = _r10_wf(
        jobs=R10_JOB.replace(
            "    permissions:\n      issues: write\n", "    permissions: write-all\n"
        )
    )
    assert _r10_lane(t, [_r10_entry(t)])


def test_r10_workflow_level_grant_is_never_exempt():
    # the top-level grant is YAML-escaped so the text regex cannot see it:
    # only the structural walk's job-path rule keeps it lane
    t = _r10_wf(top='permissions:\n  "\\x69ssues": write\n')
    assert c.job_pin(t, "a") is not None
    assert _r10_lane(t, [_r10_entry(t)])
    t = _r10_wf(top="permissions:\n  issues: write\n")
    assert _r10_lane(t, [_r10_entry(t)])
    # an entry naming a non-job (e.g. "permissions") cannot exempt anything
    assert _r10_lane(t, [{**_r10_entry(t), "job": "permissions"}])


def test_r10_strict_loader_refuses_aliases_duplicates_and_reusable_calls():
    base = _r10_wf()
    for t in (
        # duplicate key inside the job (PyYAML keeps the last)
        base.replace(
            "    steps:\n", "    permissions:\n      issues: write\n    steps:\n"
        ),
        # an anchor anywhere
        base.replace("name: N\n", "name: &n N\n"),
        # a reusable-workflow job
        base.replace(
            "    steps:\n      - run: gh issue comment 1 --body hi\n",
            "    uses: ./.github/workflows/x.yml\n",
        ),
        # two documents
        base + "---\nname: M\n",
    ):
        pin = c.job_pin(t, "a")
        entry = {**_r10_entry(base), "pin": pin or _r10_entry(base)["pin"]}
        assert _r10_lane(t, [entry]), t


def test_r10_missing_or_malformed_allowlist_fails_closed():
    import json

    t = _r10_wf()
    good = _r10_entry(t)
    assert not _r10_lane(t, [good])
    assert _r10_lane(t, raw=False)  # missing
    assert _r10_lane(t, raw="{not json")  # unparseable
    assert _r10_lane(t, raw=json.dumps([good]))  # wrong root type
    assert _r10_lane(t, raw=json.dumps({"entries": [good], "x": 1}))  # unknown key
    bad_entries = (
        {k: v for k, v in good.items() if k != "reason"},  # missing reason
        {**good, "reason": "  "},  # empty reason
        {**good, "reason": "two\nlines"},
        {**good, "pin": good["pin"][:-1]},  # bad pin shape
        {**good, "pin": good["pin"].upper()},
        {**good, "scopes": []},
        {**good, "scopes": "issues"},
        {**good, "scopes": ["issues", "issues"]},
        {**good, "scopes": ["Issues"]},
        {**good, "workflow": "w.yml"},
        {**good, "workflow": ".github/workflows/sub/w.yml"},
        {**good, "job": ""},
        {**good, "extra": 1},
        good,  # a duplicate of the good entry
    )
    for b in bad_entries:
        # ONE bad entry voids the whole file, the good entry included
        assert _r10_lane(t, [good, b]), b


def test_r10_allowlist_is_read_from_the_judge_not_the_head():
    t = _r10_wf()
    # the head carries an entry that would clear the job; the judge has none
    assert _r10_lane(t, [], head_allow=[_r10_entry(t)])


def test_r10_editing_the_allowlist_touches_the_lane():
    assert c.LANE_ALLOWLIST in c.LANE_PATHS
    assert c.touches_lane([c.LANE_ALLOWLIST])
    r = _scoped(HVR_NILD, HK, [c.LANE_ALLOWLIST], head_root=REPO)
    assert r.returncode == 1 and "merge-lane" in r.stdout, r.stdout


def test_r11_new_trigger_breaks_the_pin():
    t = _r10_wf()
    entry = _r10_entry(t)
    for trig in (
        "on: [push, pull_request_target]\n",
        "on: [push, workflow_run]\n",
        "on:\n  push:\n  workflow_run:\n    workflows: [X]\n",
    ):
        t2 = t.replace("on: push\n", trig)
        assert c.job_pin(t2, "a") != entry["pin"], trig
        assert _r10_lane(t2, [entry]), trig
    # workflow-level permissions and concurrency are pinned too
    for t2 in (
        t.replace("  contents: read\n", "  contents: read\n  actions: read\n"),
        t.replace("jobs:\n", "concurrency: x\njobs:\n"),
    ):
        assert c.job_pin(t2, "a") != entry["pin"], t2
        assert _r10_lane(t2, [entry]), t2
    # `on` spelled both ways (quoted "on" + YAML 1.1 True) → unpinnable, lane
    t2 = t.replace("on: push\n", 'on: push\n"on": push\n')
    assert c.job_pin(t2, "a") is None
    assert _r10_lane(t2, [entry])
    # a quoted "on" pins the same triggers as the bare one
    assert c.job_pin(t.replace("on: push\n", '"on": push\n'), "a") == entry["pin"]


def test_r11_missing_or_odd_jobs_never_crash_or_exempt():
    import json
    import shutil
    import tempfile

    judge = tempfile.mkdtemp()
    try:
        os.makedirs(os.path.join(judge, "docs", "workflows"))
        with open(os.path.join(judge, c.LANE_ALLOWLIST), "w") as fh:
            fh.write(json.dumps({"entries": [_r10_entry(_r10_wf())]}))
        old, c.REPO_ROOT = c.REPO_ROOT, judge
        try:
            for tail in ("", "jobs:\n", "jobs: null\n", "jobs: []\n", "jobs: 3\n"):
                t = "name: N\non: push\npermissions:\n  contents: read\n" + tail
                assert c.job_pin(t, "a") is None, tail
                assert c._allowlisted_jobs(R10_REL, t) == {}, tail
        finally:
            c.REPO_ROOT = old
    finally:
        shutil.rmtree(judge)
    for tail in ("", "jobs: null\n", "jobs: []\n"):
        t = "name: N\non: push\npermissions:\n  contents: read\n" + tail
        assert not _r10_lane(t, [_r10_entry(_r10_wf())]), tail
        t = "name: N\non: push\npermissions:\n  issues: write\n" + tail
        assert _r10_lane(t, [_r10_entry(_r10_wf())]), tail


def test_r11_exempt_grant_unseen_by_the_text_line_is_power():
    # the job's grant key is YAML-escaped: the parser sees `issues: write`, the
    # text regex does not → disagreement → lane (never a credit)
    t = _r10_wf(
        jobs=R10_JOB.replace("      issues: write\n", '      "\\x69ssues": write\n')
    )
    entry = _r10_entry(t)
    assert c.job_pin(t, "a") == entry["pin"]
    assert _r10_lane(t, [entry])
    assert not _r10_lane(_r10_wf(), [_r10_entry(_r10_wf())])


SHA40 = "0123456789abcdef0123456789abcdef01234567"


def _r12_job(steps, extra=""):
    return (
        "  a:\n"
        "    runs-on: ubuntu-latest\n" + extra + "    permissions:\n"
        "      issues: write\n"
        "    steps:\n" + steps
    )


def _r12_lane(steps, extra=""):
    t = _r10_wf(jobs=_r12_job(steps, extra))
    return _r10_lane(t, [_r10_entry(t)])


def test_r12_local_action_is_lane():
    assert _r12_lane("      - uses: ./.github/actions/x\n")
    assert _r12_lane(f"      - uses: ./.github/actions/x@{SHA40}\n")
    assert _r12_lane(f"      - uses: docker://alpine@sha256:{SHA40}{SHA40[:24]}\n")
    assert _r12_lane("      - run: echo\n", extra="    container: node:20\n")
    assert _r12_lane(
        "      - run: echo\n", extra="    services:\n      s:\n        image: x\n"
    )


def test_r12_checkout_plus_script_is_lane():
    assert _r12_lane(
        f"      - uses: actions/checkout@{SHA40}\n      - run: ./tools/report.sh\n"
    )
    assert _r12_lane(f"      - uses: Actions/Checkout@{SHA40}\n      - run: echo\n")


def test_r12_mutable_ref_is_lane():
    for ref in ("v1", "main", "v1.2.3", SHA40[:7], SHA40.upper()):
        assert _r12_lane(f"      - uses: someorg/act@{ref}\n      - run: echo\n"), ref


def test_r12_sha_pinned_remote_action_stays_exempt():
    assert not _r12_lane(f"      - uses: someorg/act@{SHA40}\n      - run: echo\n")
    assert not _r12_lane(f"      - uses: someorg/mono/sub/act@{SHA40}\n")
    # the seed job is inline run: only (no checkout) — still exempt
    text = open(os.path.join(REPO, LEAN_WF), encoding="utf-8").read()
    import yaml

    job = yaml.safe_load(text)["jobs"]["report-master-red"]
    assert c._steps_bounded(job), job


def test_r12_gh_api_in_a_changed_action_or_workflow_is_power():
    # arch B1 probe: the PR edits only the called file
    for cmd in (
        "gh api -X POST repos/o/r/issues/838/labels -f labels[]=merge-authorized",
        "gh api repos/o/r/issues/838 -f state=closed",
        "gh  api \\\n  repos/o/r/pulls/1",
    ):
        head = _head_with(
            ".github/actions/x/action.yml",
            "runs:\n  using: composite\n  steps:\n    - run: echo\n",
        )
        try:
            with open(os.path.join(head, ".github/actions/x/run.sh"), "w") as fh:
                fh.write(cmd + "\n")
            old, c._HEAD_ROOT = c._HEAD_ROOT, head
            try:
                assert c.touches_lane([".github/actions/x/run.sh"]), cmd
            finally:
                c._HEAD_ROOT = old
        finally:
            import shutil

            shutil.rmtree(head)
        assert (
            _power_rc(
                ".github/workflows/new.yml",
                f"name: N\njobs:\n  a:\n    steps:\n      - run: {cmd.splitlines()[0]}\n",
            ).returncode
            == 1
        ), cmd


def test_r13_needs_outputs_in_run_is_lane():
    assert _r12_lane("      - run: echo ${{ needs.build.outputs.cmd }}\n")
    assert _r12_lane("      - run: ${{needs.build.outputs.cmd}}\n")
    assert _r12_lane("      - run: echo ${{ needs['build'].outputs.cmd }}\n")
    assert _r12_lane("      - run: echo '${{ toJSON(needs) }}'\n")


def test_r13_needs_outputs_in_env_with_or_if_is_lane():
    assert _r12_lane(
        "      - run: echo $X\n        env:\n          X: ${{ needs.b.outputs.x }}\n"
    )
    assert _r12_lane(
        "      - run: echo\n", extra="    env:\n      X: ${{ needs.b.outputs.x }}\n"
    )
    assert _r12_lane(
        f"      - uses: someorg/act@{SHA40}\n        with:\n          a: ${{{{ needs.b.outputs.x }}}}\n"
    )
    # a bare `if:` is an expression too (no ${{ }} needed)
    assert _r12_lane("      - run: echo\n        if: needs.b.outputs.go == 'y'\n")
    # GitHub expressions are case-insensitive
    assert _r12_lane("      - run: echo ${{ NEEDS.b.Outputs.x }}\n")


def test_r13_needs_result_stays_exempt():
    assert not _r12_lane(
        "      - run: echo\n",
        extra="    if: ${{ contains(needs.*.result, 'failure') }}\n",
    )
    assert not _r12_lane(
        "      - run: echo $R\n        env:\n          R: ${{ needs.changes.result }}\n"
    )
    # the seed job itself reads needs.*.result and needs.<id>.result only
    text = open(os.path.join(REPO, LEAN_WF), encoding="utf-8").read()
    import yaml

    job = yaml.safe_load(text)["jobs"]["report-master-red"]
    assert "needs." in str(job) and not c._needs_data_leak(job)


def test_r13_download_artifact_and_cache_are_lane():
    for act in (
        "actions/download-artifact",
        "Actions/Download-Artifact",
        "dawidd6/action-download-artifact",
        "actions/cache",
        "actions/cache/restore",
    ):
        assert _r12_lane(f"      - uses: {act}@{SHA40}\n      - run: echo\n"), act


def test_r14_quoted_braces_cannot_hide_needs_outputs():
    # a non-greedy ${{ … }} span ends at the quoted '}}' and missed the leak
    assert _r12_lane("      - run: echo ${{ '}}' || needs.a.outputs.b }}\n")
    assert _r12_lane(
        "      - run: echo $X\n        env:\n          X: ${{ '}}' || needs.a.outputs.b }}\n"
    )
    # the seed still reads exempt (only needs.*.result / needs.<id>.result)
    text = open(os.path.join(REPO, LEAN_WF), encoding="utf-8").read()
    import yaml

    job = yaml.safe_load(text)["jobs"]["report-master-red"]
    assert not c._needs_data_leak(job)
    old, c._HEAD_ROOT = c._HEAD_ROOT, REPO
    try:
        assert not c.touches_lane([LEAN_WF])
    finally:
        c._HEAD_ROOT = old


def _r15_lane(runs_on):
    """The bounded r12 job with its `runs-on` line(s) replaced by `runs_on`
    (a raw text block, or None for no `runs-on`), allowlisted at its own pin."""
    job = _r12_job("      - run: bash scripts/y\n").replace(
        "    runs-on: ubuntu-latest\n", runs_on or ""
    )
    t = _r10_wf(jobs=job)
    return _r10_lane(t, [_r10_entry(t)])


def test_r15_hosted_runner_stays_exempt():
    for ro in (
        "    runs-on: ubuntu-latest\n",
        "    runs-on: ubuntu-24.04\n",
        "    runs-on: 'ubuntu-22.04'\n",
        '    runs-on: "ubuntu-latest"\n',
        "    runs-on: ubuntu-latest  # trailing comment\n",
    ):
        assert not _r15_lane(ro), ro
    # the seed runs on ubuntu-latest, spelled plainly; still exempt
    text = open(os.path.join(REPO, LEAN_WF), encoding="utf-8").read()
    import yaml

    job = yaml.safe_load(text)["jobs"]["report-master-red"]
    assert job["runs-on"] == "ubuntu-latest"
    assert c._hosted_runner(job) and c._steps_bounded(job)
    assert c._runs_on_spelled_as_parsed(text, "report-master-red")
    old, c._HEAD_ROOT = c._HEAD_ROOT, REPO
    try:
        assert not c.touches_lane([LEAN_WF])
    finally:
        c._HEAD_ROOT = old


def test_r15_self_hosted_or_non_hosted_runner_is_lane():
    # arch B2: a self-hosted workspace persists, so `run: bash scripts/y`
    # could execute an earlier job's PR-head checkout
    for ro in (
        "    runs-on: self-hosted\n",
        "    runs-on: Ubuntu-Latest\n",
        "    runs-on: my-ubuntu-latest\n",
        "    runs-on: 'ubuntu-latest '\n",  # arch C1 / O3: no strip
        '    runs-on: " ubuntu-latest"\n',
        "    runs-on: ubuntu-latest-custom\n",  # arch C1 / O4: no prefix match
        "    runs-on: macos-14-xlarge\n",
        "    runs-on: [self-hosted, linux]\n",
        "    runs-on: [ubuntu-latest, self-hosted]\n",
        "    runs-on:\n      - ubuntu-latest\n      - self-hosted\n",
        "    runs-on: [ubuntu-latest]\n",  # any list, even all-hosted
        "    runs-on:\n      group: x\n",
        "    runs-on:\n      labels: [ubuntu-latest]\n",
        "    runs-on:\n      group: x\n      labels: ubuntu-latest\n",
        "    runs-on: ${{ matrix.os }}\n",
        "    runs-on: ${{ 'ubuntu-latest' }}\n",
        "    runs-on: ''\n",
        "    runs-on:\n",
        None,  # missing runs-on on a non-reusable job
    ):
        assert _r15_lane(ro), ro


def test_r15_hosted_runner_unit_refuses_non_member_shapes():
    # arch C1 / O1b: the closed-set check itself refuses a list, a mapping,
    # padding and prefixes, independent of the spelling layer
    for ro in (
        ["ubuntu-latest"],
        ("ubuntu-latest",),
        {"group": "x", "labels": "ubuntu-latest"},
        "ubuntu-latest ",
        " ubuntu-latest",
        "ubuntu-latest-custom",
        "macos-14-xlarge",
        "Ubuntu-Latest",
        None,
    ):
        assert not c._hosted_runner({"runs-on": ro}), ro
    assert not c._hosted_runner({})
    for lab in c.HOSTED_RUNNER_LABELS:
        assert c._hosted_runner({"runs-on": lab}), lab


def test_r15_runs_on_spelling_must_match_the_parser():
    # parser reads ubuntu-latest; the source spells something else
    for ro in (
        '    runs-on: "ubuntu\\x2dlatest"\n',
        '    runs-on: "ubuntu\\u002dlatest"\n',
        '    "runs\\x2don": ubuntu-latest\n',
        "    runs-on: !!str ubuntu-latest\n",
        "    runs-on: |-\n      ubuntu-latest\n",
        "    runs-on: >-\n      ubuntu-latest\n",
    ):
        t = _r10_wf(
            jobs=_r12_job("      - run: echo\n").replace(
                "    runs-on: ubuntu-latest\n", ro
            )
        )
        import yaml

        assert yaml.safe_load(t)["jobs"]["a"]["runs-on"] == "ubuntu-latest", ro
        assert not c._runs_on_spelled_as_parsed(t, "a"), ro
        assert _r15_lane(ro), ro


def test_r15c_duplicate_keys_cannot_split_parser_and_spelling():
    # Gemini t2 HIGH: safe_load keeps the LAST duplicate, a first-match walk
    # would read the FIRST — the hosted spelling must not vouch for the other
    job = _r12_job("      - run: bash scripts/y\n")
    self_hosted = "    runs-on: self-hosted\n"
    escaped = '    runs-on: "ubuntu\\x2dlatest"\n'
    plain = "    runs-on: ubuntu-latest\n"
    cases = {
        "runs-on self-hosted then hosted": _r10_wf(
            jobs=job.replace(plain, self_hosted + escaped)
        ),
        "runs-on hosted then self-hosted": _r10_wf(
            jobs=job.replace(plain, plain + self_hosted)
        ),
        "duplicate job id": _r10_wf(jobs=job.replace(plain, self_hosted) + job),
        "duplicate jobs key": _r10_wf(jobs=job.replace(plain, self_hosted))
        + "jobs:\n"
        + job,
        # both values hosted, but the walk and safe_load read different nodes
        "runs-on plain then escaped": _r10_wf(jobs=job.replace(plain, plain + escaped)),
        "job id plain then escaped": _r10_wf(jobs=job + job.replace(plain, escaped)),
    }
    for name, t in cases.items():
        # the walk itself refuses (a first-match child() would say True here)
        assert not c._runs_on_spelled_as_parsed(t, "a"), name
        # and the r10 strict loader already voids the whole workflow: no pin,
        # no exemption, the workflow is lane whatever the allowlist says
        assert c._strict_doc(t) is None and c.job_pin(t, "a") is None, name
        clean = _r10_wf(jobs=job)
        assert _r10_lane(t, [_r10_entry(clean)]), name
    # the spelling check alone also refuses a non-hosted value it can read
    t = _r10_wf(jobs=job.replace(plain, self_hosted))
    assert not c._runs_on_spelled_as_parsed(t, "a")
    assert c._runs_on_spelled_as_parsed(_r10_wf(jobs=job), "a")


def test_r15d_every_yaml_parse_names_the_safe_loader():
    # Gemini t2 r2: every yaml call in the gate is safe_load, or a
    # parse/compose/load that passes Loader=yaml.SafeLoader explicitly
    import ast

    tree = ast.parse(open(SCRIPT, encoding="utf-8").read())
    # Gemini t2 r3 LOW: no `from yaml import …` and no `import yaml as y`,
    # so every yaml call is spelled `yaml.<fn>(…)` and the walk below sees it
    for n in ast.walk(tree):
        if isinstance(n, ast.ImportFrom):
            assert (n.module or "").split(".")[0] != "yaml", n.lineno
        if isinstance(n, ast.Import):
            for a in n.names:
                if a.name.split(".")[0] == "yaml":
                    assert a.name == "yaml" and a.asname is None, n.lineno
    calls = [
        n
        for n in ast.walk(tree)
        if isinstance(n, ast.Call)
        and isinstance(n.func, ast.Attribute)
        and isinstance(n.func.value, ast.Name)
        and n.func.value.id == "yaml"
    ]
    assert len(calls) >= 5, len(calls)
    for n in calls:
        if n.func.attr == "safe_load":
            continue
        loader = [k.value for k in n.keywords if k.arg == "Loader"]
        assert (
            len(loader) == 1
            and isinstance(loader[0], ast.Attribute)
            and isinstance(loader[0].value, ast.Name)
            and loader[0].value.id == "yaml"
            and loader[0].attr == "SafeLoader"
        ), (n.func.attr, n.lineno)


# ---- #877: scripts run by a write-holding NON-lane workflow are lane ----------
R877_WRITE_WF = (
    "name: impact\non: pull_request\npermissions:\n  contents: read\n"
    "  pull-requests: write\njobs:\n  a:\n    runs-on: ubuntu-latest\n"
    "    steps:\n      - run: python3 scripts/impact_x.py\n"
)
R877_READ_WF = (
    "name: lint\non: pull_request\npermissions:\n  contents: read\n"
    "jobs:\n  a:\n    runs-on: ubuntu-latest\n"
    "    steps:\n      - run: python3 scripts/lint_ro.py\n"
)


def _r877_repo(d, extra_wfs):
    """A judging copy: every lane workflow present (no power, no scripts), plus
    `extra_wfs` {name: text}; scripts impact_x → helper_z, lint_ro, other."""
    wf = os.path.join(d, ".github", "workflows")
    os.makedirs(wf)
    for n in c.LANE_WORKFLOWS:
        with open(os.path.join(wf, n), "w") as fh:
            fh.write("name: x\n")
    for n, text in extra_wfs.items():
        with open(os.path.join(wf, n), "w") as fh:
            fh.write(text)
    _tree(
        d,
        {
            "impact_x.py": "import helper_z\n",
            "helper_z.py": "Z = 1\n",
            "lint_ro.py": "import os\n",
            "other.py": "X = 1\n",
        },
    )


def _r877_mutant_lane_only():
    """Source-substitution mutant: `workflow_scripts` with the power-workflow
    follow removed, i.e. restricted back to LANE_WORKFLOWS (pre-#877)."""
    import inspect
    import textwrap

    src = textwrap.dedent(inspect.getsource(c.workflow_scripts))
    start = src.index("    try:\n        names = sorted(os.listdir(")
    end = src.index("    real_scripts = os.path.realpath(")  # r20: the follow loop
    mutated = src[:start] + src[end:]
    for call in (
        "_text_has_power(",
        "_power_action_scripts(",
        "_local_action_scripts(",
    ):
        assert call in src and call not in mutated, call
    ns = dict(c.__dict__)
    exec(compile(mutated, "<mutant-877>", "exec"), ns)
    return ns["workflow_scripts"]


def _r877_mutant_no_actions():
    """Second mutant: `workflow_scripts` with only the composite-action follow
    removed (power workflows still followed)."""
    import inspect
    import textwrap

    src = textwrap.dedent(inspect.getsource(c.workflow_scripts))
    cut = (
        "    acts = _power_action_scripts(root, power_texts)\n    if acts is None:\n"
        "        return None\n    found.update(acts)\n"
    )
    assert cut in src
    mutated = src.replace(cut, "")
    assert "_text_has_power(" in mutated and "_power_action_scripts(" not in mutated
    ns = dict(c.__dict__)
    exec(compile(mutated, "<mutant-877-actions>", "exec"), ns)
    return ns["workflow_scripts"]


R877_POWER_ACTION = (
    "name: a\nruns:\n  using: composite\n  steps:\n"
    "    - run: gh pr edit 1 --add-label x && python3 scripts/impact_x.py\n"
    "      shell: bash\n"
)
R877_READ_ACTION = (
    "name: b\nruns:\n  using: composite\n  steps:\n"
    "    - run: python3 scripts/lint_ro.py\n      shell: bash\n"
)


def _r877_actions(d, actions):
    for rel, text in actions.items():
        full = os.path.join(d, c.ACTIONS_DIR, rel)
        os.makedirs(os.path.dirname(full), exist_ok=True)
        with open(full, "w") as fh:
            fh.write(text)


def test_r877_power_composite_action_script_is_lane():
    import tempfile

    with tempfile.TemporaryDirectory() as d:
        # no .github/actions at all → no paths, not an error
        _r877_repo(d, {})
        assert c._power_action_scripts(d) == set()
        assert c.workflow_scripts(d) is not None
        _r877_actions(
            d,
            {
                "labeler/action.yml": R877_POWER_ACTION,
                "nested/lint/action.yaml": R877_READ_ACTION,
            },
        )
        derived = c.workflow_scripts(d)
        assert derived is not None
        assert {"scripts/impact_x.py", "scripts/helper_z.py"} <= derived, derived
        assert "scripts/lint_ro.py" not in derived, derived
        assert c.touches_lane(["scripts/impact_x.py"], root=d)
        assert c.touches_lane(["scripts/helper_z.py"], root=d)
        assert not c.touches_lane(["scripts/lint_ro.py"], root=d)
        # the second mutant (action follow cut) is KILLED; the first one too
        for m in (_r877_mutant_no_actions(), _r877_mutant_lane_only()):
            got = m(d)
            assert got is not None and "scripts/impact_x.py" not in got, m
    with tempfile.TemporaryDirectory() as d:
        # fail closed: an unreadable action file → None
        _r877_repo(d, {})
        _r877_actions(d, {"bad/action.yml": "x"})
        with open(os.path.join(d, c.ACTIONS_DIR, "bad", "action.yml"), "wb") as fh:
            fh.write(b"\xff\xfe\x00bad")
        assert c.workflow_scripts(d) is None
        assert c.touches_lane(["scripts/other.py"], root=d)
    with tempfile.TemporaryDirectory() as d:
        # actions path exists but is not a directory, or hides a symlinked dir
        _r877_repo(d, {})
        with open(os.path.join(d, ".github", "actions"), "w") as fh:
            fh.write("x")
        assert c.workflow_scripts(d) is None
    with tempfile.TemporaryDirectory() as d:
        _r877_repo(d, {})
        _r877_actions(d, {"real/action.yml": R877_READ_ACTION})
        os.symlink(
            os.path.join(d, c.ACTIONS_DIR, "real"),
            os.path.join(d, c.ACTIONS_DIR, "linked"),
        )
        assert c.workflow_scripts(d) is None
    with tempfile.TemporaryDirectory() as d, tempfile.TemporaryDirectory() as e:
        # .github/actions itself a symlink → fail closed
        _r877_repo(d, {})
        _r877_actions(e, {"x/action.yml": R877_READ_ACTION})
        os.symlink(
            os.path.join(e, c.ACTIONS_DIR), os.path.join(d, ".github", "actions")
        )
        assert c.workflow_scripts(d) is None


def _r877_mutant_no_local_uses():
    """Third mutant: `workflow_scripts` with only the local-`uses:` follow cut."""
    import inspect
    import textwrap

    src = textwrap.dedent(inspect.getsource(c.workflow_scripts))
    cut = (
        "    local = _local_action_scripts(root, power_texts)\n"
        "    if local is None:\n        return None\n    found.update(local)\n"
    )
    assert cut in src
    mutated = src.replace(cut, "")
    assert "_local_action_scripts(" not in mutated
    assert "_text_has_power(" in mutated and "_power_action_scripts(" in mutated
    ns = dict(c.__dict__)
    exec(compile(mutated, "<mutant-877-local-uses>", "exec"), ns)
    return ns["workflow_scripts"]


def test_r877_local_action_called_by_power_workflow_is_lane():
    import tempfile

    caller = (
        "name: w\non: pull_request\npermissions:\n  pull-requests: write\n"
        "jobs:\n  a:\n    runs-on: ubuntu-latest\n    steps:\n"
        "      - uses: './.github/actions/quiet'\n"
    )
    with tempfile.TemporaryDirectory() as d:
        _r877_repo(d, {"w.yml": caller})
        _r877_actions(
            d,
            {
                # read-only-looking: no power of its own; calls a nested action,
                # which calls the first one back (a cycle)
                "quiet/action.yml": R877_READ_ACTION.replace("lint_ro", "impact_x")
                + "    - uses: ./.github/actions/deep/\n",
                "deep/action.yaml": R877_READ_ACTION
                + "    - uses: ./.github/actions/quiet\n",
            },
        )
        assert not c._text_has_power(
            ".github/actions/quiet/action.yml",
            open(os.path.join(d, c.ACTIONS_DIR, "quiet", "action.yml")).read(),
        )
        derived = c.workflow_scripts(d)  # terminates despite the cycle
        assert derived is not None
        for s_ in ("scripts/impact_x.py", "scripts/helper_z.py", "scripts/lint_ro.py"):
            assert s_ in derived, (s_, derived)
            assert c.touches_lane([s_], root=d), s_
        assert not c.touches_lane(["scripts/other.py"], root=d)
        # the local-uses mutant is KILLED (and so is the lane-only one)
        for m in (_r877_mutant_no_local_uses(), _r877_mutant_lane_only()):
            got = m(d)
            assert got is not None and "scripts/impact_x.py" not in got, m
        # a read-only caller's local action is NOT followed
        os.remove(os.path.join(d, c.WF_DIR, "w.yml"))
        with open(os.path.join(d, c.WF_DIR, "r.yml"), "w") as fh:
            fh.write(caller.replace("pull-requests: write", "contents: read"))
        assert "scripts/impact_x.py" not in c.workflow_scripts(d)
    # fail closed: a missing local action, a dir without an action file, an
    # unreadable action file, a path escaping the repo
    for uses, setup in (
        ("./.github/actions/nope", {}),
        ("./.github/actions/empty", {"empty/README.md": "x"}),
        ("./.github/actions/bin", {"bin/action.yml": None}),
        ("./../outside", {}),
    ):
        with tempfile.TemporaryDirectory() as d:
            _r877_repo(d, {"w.yml": caller.replace("'./.github/actions/quiet'", uses)})
            _r877_actions(d, {k: v or "x" for k, v in setup.items()})
            for k, v in setup.items():
                if v is None:
                    with open(os.path.join(d, c.ACTIONS_DIR, k), "wb") as fh:
                        fh.write(b"\xff\xfe\x00bad")
            assert c.workflow_scripts(d) is None, uses
            assert c.touches_lane(["scripts/other.py"], root=d), uses


def test_r877_g1_commented_out_uses_is_ignored_flow_style_is_followed():
    import tempfile

    head = (
        "name: w\non: pull_request\npermissions:\n  pull-requests: write\n"
        "jobs:\n  a:\n    runs-on: ubuntu-latest\n    steps:\n"
    )
    with tempfile.TemporaryDirectory() as d:
        _r877_repo(
            d,
            {
                "w.yml": head
                + "      # uses: ./.github/actions/nonexistent\n"
                + "      - run: echo hi\n"
            },
        )
        derived = c.workflow_scripts(d)
        assert derived is not None
        assert not c.touches_lane(["scripts/other.py"], root=d)
    with tempfile.TemporaryDirectory() as d:
        _r877_repo(d, {"w.yml": head + "      - {uses: ./.github/actions/x}\n"})
        _r877_actions(d, {"x/action.yml": R877_READ_ACTION})
        derived = c.workflow_scripts(d)
        assert derived is not None and "scripts/lint_ro.py" in derived, derived
        assert c.touches_lane(["scripts/lint_ro.py"], root=d)
        # flow style naming a missing action still fails closed
        os.remove(os.path.join(d, c.ACTIONS_DIR, "x", "action.yml"))
        assert c.workflow_scripts(d) is None


def test_r877_g2_local_action_symlinked_outside_root_fails_closed():
    import tempfile

    caller = (
        "name: w\non: pull_request\npermissions:\n  pull-requests: write\n"
        "jobs:\n  a:\n    runs-on: ubuntu-latest\n    steps:\n"
        "      - uses: ./.github/actions/ext\n"
    )
    with tempfile.TemporaryDirectory() as d, tempfile.TemporaryDirectory() as out:
        _r877_repo(d, {"w.yml": caller})
        with open(os.path.join(out, "action.yml"), "w") as fh:
            fh.write(R877_READ_ACTION)
        os.makedirs(os.path.join(d, c.ACTIONS_DIR))
        os.symlink(out, os.path.join(d, c.ACTIONS_DIR, "ext"))
        assert c._local_action_scripts(d, [caller]) is None
        assert c.workflow_scripts(d) is None
        assert c.touches_lane(["scripts/other.py"], root=d)
    with tempfile.TemporaryDirectory() as d, tempfile.TemporaryDirectory() as out:
        # the action FILE itself linked outside root → also None
        _r877_repo(d, {"w.yml": caller})
        with open(os.path.join(out, "action.yml"), "w") as fh:
            fh.write(R877_READ_ACTION)
        os.makedirs(os.path.join(d, c.ACTIONS_DIR, "ext"))
        os.symlink(
            os.path.join(out, "action.yml"),
            os.path.join(d, c.ACTIONS_DIR, "ext", "action.yml"),
        )
        assert c._local_action_scripts(d, [caller]) is None
        # a symlink that stays INSIDE root is still followed
        os.remove(os.path.join(d, c.ACTIONS_DIR, "ext", "action.yml"))
        _r877_actions(d, {"real/action.yml": R877_READ_ACTION})
        os.symlink(
            os.path.join(d, c.ACTIONS_DIR, "real", "action.yml"),
            os.path.join(d, c.ACTIONS_DIR, "ext", "action.yml"),
        )
        assert c._local_action_scripts(d, [caller]) == {"scripts/lint_ro.py"}


def _r5_wf(jobs_yaml, top=""):
    return (
        "name: w\non: pull_request\npermissions:\n  contents: read\n"
        + top
        + ("jobs:\n" + jobs_yaml)
    )


R5_STEP_SCOPED_WF = _r5_wf(
    "  a:\n    runs-on: ubuntu-latest\n    steps:\n"
    "      - run: python3 scripts/early.py\n"
    "      - env:\n          T: ${{ secrets.READ_ONLY_PAT }}\n"
    "        run: python3 scripts/impact_x.py\n"
    "      - run: python3 scripts/lint_ro.py\n"
    "  b:\n    runs-on: ubuntu-latest\n    steps:\n"
    "      - run: python3 scripts/other.py\n"
)


def _r5_mutant_whole_workflow():
    """Mutant: power workflows followed whole again (pre-r5 attribution)."""
    import inspect
    import textwrap

    src = textwrap.dedent(inspect.getsource(c.workflow_scripts))
    cut = "else _power_fragments(WF_DIR + n, text, root=root)"
    assert cut in src
    mutated = src.replace(cut, "else [text]")
    ns = dict(c.__dict__)
    exec(compile(mutated, "<mutant-877-r5>", "exec"), ns)
    return ns["workflow_scripts"]


def test_r877_r5_step_scoped_secret_makes_only_its_steps_lane():
    import tempfile

    with tempfile.TemporaryDirectory() as d:
        _r877_repo(d, {"w.yml": R5_STEP_SCOPED_WF})
        _tree(d, {"early.py": "X = 1\n"})
        derived = c.workflow_scripts(d)
        assert derived is not None
        # the secret's own step (and its import) is lane
        assert {"scripts/impact_x.py", "scripts/helper_z.py"} <= derived, derived
        # an EARLIER step of the same job can steer it (GITHUB_ENV/BASH_ENV): lane
        assert "scripts/early.py" in derived, derived
        # a LATER sibling step, and another job, are not
        assert "scripts/lint_ro.py" not in derived, derived
        assert "scripts/other.py" not in derived, derived
        assert not c.touches_lane(["scripts/lint_ro.py"], root=d)
        # the whole-workflow mutant is KILLED by the sibling-step assertion
        got = _r5_mutant_whole_workflow()(d)
        assert got is not None and "scripts/lint_ro.py" in got, got


def test_r877_r5_job_level_power_makes_every_script_in_the_job_lane():
    import tempfile

    for job_top in (
        "    env:\n      T: ${{ secrets.PAT }}\n",
        "    permissions:\n      pull-requests: write\n",
        "    container:\n      image: x\n      credentials:\n"
        "        password: ${{ secrets.REG }}\n",
    ):
        wf = _r5_wf(
            "  pre:\n    runs-on: ubuntu-latest\n    steps:\n"
            "      - run: python3 scripts/early.py\n"
            "  a:\n    runs-on: ubuntu-latest\n    needs: pre\n" + job_top + ""
            "    steps:\n      - run: python3 scripts/impact_x.py\n"
            "      - run: python3 scripts/lint_ro.py\n"
            "  b:\n    runs-on: ubuntu-latest\n    steps:\n"
            "      - run: python3 scripts/other.py\n"
        )
        with tempfile.TemporaryDirectory() as d:
            _r877_repo(d, {"w.yml": wf})
            _tree(d, {"early.py": "X = 1\n"})
            derived = c.workflow_scripts(d)
            assert derived is not None, job_top
            for s_ in ("scripts/impact_x.py", "scripts/lint_ro.py"):
                assert s_ in derived, (job_top, s_)
            # a job the power job `needs` feeds it outputs/artifacts: lane too
            assert "scripts/early.py" in derived, job_top
            assert "scripts/other.py" not in derived, job_top


def test_r877_r5_workflow_level_env_secret_makes_all_scripts_lane():
    import tempfile

    wf = R5_STEP_SCOPED_WF.replace("${{ secrets.READ_ONLY_PAT }}", "plain").replace(
        "jobs:\n", "env:\n  T: ${{ secrets.PAT }}\njobs:\n", 1
    )
    with tempfile.TemporaryDirectory() as d:
        _r877_repo(d, {"w.yml": wf})
        _tree(d, {"early.py": "X = 1\n"})
        derived = c.workflow_scripts(d)
        assert derived is not None
        for s_ in ("early", "impact_x", "lint_ro", "other"):
            assert f"scripts/{s_}.py" in derived, s_


def test_r877_r5_unattributable_ref_makes_the_whole_workflow_power():
    import tempfile

    # an inline trailing comment is not a parsed node: the ref cannot be placed
    wf = R5_STEP_SCOPED_WF.replace(
        "      - run: python3 scripts/other.py\n",
        "      - run: echo hi  # scripts/other.py\n",
    )
    with tempfile.TemporaryDirectory() as d:
        _r877_repo(d, {"w.yml": wf})
        _tree(d, {"early.py": "X = 1\n"})
        derived = c.workflow_scripts(d)
        assert derived is not None
        for s_ in ("early", "impact_x", "lint_ro", "other"):
            assert f"scripts/{s_}.py" in derived, s_
    # a full-line comment ref is dropped first: attribution still holds
    wf = R5_STEP_SCOPED_WF.replace("jobs:\n", "# runs scripts/other.py\njobs:\n", 1)
    with tempfile.TemporaryDirectory() as d:
        _r877_repo(d, {"w.yml": wf})
        _tree(d, {"early.py": "X = 1\n"})
        derived = c.workflow_scripts(d)
        assert "scripts/lint_ro.py" not in derived and "scripts/other.py" not in derived
    # an unparseable-by-the-strict-loader power workflow (an anchor) → whole
    wf = R5_STEP_SCOPED_WF.replace("  b:\n", "  b: &x\n")
    with tempfile.TemporaryDirectory() as d:
        _r877_repo(d, {"w.yml": wf})
        _tree(d, {"early.py": "X = 1\n"})
        assert "scripts/other.py" in c.workflow_scripts(d)


def test_r877_r5_real_repo_tenancy_secret_is_step_scoped():
    derived = c.workflow_scripts(c.REPO_ROOT)
    assert derived is not None
    assert "scripts/check_sibling_token_present.sh" in derived
    assert "scripts/check_cth_anchor_impact.py" in derived
    for s_ in ("scripts/tenancy_xref_linter.py", "scripts/test_tenancy_xref_linter.py"):
        assert s_ not in derived, s_


def _r6_mutant_no_leak():
    """Mutant: the r6 leak rule dropped (no step ever leaks)."""
    import inspect
    import textwrap

    src = textwrap.dedent(inspect.getsource(c._power_fragments))
    cut = "if p and not leaked and leak(jid, i):"
    assert cut in src
    ns = dict(c.__dict__)
    exec(compile(src.replace(cut, "if False:"), "<mutant-877-r6>", "exec"), ns)
    exec(
        compile(textwrap.dedent(inspect.getsource(c.workflow_scripts)), "<ws>", "exec"),
        ns,
    )
    return ns["workflow_scripts"]


def _r6_wf(power_step):
    return _r5_wf(
        "  a:\n    runs-on: ubuntu-latest\n    outputs:\n"
        "      o: ${{ steps.p.outputs.o }}\n    steps:\n"
        + power_step
        + "      - run: python3 scripts/lint_ro.py\n"
        "  b:\n    runs-on: ubuntu-latest\n    needs: a\n    steps:\n"
        "      - run: python3 scripts/other.py\n"
    )


R6_CHECKOUT = (
    "      - uses: actions/checkout@v4\n        with:\n"
    "          repository: o/r\n          token: ${{ secrets.PAT }}\n"
)


def test_r877_r6_persisted_checkout_token_makes_later_steps_lane():
    import tempfile

    with tempfile.TemporaryDirectory() as d:
        _r877_repo(d, {"w.yml": _r6_wf(R6_CHECKOUT)})
        derived = c.workflow_scripts(d)
        assert derived is not None
        assert "scripts/lint_ro.py" in derived, derived  # later sibling
        assert "scripts/other.py" in derived, derived  # job that needs it
        assert c.touches_lane(["scripts/lint_ro.py"], root=d)
        # the no-leak mutant is KILLED
        got = _r6_mutant_no_leak()(d)
        assert got is not None and "scripts/lint_ro.py" not in got, got
    for pc in ("false", "'false'"):
        wf = _r6_wf(R6_CHECKOUT + f"          persist-credentials: {pc}\n")
        with tempfile.TemporaryDirectory() as d:
            _r877_repo(d, {"w.yml": wf})
            derived = c.workflow_scripts(d)
            assert derived is not None
            assert "scripts/lint_ro.py" not in derived, (pc, derived)
            assert "scripts/other.py" not in derived, (pc, derived)
    # anything but literal false (and any other action) leaks — fail closed
    for extra in ("          persist-credentials: ${{ inputs.p }}\n", ""):
        for step in (
            R6_CHECKOUT + extra,
            "      - uses: some/action@v1\n        with:\n"
            "          token: ${{ secrets.PAT }}\n          persist-credentials: false\n",
        ):
            with tempfile.TemporaryDirectory() as d:
                _r877_repo(d, {"w.yml": _r6_wf(step)})
                assert "scripts/lint_ro.py" in c.workflow_scripts(d), step


def test_r877_r6_power_step_writing_github_env_leaks_downstream():
    import tempfile

    for sink in ("GITHUB_ENV", "GITHUB_OUTPUT", "GITHUB_PATH", "GITHUB_STATE"):
        step = (
            "      - id: p\n        env:\n          T: ${{ secrets.PAT }}\n"
            f'        run: echo "o=$T" >> "${sink}"\n'
        )
        with tempfile.TemporaryDirectory() as d:
            _r877_repo(d, {"w.yml": _r6_wf(step)})
            derived = c.workflow_scripts(d)
            assert derived is not None
            assert "scripts/lint_ro.py" in derived, (sink, derived)
            assert "scripts/other.py" in derived, (sink, derived)
            got = _r6_mutant_no_leak()(d)
            assert "scripts/lint_ro.py" not in got and "scripts/other.py" not in got
    # the sink named only inside the script the power step runs → leaks too
    step = (
        "      - env:\n          T: ${{ secrets.PAT }}\n"
        "        run: python3 scripts/impact_x.py\n"
    )
    with tempfile.TemporaryDirectory() as d:
        _r877_repo(d, {"w.yml": _r6_wf(step)})
        _tree(d, {"helper_z.py": "import os\nP = os.environ['GITHUB_ENV']\n"})
        derived = c.workflow_scripts(d)
        assert {"scripts/lint_ro.py", "scripts/other.py"} <= derived, derived
    # a power step that does not leak keeps the r5 scoping
    with tempfile.TemporaryDirectory() as d:
        _r877_repo(d, {"w.yml": _r6_wf(step)})
        derived = c.workflow_scripts(d)
        assert "scripts/impact_x.py" in derived
        assert "scripts/lint_ro.py" not in derived and "scripts/other.py" not in derived


def _r7_power_step(run_or_extra):
    return _r6_wf(
        "      - env:\n          T: ${{ secrets.PAT }}\n" + run_or_extra
    ).replace("scripts/other.py", "scripts/early.py")


def test_r877_r7_python_dash_m_scripts_module_is_lane():
    import tempfile

    with tempfile.TemporaryDirectory() as d:
        _r877_repo(
            d, {"w.yml": _r7_power_step("        run: python3 -m scripts.impact_x\n")}
        )
        os.makedirs(os.path.join(d, "scripts", "pkg"))
        for n in ("__init__.py", "mod.py"):
            with open(os.path.join(d, "scripts", "pkg", n), "w") as fh:
                fh.write("X = 1\n")
        derived = c.workflow_scripts(d)
        assert derived is not None
        assert {"scripts/impact_x.py", "scripts/helper_z.py"} <= derived, derived
        assert c.touches_lane(["scripts/impact_x.py"], root=d)
        # the power step's later sibling stays out (r5 scoping holds)
        assert "scripts/lint_ro.py" not in derived, derived
        # the mapping-dropped mutant is KILLED
        import inspect
        import textwrap

        src = textwrap.dedent(inspect.getsource(c._plain_refs))
        cut = " | m:"  # r15: the -m refs join the normalised ref loop here
        assert cut in src
        ns = dict(c.__dict__)
        exec(compile(src.replace(cut, ":"), "<mutant-877-r7>", "exec"), ns)
        old = c._plain_refs
        c._plain_refs = ns["_plain_refs"]
        try:
            got = c.workflow_scripts(d)
        finally:
            c._plain_refs = old
        assert got is not None and "scripts/impact_x.py" not in got, got
    # Gemini r3 nit: a quoted module name
    for q in ('"', "'"):
        with tempfile.TemporaryDirectory() as d:
            step = f"        run: python3 -m {q}scripts.impact_x{q}\n"
            _r877_repo(d, {"w.yml": _r7_power_step(step)})
            derived = c.workflow_scripts(d)
            assert derived is not None and "scripts/impact_x.py" in derived, q
    # package form: the module and every enclosing __init__.py
    with tempfile.TemporaryDirectory() as d:
        _r877_repo(
            d, {"w.yml": _r7_power_step("        run: python -mscripts.pkg.mod\n")}
        )
        os.makedirs(os.path.join(d, "scripts", "pkg"))
        for n in ("__init__.py", "mod.py"):
            with open(os.path.join(d, "scripts", "pkg", n), "w") as fh:
                fh.write("X = 1\n")
        derived = c.workflow_scripts(d)
        assert {"scripts/pkg/mod.py", "scripts/pkg/__init__.py"} <= derived, derived


def test_r877_r7_running_from_the_scripts_dir_fails_closed():
    import tempfile

    for extra in (
        "        working-directory: scripts\n        run: python3 impact_x.py\n",
        "        working-directory: ./scripts/\n        run: python3 impact_x.py\n",
        "        run: cd scripts && python3 impact_x.py\n",
        "        run: pushd scripts; python3 impact_x.py\n",
        # Gemini r3: partly quoted paths and flags before the path
        '        run: cd "$GITHUB_WORKSPACE"/scripts && python3 impact_x.py\n',
        "        run: cd -- scripts && python3 impact_x.py\n",
        "        run: cd -P scripts && python3 impact_x.py\n",
        "        run: pushd -n scripts\n",
        '        working-directory: "${{ github.workspace }}"/scripts\n'
        "        run: python3 impact_x.py\n",
    ):
        with tempfile.TemporaryDirectory() as d:
            _r877_repo(d, {"w.yml": _r7_power_step(extra)})
            assert c.workflow_scripts(d) is None, extra
            assert c.touches_lane(["scripts/other.py"], root=d), extra
    # a lane workflow doing it → None as well
    with tempfile.TemporaryDirectory() as d:
        _r877_repo(d, {})
        with open(os.path.join(d, c.WF_DIR, c.LANE_WORKFLOWS[0]), "w") as fh:
            fh.write("name: x\njobs:\n  a:\n    steps:\n      - run: cd scripts\n")
        assert c.workflow_scripts(d) is None
    # NOT: sparse-checkout: scripts (a checkout filter), a commented cd, a cd
    # elsewhere, or a cd in a step that holds no power
    for extra in (
        "        uses: actions/checkout@v4\n        with:\n"
        "          persist-credentials: false\n          sparse-checkout: scripts\n",
        "        run: |\n          # cd scripts\n          cd proofs && ls\n",
    ):
        with tempfile.TemporaryDirectory() as d:
            _r877_repo(d, {"w.yml": _r7_power_step(extra)})
            assert c.workflow_scripts(d) is not None, extra
    with tempfile.TemporaryDirectory() as d:
        wf = _r7_power_step("        run: echo ok\n").replace(
            "      - run: python3 scripts/lint_ro.py\n",
            "      - run: cd scripts && python3 lint_ro.py\n",
        )
        _r877_repo(d, {"w.yml": wf})
        assert c.workflow_scripts(d) is not None


def test_r877_r8_cd_and_m_regexes_are_linear():
    import time

    # CPU time, not wall time: boxrun's thermal guard SIGSTOPs the run, and a
    # pause must not read as a slow regex
    n = 1 << 20  # 1 MiB adversarial lines
    for line in (
        'cd "' + "a" * n,  # unclosed quote
        "cd '" + "a" * n,
        "cd " + "-a " * (n // 3),  # flags, no path after
        "cd " + " " * n,
        'cd "' * (n // 4),
        "cd -- " * (n // 6),
        "cd " + '"a"' * (n // 3) + "'",
        "working-directory: " + '"' * n,
    ):
        t0 = time.process_time()
        c._runs_from_scripts_dir(line)
        assert time.process_time() - t0 < 2.0, (line[:12], time.process_time() - t0)
    for line in ("-m" + " " * n, "-mscripts" + ".a" * (n // 2), "-m '" * (n // 4)):
        t0 = time.process_time()
        c._m_refs(line)  # the deep one returns None (fail closed), in linear time
        assert time.process_time() - t0 < 2.0, (line[:12], time.process_time() - t0)
    assert c._m_refs("-mscripts" + ".a" * (n // 2)) is None
    deep = "-m scripts" + ".a" * (c.MAX_M_DEPTH + 1)
    assert c._m_refs(deep) is None and c._script_refs(deep) is None
    assert c._m_refs("-m scripts" + ".a" * c.MAX_M_DEPTH) is not None
    # still matches the forms, and still ignores the negatives
    for t in (
        'cd "$W"/scripts',
        "cd -- scripts",
        "cd -P scripts",
        "pushd -n ./scripts/",
    ):
        assert c._runs_from_scripts_dir(t), t
    for t in ("sparse-checkout: scripts", "cd proofs/agda", "# cd scripts", "cd -"):
        assert not c._runs_from_scripts_dir(t), t


class _r9_mutant:
    """Mutant: a module regex (or the glob check) replaced by one that never
    matches — the rule dropped."""

    def __init__(self, name):
        self.name = name

    def __enter__(self):
        self.old = getattr(c, self.name)
        never = re.compile(r"(?!x)x")
        setattr(
            c, self.name, never if hasattr(self.old, "search") else (lambda t: False)
        )

    def __exit__(self, *exc):
        setattr(c, self.name, self.old)


def _r9_sibling_lane(step, files=None):
    """Is the LATER sibling step's script (scripts/lint_ro.py) lane, when the
    first step of the job is `step`?"""
    import tempfile

    with tempfile.TemporaryDirectory() as d:
        _r877_repo(d, {"w.yml": _r6_wf(step)})
        if files:
            _tree(d, files)
        derived = c.workflow_scripts(d)
        if derived is None:
            return True  # r11: failed closed (e.g. `npm` is a runner word) → all lane
        return "scripts/lint_ro.py" in derived


R9_STEP_ENV_FIXTURE = "      - env:\n          T: ${{ secrets.PAT }}\n"


def test_r877_r9_f1_credential_persistence_forms_leak():
    # P1, P3 and the other named forms (no redirect, no GITHUB_*)
    for run in (
        'echo "${{ secrets.PAT }}" | gh auth login --with-token',
        "gh auth setup-git",
        'git config --global url."https://x:${{ secrets.PAT }}@github.com/"'
        ".insteadOf https://github.com/",
        "git config --global credential.helper store",
        'echo "$T" | docker login ghcr.io -u x --password-stdin',
        'npm config set //npm.pkg.github.com/:_authToken "$T"',
        'ssh-add - <<< "$T"'.replace("<<<", "<<<"),
        "printenv | grep T",
        'cp tok "$HOME/tok"',
        "cp tok ~/tok",
    ):
        step = R9_STEP_ENV_FIXTURE + "        run: " + run.replace("\\", "") + "\n"
        assert _r9_sibling_lane(step), run
    # the P1 mutant (persistence forms dropped) is KILLED
    p1 = '      - run: echo "${{ secrets.PAT }}" | gh auth login --with-token\n'
    assert _r9_sibling_lane(p1)
    with _r9_mutant("_PERSIST_RE"):
        assert not _r9_sibling_lane(p1)


def test_r877_r9_f1_redirect_or_tee_in_a_power_run_leaks():
    for run in (
        'echo "${{ secrets.PAT }}" > tok.txt',  # P2
        'echo "$T" >> tok.txt',
        'echo "$T" | tee tok.txt',
        "python3 -c 'print(1)' 2>&1",
    ):
        step = R9_STEP_ENV_FIXTURE + "        run: " + run + "\n"
        assert _r9_sibling_lane(step), run
    p2 = '      - run: echo "${{ secrets.PAT }}" > tok.txt\n'
    with _r9_mutant("_REDIRECT_RE"):
        assert not _r9_sibling_lane(p2)
    # no redirect, no named form: the r5 scoping holds (sibling not lane)
    assert not _r9_sibling_lane(R9_STEP_ENV_FIXTURE + "        run: echo ok\n")


def test_r877_r9_f1_scripts_run_by_a_power_step_are_scanned():
    step = R9_STEP_ENV_FIXTURE + "        run: bash scripts/persist.sh\n"
    assert _r9_sibling_lane(step, {"persist.sh": 'echo "$T" > /tmp/t\n'})
    assert _r9_sibling_lane(step, {"persist.sh": "gh auth setup-git\n"})
    # a comment-only `>` in the shell script is not a redirect
    assert not _r9_sibling_lane(step, {"persist.sh": "# a -> b\necho ok\n"})
    py = R9_STEP_ENV_FIXTURE + "        run: python3 scripts/impact_x.py\n"
    assert _r9_sibling_lane(
        py, {"helper_z.py": "open('t', 'w').write(__import__('os').environ['T'])\n"}
    )
    assert not _r9_sibling_lane(py)  # helper_z is `Z = 1`
    with _r9_mutant("_PY_WRITE_RE"):
        assert not _r9_sibling_lane(py, {"helper_z.py": "open('t', 'w').write('x')\n"})


def test_r877_r9_f2a_scripts_glob_fails_closed():
    import tempfile

    for run in (
        'for f in scripts/lint_*.py; do python3 "$f"; done',  # P4
        "python3 scripts/*",
        "ls scripts/** | xargs -n1 python3",
        "python3 scripts/{a,b}.py",
        "python3 scripts/x?.py",
        "python3 scripts/[ab].py",
    ):
        with tempfile.TemporaryDirectory() as d:
            _r877_repo(
                d, {"w.yml": R877_WRITE_WF.replace("python3 scripts/impact_x.py", run)}
            )
            _tree(d, {"lint_a.py": "X = 1\n"})
            assert c.workflow_scripts(d) is None, run
            assert c.touches_lane(["scripts/lint_a.py"], root=d), run
    p4 = 'for f in scripts/lint_*.py; do python3 "$f"; done'
    with tempfile.TemporaryDirectory() as d:
        _r877_repo(
            d, {"w.yml": R877_WRITE_WF.replace("python3 scripts/impact_x.py", p4)}
        )
        _tree(d, {"lint_a.py": "X = 1\n"})
        with _r9_mutant("_has_scripts_glob"):
            assert not c.touches_lane(["scripts/lint_a.py"], root=d)
    # a trigger-path glob under `on:` is not execution
    with tempfile.TemporaryDirectory() as d:
        wf = R877_WRITE_WF.replace(
            "on: pull_request\n", "on:\n  push:\n    paths:\n      - 'scripts/**'\n"
        )
        _r877_repo(d, {"w.yml": wf})
        assert c.workflow_scripts(d) is not None


def test_r877_r9_f2b_task_runner_in_a_run_fails_closed():
    import tempfile

    for run in (
        "make check",  # P5
        "cd proofs && make",
        "sudo make install",
        "just lint",
        "task build",
        "tox -e py",
        "nox",
        "invoke lint",
        "npm run lint",
        "npm test",
        "yarn lint",
        "pnpm test",
        "npx something",
        "poetry run lint",
        "uv run pytest",
        "pre-commit run --all-files",
        'bash -c "$(cat cmd)"',
        'eval "$CMD"',
        # r10 (Gemini r4): shell flags before -c, VAR=val prefixes, brace groups
        "bash -lc 'python3 x'",
        "bash -ec 'python3 x'",
        "sh -e -c 'python3 x'",
        "bash -euo pipefail -c 'python3 x'",
        "bash -o pipefail -c 'python3 x'",
        "FOO=bar make",
        "env FOO=bar make check",
        "A=1 B=2 just lint",
        "'{ make; }'",  # quoted: a bare `{ … }` is a YAML flow mapping
        "true && { tox; }",
    ):
        with tempfile.TemporaryDirectory() as d:
            _r877_repo(
                d, {"w.yml": R877_WRITE_WF.replace("python3 scripts/impact_x.py", run)}
            )
            assert c.workflow_scripts(d) is None, run
    with tempfile.TemporaryDirectory() as d:
        _r877_repo(
            d,
            {
                "w.yml": R877_WRITE_WF.replace(
                    "python3 scripts/impact_x.py", "make check"
                )
            },
        )
        _tree(d, {"mk_a.py": "X = 1\n"})
        assert c.touches_lane(["scripts/mk_a.py"], root=d)
        with _r9_mutant("_run_denied"):
            assert not c.touches_lane(["scripts/mk_a.py"], root=d)
    # a shell running a script file (no -c), or plain python, is not a runner
    for run in (
        "bash scripts/x.sh",
        "bash -e scripts/x.sh",
        "sh -o pipefail scripts/x.sh",
        "python3 scripts/x.py --check",
        "# make it\necho ok",  # comment-only mention
    ):
        assert not c._run_denied(run), run
    # r12: prose INSIDE a run fails closed now (deny by default)
    with tempfile.TemporaryDirectory() as d:
        _r877_repo(
            d,
            {
                "w.yml": R877_WRITE_WF.replace(
                    "python3 scripts/impact_x.py", 'echo "make absence"'
                )
            },
        )
        assert c.workflow_scripts(d) is None
    # comments and step names are never a runner
    for wf in (
        R877_WRITE_WF.replace("jobs:\n", "# make absence explicit\njobs:\n"),
        R877_WRITE_WF.replace(
            "steps:\n", "steps:\n      - name: make check\n" "        run: echo ok\n"
        ),
    ):
        with tempfile.TemporaryDirectory() as d:
            _r877_repo(d, {"w.yml": wf})
            assert c.workflow_scripts(d) is not None, wf


def test_r877_r9_new_regexes_are_linear():
    import time

    n = 1 << 20
    for rx, line in (
        (c._TOKEN_SPLIT_RE, "scripts/" + "a" * n),
        (c._TOKEN_SPLIT_RE, "scripts/" * (n // 8)),
        (c._PERSIST_RE, "gpg " * (n // 4)),
        (c._PERSIST_RE, "gh " * (n // 3)),
        (c._PY_WRITE_RE, ".write " * (n // 7)),
    ):
        t0 = time.process_time()
        rx.search(line)
        assert time.process_time() - t0 < 2.0, (rx.pattern[:20], line[:12])
    for line in ("scripts/" * (n // 8) + "*", "./scripts/" + "a" * n + "*", "*" * n):
        t0 = time.process_time()
        c._has_scripts_glob(line)
        assert time.process_time() - t0 < 2.0, line[:12]
    # r11/r12: the deny-by-default run scan on 1 MiB runs (CPU; bound 5 s:
    # linear, with margin for a slow core)
    for line in (
        "make " * (n // 5),
        "a" * n,
        '"' + "a" * n + '"',
        '"' + "a" * n,  # unterminated → None → fail closed
        "x \\\n" * (n // 4),
        "'" * n,
        '"' * n,
        "\\" * n,
        "#" * n,
        "sudo " * (n // 5),
        ";" * n,
        "bash" + " -o x" * (n // 5),
        "{" * n,
        "\n" * n,  # r12: one line per char (the per-line loop)
        "bash" + " -e" * (n // 3) + " |",  # r12: the safe-shell form, failing
        "sh x.sh " * (n // 8),
    ):
        t0 = time.process_time()
        c._run_denied(line)
        assert time.process_time() - t0 < 5.0, line[:12]
    assert c._has_scripts_glob('python3 "$W"/scripts/*.py')
    assert c._has_scripts_glob("./scripts/{a,b}.py")
    assert not c._has_scripts_glob("python3 scripts/a.py && echo '*'")


def _r11_mutant_fn(fn_name, cut, repl):
    """Source-substitution mutant of one module function (not swapped in)."""
    import inspect
    import textwrap

    src = textwrap.dedent(inspect.getsource(getattr(c, fn_name)))
    assert cut in src, cut
    ns = dict(c.__dict__)
    exec(compile(src.replace(cut, repl), f"<mutant-877-{fn_name}>", "exec"), ns)
    return ns[fn_name]


def _r11_lane_with_run(run_block):
    """workflow_scripts on a write-holding workflow whose step is `run_block`
    (already indented YAML for the step)."""
    import tempfile

    wf = R877_WRITE_WF.replace("      - run: python3 scripts/impact_x.py\n", run_block)
    assert wf != R877_WRITE_WF
    with tempfile.TemporaryDirectory() as d:
        _r877_repo(d, {"w.yml": wf})
        return c.workflow_scripts(d)


def _r12_step(run):
    return "      - run: " + json.dumps(run) + "\n"


R12_POSITIVES = (
    # Gemini r6
    'echo "$(make test)"',
    'echo "`npm run build`"',
    "make>out.log",
    "tox</dev/null",
    'curl -sSL "$U" | bash',
    "bash -s -- x",
    "bash <<EOF\npython3 x\nEOF",
    'ma""ke',
    "m\\ake",
    # Gemini r5
    "/bin/bash -c 'python3 x'",
    "/usr/bin/env make",
    "/usr/local/bin/just",
    "bash --noprofile --norc -c 'python3 x'",
    "bash -O extglob -c 'python3 x'",
    "bash +e -c 'python3 x'",
    "command -p make",
    "env -i make",
    "sudo -E bash -c 'python3 x'",
    "timeout 300 make",
    "nice -n 10 bash -c 'python3 x'",
    "stdbuf -oL make",
    "nohup make",
    'FLAGS="-O2 -g" make',
    "FOO=1 \\\nmake check",
    # deliberate: prose inside a run
    'echo "make it so"',
)
R12_NEGATIVES = (
    "bash scripts/x.sh",
    "bash -e scripts/x.sh arg",
    "sh -o pipefail scripts/x.sh",
    "bash -eux scripts/a/b.sh --k=v x:y",
    "python3 scripts/x.py --check",
    "# make it\necho ok",
)


def test_r877_r12_runner_rule_is_deny_by_default():
    for run in R12_POSITIVES:
        assert c._run_denied(run), run
        assert _r11_lane_with_run(_r12_step(run)) is None, run
    for run in R12_NEGATIVES:
        assert not c._run_denied(run), run
        assert _r11_lane_with_run(_r12_step(run)) is not None, run
    # `shell:` keys: bash / sh pass; any other value fails closed (r13: the
    # scan reads POSIX shell only — python / pwsh / cmd bodies go unread)
    for sh in ("bash", "sh"):
        step = f"      - shell: {sh}\n        run: bash scripts/x.sh\n"
        assert _r11_lane_with_run(step) is not None, sh
    for sh in (
        "python",
        "pwsh",
        "cmd",
        "powershell",
        "perl {0}",
        "bash -c 'make {0}'",
        "python3 -u {0}",
    ):
        step = "      - shell: " + json.dumps(sh) + "\n        run: echo ok\n"
        assert _r11_lane_with_run(step) is None, sh


def test_r877_r12_deny_by_default_mutants_are_killed():
    # (1) no quote deletion → ma""ke slips through
    m1 = _r11_mutant_fn("_run_denied", '_RUN_QUOTE_RE.sub("", line)', "line")
    assert c._run_denied('ma""ke') and not m1('ma""ke')
    # (2) no `/` split → a path-qualified runner slips through
    old = c._RUN_TOKEN_SPLIT_RE
    c._RUN_TOKEN_SPLIT_RE = re.compile(r"[^A-Za-z0-9_.+/-]+")
    try:
        assert not c._run_denied("/usr/local/bin/just")
        assert _r11_lane_with_run(_r12_step("/usr/local/bin/just")) is not None
    finally:
        c._RUN_TOKEN_SPLIT_RE = old
    assert c._run_denied("/usr/local/bin/just")
    # (3) the shell allow-list replaced by "any shell is fine"
    old = c._SAFE_SHELL_LINE_RE
    c._SAFE_SHELL_LINE_RE = re.compile(r"[\s\S]*")
    try:
        assert not c._run_denied('curl -sSL "$U" | bash')
        assert _r11_lane_with_run(_r12_step('curl -sSL "$U" | bash')) is not None
    finally:
        c._SAFE_SHELL_LINE_RE = old
    assert c._run_denied('curl -sSL "$U" | bash')

    # (4) a custom `shell:` accepted
    class _All(frozenset):
        def __contains__(self, x):
            return True

    step = '      - shell: "perl {0}"\n        run: echo ok\n'
    old = c._BUILTIN_SHELLS
    c._BUILTIN_SHELLS = _All()
    try:
        assert _r11_lane_with_run(step) is not None
    finally:
        c._BUILTIN_SHELLS = old
    assert _r11_lane_with_run(step) is None


R13_OLD_BUILTINS = frozenset({"bash", "sh", "pwsh", "powershell", "python", "cmd"})
R13_OLD_SAFE_SHELL_RE = re.compile(
    r"[ \t]*(?:ba|z|da|k)?sh(?:[ \t]+(?:-[euxv]+|-o[ \t]+pipefail))*"
    r"[ \t]+[A-Za-z0-9_./-]+\.sh(?:[ \t]+[A-Za-z0-9_./=:-]+)*[ \t]*"
)


def test_r877_r13_posix_shells_continuations_and_scripts_only_safe_form():
    # positives: non-POSIX built-in shells, names split by a continuation,
    # a shell running a .sh file outside scripts/
    for sh in ("python", "pwsh", "cmd", "powershell"):
        step = f"      - shell: {sh}\n        run: echo ok\n"
        assert _r11_lane_with_run(step) is None, sh
    for run in (
        "ev\\\nal x",
        "bas\\\nh -c x",
        "ev\\\r\nal x",  # CRLF continuation
        "bash tools/x.sh",
        "bash /tmp/run.sh",
        "bash scripts/x.sh\r\nmake\r",  # CRLF: the \r is stripped, make still seen
    ):
        assert c._run_denied(run), run
        assert _r11_lane_with_run(_r12_step(run)) is None, run
    # negatives
    for sh in ("bash", "sh"):
        step = f"      - shell: {sh}\n        run: bash scripts/x.sh\n"
        assert _r11_lane_with_run(step) is not None, sh
    for run in (
        "bash \\\nscripts/x.sh",  # joined: `bash scripts/x.sh`
        "bash scripts/x.sh\r",  # CRLF line: \r stripped, still the safe form
        "bash ./scripts/x.sh a",
    ):
        assert not c._run_denied(run), run
        assert _r11_lane_with_run(_r12_step(run)) is not None, run


def test_r877_r13_mutants_are_killed():
    step = "      - shell: python\n        run: echo ok\n"
    # (1) the old built-in set (python / pwsh / powershell / cmd accepted)
    old = c._BUILTIN_SHELLS
    c._BUILTIN_SHELLS = R13_OLD_BUILTINS
    try:
        assert _r11_lane_with_run(step) is not None
    finally:
        c._BUILTIN_SHELLS = old
    assert _r11_lane_with_run(step) is None
    # (2) no continuation join
    old = c._CONTINUATION_RE
    c._CONTINUATION_RE = re.compile(r"(?!x)x")
    try:
        assert not c._run_denied("ev\\\nal x")
    finally:
        c._CONTINUATION_RE = old
    assert c._run_denied("ev\\\nal x")
    # (3) any .sh path accepted by the safe-shell form
    old = c._SAFE_SHELL_LINE_RE
    c._SAFE_SHELL_LINE_RE = R13_OLD_SAFE_SHELL_RE
    try:
        assert not c._run_denied("bash tools/x.sh")
    finally:
        c._SAFE_SHELL_LINE_RE = old
    assert c._run_denied("bash tools/x.sh")


R14_OLD_SAFE_SHELL_RE = re.compile(
    r"[ \t]*(?:ba|z|da|k)?sh(?:[ \t]+(?:-[euxv]+|-o[ \t]+pipefail))*"
    r"[ \t]+(?:\./)?scripts/[A-Za-z0-9_./-]+\.sh(?:[ \t]+[A-Za-z0-9_./=:-]+)*[ \t]*"
)


def test_r877_r14_safe_shell_form_refuses_dot_segments():
    for run in (
        "bash scripts/../tools/x.sh",
        "bash scripts/./x.sh",
        "bash scripts/.hidden/x.sh",
    ):
        assert c._run_denied(run), run
        assert _r11_lane_with_run(_r12_step(run)) is None, run
    for run in ("bash scripts/a/b.sh", "bash ./scripts/x-y.v2.sh"):
        assert not c._run_denied(run), run
        assert _r11_lane_with_run(_r12_step(run)) is not None, run
    # mutant: the old path class (any of [A-Za-z0-9_./-]) is KILLED
    old = c._SAFE_SHELL_LINE_RE
    c._SAFE_SHELL_LINE_RE = R14_OLD_SAFE_SHELL_RE
    try:
        assert not c._run_denied("bash scripts/../tools/x.sh")
    finally:
        c._SAFE_SHELL_LINE_RE = old
    assert c._run_denied("bash scripts/../tools/x.sh")
    # linear: 1 MiB paths (CPU)
    import time

    n = 1 << 20
    for line in (
        "bash scripts/" + "a/" * (n // 2) + "x",
        "bash scripts/" + "a." * (n // 2),
        "bash scripts/" + ".sh" * (n // 3) + "x",
    ):
        t0 = time.process_time()
        c._SAFE_SHELL_LINE_RE.fullmatch(line)
        assert time.process_time() - t0 < 2.0, line[:16]


def _r877_r15_lane(run, changed="scripts/other.py"):
    """(derived set, touches_lane([changed])) for a write-holding workflow
    whose step runs `run`."""
    import tempfile

    wf = R877_WRITE_WF.replace("python3 scripts/impact_x.py", run)
    with tempfile.TemporaryDirectory() as d:
        _r877_repo(d, {"w.yml": wf})
        return c.workflow_scripts(d), c.touches_lane([changed], root=d)


def test_r877_r15_refs_are_normalised_and_escapes_fail_closed():
    # the r14 gap, fixed: a `scripts/../scripts/x` ref is the same file
    for run in (
        "python3 scripts/../scripts/other.py",
        "python3 scripts/./a/../other.py",
        "python3 ./scripts/other.py",
    ):
        derived, lane = _r877_r15_lane(run)
        assert derived is not None and "scripts/other.py" in derived, (run, derived)
        assert lane, run
        assert not any(".." in p or "/./" in p for p in derived), derived
    # a ref that escapes scripts/ fails the derivation closed
    for run in ("python3 scripts/../tools/x.py", "bash scripts/../../etc/x"):
        derived, lane = _r877_r15_lane(run)
        assert derived is None, run
        assert lane, run  # every scripts/ path is lane when derivation fails
    # `-m scripts.x` refs are unchanged
    assert c._plain_refs("python3 -m scripts.impact_x") >= {"scripts/impact_x.py"}
    derived, _ = _r877_r15_lane("python3 -m scripts.impact_x", "scripts/impact_x.py")
    assert {"scripts/impact_x.py", "scripts/helper_z.py"} <= derived
    # the ref regex still captures verbatim; _plain_refs is where it normalises
    assert c._WF_SCRIPT_RE.findall("python3 scripts/../scripts/other.py") == [
        "scripts/../scripts/other.py"
    ]
    assert c._plain_refs("python3 scripts/../scripts/other.py") == {"scripts/other.py"}
    assert c._plain_refs("python3 scripts/../tools/x.py") is None
    # a changed-file path is compared normalised too
    derived, lane = _r877_r15_lane("python3 scripts/other.py", "./scripts/other.py")
    assert lane


def test_r877_r15_normalisation_mutant_is_killed():
    # r20: for a file that EXISTS the follow loop's realpath step also maps
    # `scripts/../scripts/x` onto `scripts/x`; the ref normalisation is what
    # covers a file the PR ADDS (no file yet, nothing to resolve)
    run = "python3 scripts/../scripts/new.py"
    old = c._norm_ref
    c._norm_ref = lambda r: r  # mutant: no normalisation, no escape check
    try:
        _, lane = _r877_r15_lane(run, "scripts/new.py")
        assert not lane  # the r14 fail-open comes back
    finally:
        c._norm_ref = old
    _, lane = _r877_r15_lane(run, "scripts/new.py")
    assert lane


def test_r877_r16_touches_lane_normalises_every_changed_path():
    import tempfile

    for path in (
        "./.github/workflows/" + c.LANE_WORKFLOWS[0],
        "./CODEOWNERS",
        "./.github/CODEOWNERS",
        "./" + c.LANE_PATHS[0],
        "./.github/PULL_REQUEST_TEMPLATE/x.md",
    ):
        assert c.touches_lane([path]), path
    # a ./-prefixed new workflow with write power (backstop on the head copy)
    with tempfile.TemporaryDirectory() as head:
        os.makedirs(os.path.join(head, ".github", "workflows"))
        with open(os.path.join(head, ".github", "workflows", "new.yml"), "w") as fh:
            fh.write("name: N\npermissions:\n  pull-requests: write\n")
        old, c._HEAD_ROOT = c._HEAD_ROOT, head
        try:
            assert c.touches_lane(["./.github/workflows/new.yml"])
            # mutant: every check uses the raw path (normalisation dropped)
            raw_lane = _r11_mutant_fn(
                "touches_lane", "p = posixpath.normpath(raw)", "p = raw"
            )
            assert not raw_lane(["./.github/workflows/new.yml"])  # KILLED
            assert not raw_lane(["./.github/workflows/" + c.LANE_WORKFLOWS[0]])
        finally:
            c._HEAD_ROOT = old


def _r17_derive(run, files):
    """(derived, workflow_scripts root) for a write-holding workflow running
    `run`, with extra scripts/ `files` {name: text}."""
    import tempfile

    wf = R877_WRITE_WF.replace("python3 scripts/impact_x.py", run)
    with tempfile.TemporaryDirectory() as d:
        _r877_repo(d, {"w.yml": wf})
        _tree(d, files)
        derived = c.workflow_scripts(d)
        lane = {
            n: c.touches_lane([f"scripts/{n}"], root=d)
            for n in list(files) + ["other.py"]
        }
        return derived, lane


R17_SH = {
    "probe_x.sh": "python3 scripts/probe_y.py\n",
    "probe_y.py": "import helper_z\n",
}


def test_r877_r17_shell_scripts_are_followed():
    # N5 / N2: the callee of a followed .sh is lane; .sh → .py → import chain
    for run in ("sh scripts/probe_x.sh", "$SHELL scripts/probe_x.sh"):
        derived, lane = _r17_derive(run, R17_SH)
        assert derived is not None, run
        assert {"scripts/probe_x.sh", "scripts/probe_y.py", "scripts/helper_z.py"} <= (
            derived
        ), (run, derived)
        assert lane["probe_y.py"] and not lane["other.py"], (run, lane)
    # a followed .sh that runs a task runner fails closed
    derived, lane = _r17_derive("sh scripts/probe_x.sh", {"probe_x.sh": "make check\n"})
    assert derived is None and lane["other.py"]
    # mutant: no .sh follow → the callee reads as housekeeping (KILLED)
    old = c._follow_sh_refs
    c._follow_sh_refs = lambda t: set()
    try:
        _, lane = _r17_derive("sh scripts/probe_x.sh", R17_SH)
        assert not lane["probe_y.py"]
    finally:
        c._follow_sh_refs = old


def test_r877_r17_literal_spawn_call_refs_are_followed():
    run = "python3 scripts/impact_x.py"
    spawn = {
        "impact_x.py": 'import subprocess\nsubprocess.run(["python3", "scripts/z.py"])\n',
        "z.py": "X = 1\n",
    }
    derived, lane = _r17_derive(run, spawn)
    assert "scripts/z.py" in derived and lane["z.py"] and not lane["other.py"]
    # direct import form; the .sh it runs is then followed in turn
    direct = {
        "impact_x.py": "from subprocess import check_call\n"
        'check_call(["bash", "scripts/w.sh"])\n',
        "w.sh": "python3 scripts/w2.py\n",
        "w2.py": "X = 1\n",
    }
    derived, lane = _r17_derive(run, direct)
    assert {"scripts/w.sh", "scripts/w2.py"} <= derived, derived
    assert lane["w.sh"] and lane["w2.py"]
    # other spawn forms map too (aliases, os.*, runpy, -m in a list)
    for src, want in (
        ('import subprocess as sp\nsp.Popen(["python3", "scripts/z.py"])\n', "z.py"),
        ('import os\nos.system("python3 scripts/z.py")\n', "z.py"),
        ('import os\nos.execv("/usr/bin/python3", ["p", "scripts/z.py"])\n', "z.py"),
        ('import runpy\nrunpy.run_path("scripts/z.py")\n', "z.py"),
        ('import subprocess\nsubprocess.run(["python3", "-m", "scripts.z"])\n', "z.py"),
    ):
        derived, _ = _r17_derive(run, {"impact_x.py": src, "z.py": "X = 1\n"})
        assert f"scripts/{want}" in derived, src
    # a docstring / prose naming scripts/../x is never scanned: still derivable
    doc = {"impact_x.py": '"""See scripts/../x for the old layout."""\nX = 1\n'}
    derived, _ = _r17_derive(run, doc)
    assert derived is not None
    # a spawn-call ref escaping scripts/ fails closed; a .py that does not
    # parse fails closed
    for src in (
        'import subprocess\nsubprocess.run(["python3", "scripts/../tools/x.py"])\n',
        "def (:\n",
    ):
        derived, lane = _r17_derive(run, {"impact_x.py": src})
        assert derived is None and lane["other.py"], src
    # mutant: no call-arg follow → z.py reads as housekeeping (KILLED)
    old = c._follow_py_refs
    c._follow_py_refs = lambda t: set()
    try:
        _, lane = _r17_derive(run, spawn)
        assert not lane["z.py"]
    finally:
        c._follow_py_refs = old
    # mutant: scan ALL string constants (prose / docstrings) → the docstring
    # negative fails closed (KILLED)
    c._follow_py_refs = lambda t: c._plain_refs(t)
    try:
        derived, _ = _r17_derive(run, doc)
        assert derived is None
    finally:
        c._follow_py_refs = old


R18_FORMS = {
    "asyncio_exec": "import asyncio, sys\n"
    'asyncio.create_subprocess_exec(sys.executable, "scripts/x.py")\n',
    "asyncio_shell": "import asyncio\n"
    'asyncio.create_subprocess_shell("python3 scripts/x.py")\n',
    "posix_spawn": "import os\n"
    'os.posix_spawn("python3", ["python3", "scripts/x.py"], os.environ)\n',
    "pty": 'import pty\npty.spawn(["python3", "scripts/x.py"])\n',
    "run_module": 'import runpy\nrunpy.run_module("scripts.x")\n',
    "partial": "import functools, subprocess\n"
    'functools.partial(subprocess.run, ["python3", "scripts/x.py"])\n',
    "folded": 'import subprocess\nsubprocess.run(["python3", "scripts/" + "x.py"])\n',
}


def _r18_lane(src):
    _, lane = _r17_derive(
        "python3 scripts/impact_x.py", {"impact_x.py": src, "x.py": "X = 1\n"}
    )
    return lane["x.py"]


def test_r877_r18_more_spawn_forms_are_followed():
    for name, src in R18_FORMS.items():
        assert _r18_lane(src), name
    # direct-import partial, getoutput, and a .py with no spawn call
    assert _r18_lane(
        "from functools import partial\nfrom subprocess import run\n"
        'partial(run, ["python3", "scripts/x.py"])\n'
    )
    assert _r18_lane(
        'import subprocess\nsubprocess.getoutput("python3 scripts/x.py")\n'
    )
    assert not _r18_lane('print("scripts/x.py")\n')


def test_r877_r18_mutants_are_killed():
    import ast as _ast

    def patched(attr, value, names):
        old = getattr(c, attr)
        setattr(c, attr, value)
        try:
            for name in names:
                assert not _r18_lane(R18_FORMS[name]), (attr, name)  # KILLED
        finally:
            setattr(c, attr, old)
        for name in names:
            assert _r18_lane(R18_FORMS[name]), name

    # fix 1: the r17 spawn set (no asyncio / pty / getoutput / posix_spawn)
    r17_calls = {
        "subprocess": frozenset({"run", "call", "check_call", "check_output", "Popen"}),
        "os": frozenset({"system", "popen"}),
        "runpy": frozenset({"run_path", "run_module"}),
    }
    patched("_SPAWN_CALLS", r17_calls, ["asyncio_exec", "asyncio_shell", "pty"])
    patched("_OS_SPAWN_PREFIXES", ("exec", "spawn"), ["posix_spawn"])
    # fix 2: run_module read without the `-m` mapping
    patched("_RUN_MODULE", ("x", "y"), ["run_module"])
    # fix 3: partial not unwrapped
    patched("_PARTIAL", ("x", "y"), ["partial"])

    # fix 4: no `+` folding (each constant its own word)
    def no_fold(n):
        if isinstance(n, _ast.Constant) and isinstance(n.value, str):
            return n.value
        return None

    patched("_fold_str", no_fold, ["folded"])


R19_REORDERED = (
    "import runpy\n" 'runpy.run_module(run_name="__main__", mod_name="scripts.x")\n'
)


def test_r877_r19_run_module_reads_mod_name_wherever_it_sits():
    assert _r18_lane(R19_REORDERED)
    for src in (
        'import runpy\nrunpy.run_module("scripts.x")\n',
        'import runpy\nrunpy.run_module(mod_name="scripts.x", run_name="__main__")\n',
        "import functools, runpy\n"
        'functools.partial(runpy.run_module, run_name="__main__", mod_name="scripts.x")\n',
    ):
        assert _r18_lane(src), src
    # mutant: the old "-m + join of every constant" is KILLED by the reorder
    old = c._run_module_text
    c._run_module_text = lambda pos, kws: "-m " + " ".join(
        c._call_strs(pos + [k.value for k in kws])
    )
    try:
        assert not _r18_lane(R19_REORDERED)
    finally:
        c._run_module_text = old
    assert _r18_lane(R19_REORDERED)


def _r20_derive(run, files, links=None):
    """(derived, {path: lane}) for a write-holding workflow running `run`, with
    nested scripts/ `files` {relpath: text} and `links` {relpath: target}."""
    import tempfile

    wf = R877_WRITE_WF.replace("python3 scripts/impact_x.py", run)
    with tempfile.TemporaryDirectory() as d:
        _r877_repo(d, {"w.yml": wf})
        for rel, text in files.items():
            full = os.path.join(d, "scripts", rel)
            os.makedirs(os.path.dirname(full), exist_ok=True)
            with open(full, "w") as fh:
                fh.write(text)
        for rel, target in (links or {}).items():
            full = os.path.join(d, "scripts", rel)
            os.makedirs(os.path.dirname(full), exist_ok=True)
            os.symlink(
                target if os.path.isabs(target) else os.path.join(d, target), full
            )
        derived = c.workflow_scripts(d)
        names = list(files) + list(links or {}) + ["other.py"]
        lane = {n: c.touches_lane([f"scripts/{n}"], root=d) for n in names}
        return derived, lane


R20_RUN = "python3 scripts/impact_x.py"


def test_r877_r20_too_large_script_fails_closed_not_crashes():
    big = "x = " + "-" * 100_000 + "1\n"
    derived, lane = _r20_derive(R20_RUN, {"impact_x.py": big})
    assert derived is None and lane["other.py"]
    assert c._script_imports(big, ".") is None


R20_IMPORTS = {
    # B5-B8: dotted, from-scripts, package submodule, relative
    "import scripts.t\n": "t.py",
    "from scripts import t\n": "t.py",
    "import pk.sub\n": "pk/sub.py",
    "from pk import sub\n": "pk/sub.py",
    "from . import t\n": "t.py",
}


def test_r877_r20_dotted_package_and_relative_imports_are_followed():
    base = {"t.py": "X = 1\n", "pk/__init__.py": "", "pk/sub.py": "X = 1\n"}
    for src, want in R20_IMPORTS.items():
        _, lane = _r20_derive(R20_RUN, dict(base, **{"impact_x.py": src}))
        assert lane[want], src
    # relative from inside a package, and a stdlib import stays out
    files = dict(base, **{"impact_x.py": "import pk.sub\n"})
    files["pk/sub.py"] = "from .inner import m\nfrom .. import t\nimport os\n"
    files["pk/inner/__init__.py"] = ""
    files["pk/inner/m.py"] = "X = 1\n"
    derived, lane = _r20_derive(R20_RUN, files)
    assert lane["pk/inner/m.py"] and lane["t.py"] and not lane["other.py"]
    # mutant: the r17 first-component-only import resolution (KILLED)
    old = c._script_imports

    def first_component_only(text, root, path=None):
        import ast as _ast

        out = set()
        for node in _ast.walk(_ast.parse(text)):
            names = []
            if isinstance(node, _ast.Import):
                names = [a.name for a in node.names]
            elif isinstance(node, _ast.ImportFrom) and node.module and not node.level:
                names = [node.module]
            for n in names:
                cand = f"scripts/{n.split('.')[0]}.py"
                if os.path.isfile(os.path.join(root, cand)):
                    out.add(cand)
        return out

    c._script_imports = first_component_only
    try:
        for src in ("import scripts.t\n", "import pk.sub\n", "from . import t\n"):
            _, lane = _r20_derive(R20_RUN, dict(base, **{"impact_x.py": src}))
            want = R20_IMPORTS[src]
            assert not lane[want], src
    finally:
        c._script_imports = old


def test_r877_r20_extensionless_files_follow_by_shebang():
    callee = {"y.py": "X = 1\n"}
    # B23: a python-shebang tool run directly; B24: an sh-shebang tool
    for run, tool in (
        ("scripts/tool", "#!/usr/bin/env python3\nimport y\n"),
        ("scripts/tool", "#!/bin/bash\npython3 scripts/y.py\n"),
        ("scripts/tool", "#!/usr/bin/env -S bash -e\npython3 scripts/y.py\n"),
        ("python3 scripts/tool", "import y\n"),  # no shebang, run by python
    ):
        derived, lane = _r20_derive(run, dict(callee, tool=tool))
        assert derived is not None and lane["y.py"], (run, tool)
    # a shebang naming another interpreter, or no shebang and not run by
    # python and not data → fail closed; a data file is fine
    for run, tool in (
        ("scripts/tool", "#!/usr/bin/perl\nprint 1;\n"),
        ("scripts/tool", "echo hi\n"),
    ):
        derived, _ = _r20_derive(run, {"tool": tool})
        assert derived is None, tool
    derived, _ = _r20_derive(
        "python3 scripts/x.py scripts/conf.json", {"conf.json": "{}"}
    )
    assert derived is not None
    # mutant: non-.py/.sh files treated as data (no shebang follow) — KILLED
    old = c._follow_kind
    c._follow_kind = lambda p, t: (
        "py" if p.endswith(".py") else ("sh" if p.endswith(".sh") else "data")
    )
    try:
        _, lane = _r20_derive(
            "scripts/tool", dict(callee, tool="#!/bin/sh\npython3 scripts/y.py\n")
        )
        assert not lane["y.py"]
    finally:
        c._follow_kind = old


def test_r877_r20_symlink_escape_fails_closed():
    import tempfile

    with tempfile.TemporaryDirectory() as out:
        with open(os.path.join(out, "x.py"), "w") as fh:
            fh.write("X = 1\n")
        # B11: scripts/esc.py → a file outside the repo
        derived, lane = _r20_derive(
            "python3 scripts/esc.py", {}, {"esc.py": os.path.join(out, "x.py")}
        )
        assert derived is None and lane["other.py"]
    # a link that stays inside scripts/ adds its target (same execution)
    derived, lane = _r20_derive(
        "python3 scripts/alias.py",
        {"real.py": "X = 1\n"},
        {"alias.py": "scripts/real.py"},
    )
    assert derived is not None and lane["real.py"] and lane["alias.py"]


def _r877_ac1_holds(ws, root):
    """AC1's claim under the derivation `ws`: the write-holding workflow's
    script and its import are derived (hence lane); the read-only one's is not."""
    derived = ws(root)
    return (
        derived is not None
        and "scripts/impact_x.py" in derived
        and "scripts/helper_z.py" in derived
    )


def test_r877_ac1_script_of_write_holding_workflow_is_lane():
    import tempfile

    with tempfile.TemporaryDirectory() as d:
        _r877_repo(d, {"cth-impact.yml": R877_WRITE_WF})
        assert _r877_ac1_holds(c.workflow_scripts, d)
        # the script, and the module it imports, each alone are lane
        assert c.touches_lane(["scripts/impact_x.py"], root=d)
        assert c.touches_lane(["scripts/helper_z.py"], root=d)
        assert not c.touches_lane(["scripts/other.py"], root=d)
        # every power form the backstop knows makes the follow fire (one test)
        for grant in (
            "permissions: write-all\n",
            "permissions:\n  contents: write\n",
            "permissions:\n  id-token: write\n",
            "jobs:\n  a:\n    permissions:\n      actions: write\n"
            "    steps:\n      - run: python3 scripts/impact_x.py\n",
            "env:\n  T: ${{ secrets.PAT }}\n",
            "run: gh pr merge 1\n",
            "run: gh api repos/x/y\n",
            "{bad yaml: [\n",  # unparseable → power (fail closed)
        ):
            with tempfile.TemporaryDirectory() as e:
                _r877_repo(e, {"w.yaml": grant + "# scripts/impact_x.py\n"})
                assert c.touches_lane(["scripts/impact_x.py"], root=e), grant
    # end to end on the real judging copy: pure_housekeeping is False
    assert not c.pure_housekeeping(
        ["housekeeping"], ["scripts/check_cth_anchor_impact.py"]
    )


def test_r877_ac2_lane_only_mutant_is_killed():
    import tempfile

    mutant = _r877_mutant_lane_only()
    with tempfile.TemporaryDirectory() as d:
        _r877_repo(d, {"cth-impact.yml": R877_WRITE_WF})
        assert _r877_ac1_holds(c.workflow_scripts, d)
        assert not _r877_ac1_holds(mutant, d), "mutant survived (temp repo)"
    real = "scripts/check_cth_anchor_impact.py"
    assert real in c.workflow_scripts(c.REPO_ROOT)
    assert real not in mutant(c.REPO_ROOT), "mutant survived (real repo)"


def test_r877_ac3_read_only_workflow_script_stays_housekeeping():
    import tempfile

    with tempfile.TemporaryDirectory() as d:
        _r877_repo(
            d,
            {
                "lint.yml": R877_READ_WF,
                # GITHUB_TOKEN and the one exempt scope are not power either
                "scan.yml": (
                    "name: scan\non: pull_request\npermissions:\n"
                    "  contents: read\n  security-events: write\n"
                    "env:\n  T: ${{ secrets.GITHUB_TOKEN }}\n"
                    "jobs:\n  a:\n    runs-on: ubuntu-latest\n"
                    "    steps:\n      - run: python3 scripts/other.py\n"
                ),
            },
        )
        derived = c.workflow_scripts(d)
        assert derived is not None
        assert "scripts/lint_ro.py" not in derived, derived
        assert "scripts/other.py" not in derived, derived
        assert not c.touches_lane(["scripts/lint_ro.py"], root=d)
        assert not c.touches_lane(["scripts/other.py"], root=d)
    # the same edit judged against the real repo stays pure housekeeping
    assert c.pure_housekeeping(["housekeeping"], ["scripts/tenancy_xref_linter.py"])


def test_r877_ac4_real_repo_cth_anchor_impact_script_is_lane():
    wf = os.path.join(REPO, c.WF_DIR, "cth-anchor-impact.yml")
    text = open(wf, encoding="utf-8").read()
    assert c._text_has_power(c.WF_DIR + "cth-anchor-impact.yml", text)
    assert "scripts/check_cth_anchor_impact.py" in text
    derived = c.workflow_scripts(c.REPO_ROOT)
    assert derived is not None
    assert "scripts/check_cth_anchor_impact.py" in derived
    assert c.touches_lane(["scripts/check_cth_anchor_impact.py"], root=c.REPO_ROOT)
    assert c.touches_lane(["scripts/check_cth_anchor_impact.py"])


def test_r877_unreadable_or_symlinked_workflow_fails_closed():
    import tempfile

    with tempfile.TemporaryDirectory() as d:
        _r877_repo(d, {"lint.yml": R877_READ_WF})
        assert c.workflow_scripts(d) is not None
        # any non-lane workflow that cannot be read → None → every scripts/ lane
        with open(os.path.join(d, c.WF_DIR, "bad.yml"), "wb") as fh:
            fh.write(b"\xff\xfe\x00bad")
        assert c.workflow_scripts(d) is None
        assert c.touches_lane(["scripts/other.py"], root=d)
    with tempfile.TemporaryDirectory() as d:
        # a symlinked workflow is power without judging its target
        _r877_repo(d, {})
        tgt = os.path.join(d, "ro.txt")
        with open(tgt, "w") as fh:
            fh.write(R877_READ_WF)
        os.symlink(tgt, os.path.join(d, c.WF_DIR, "link.yml"))
        assert "scripts/lint_ro.py" in c.workflow_scripts(d)
        # a link to an endless device is bounded-read → None, not a hang
        os.symlink("/dev/zero", os.path.join(d, c.WF_DIR, "zero.yml"))
        assert c.workflow_scripts(d) is None


# ---- #875: `merge authorized` split into its own required check ------------------
# AC1: `Merge-blocking boxes` leaves the merge-authorized box out (present, not
# ticked); AC2: `Beekeeper: merge authorized` (`--merge-authorized`) is red until
# it is `- [x]`.  Mutants are source substitutions of the real functions.

MA_VARIANTS = (
    "Merge authorized (beekeeper; QBP lane)",  # tier-2 / tier-3 templates
    "merge authorized",  # PR #828 shape
    "Merge authorised",  # British spelling (nil-variant fixture above)
    "merge-authorized",  # the label spelling
    "**Merge authorized** (beekeeper)",  # emphasis
    "Mer\u200bge author\u200bized",  # zero-width inside words
    "ＭＥＲＧＥ ＡＵＴＨＯＲＩＺＥＤ",  # fullwidth → NFKC
)
HVR_TICKED = NO_BK_BOXES + "- [x] Human Visual Review (beekeeper)\n"
T2 = (["tier-2-review"], ["src/x.py"])
T3 = (["tier-3-review"], ["proofs/a.lean"])


def _ma_body(box, mark=" "):
    return HVR_TICKED + f"- [{mark}] {box}\n"


def _ma(body, labels=None, changed=None, *flags):
    """The `Beekeeper: merge authorized` verdict via the CLI (scoped if given)."""
    if labels is None:
        return run(body, "--merge-authorized", *flags)
    import tempfile

    with tempfile.NamedTemporaryFile("w", suffix=".txt", delete=False) as fh:
        fh.write("\n".join(changed) + "\n")
        path = fh.name
    try:
        return run(
            body,
            "--merge-authorized",
            f"--labels={','.join(labels)}",
            f"--changed-file={path}",
            *flags,
        )
    finally:
        os.unlink(path)


def _inproc(fn, body, labels=None, changed=None):
    import contextlib
    import io

    with contextlib.redirect_stdout(io.StringIO()):
        return fn(body, labels=labels, changed=changed)


def _mutant(fn_name, cut, repl, tag):
    """Source-substitution mutant of `fn_name` (exactly one `cut` replaced)."""
    import inspect
    import textwrap

    src = textwrap.dedent(inspect.getsource(getattr(c, fn_name)))
    assert src.count(cut) == 1, (fn_name, cut)
    ns = dict(c.__dict__)
    exec(compile(src.replace(cut, repl), f"<mutant-875-{tag}>", "exec"), ns)
    return ns[fn_name]


# -- AC1 ---------------------------------------------------------------------------


def _ac1_variants_hold(check_fn):
    for box in MA_VARIANTS:
        for labels, changed in (T2, T3):
            rc = _inproc(check_fn, _ma_body(box), labels, changed)
            assert rc == 0, (box, labels, rc)


def test_875_ac1_merge_authorized_box_left_out_every_variant():
    for box in MA_VARIANTS:
        assert c.is_merge_authorized_box(box), box
        r = _scoped(_ma_body(box), *T2)
        assert r.returncode == 0, (box, r.stdout)
        assert "SPLIT (judged by `Beekeeper: merge authorized`" in r.stdout, r.stdout
        assert "::error::" not in r.stdout and c.MA_CHECK in r.stdout, r.stdout
    _ac1_variants_hold(c.check)


def test_875_ac1_mutant_box_included_again_is_killed():
    mut = _mutant(
        "check",
        "unticked = [t for t in unticked if not is_merge_authorized_box(t)]",
        "pass",
        "ac1",
    )
    try:
        _ac1_variants_hold(mut)
        killed = False
    except AssertionError:
        killed = True
    assert killed, "AC1 mutant (merge-authorized box counted again) survived"


def test_875_ac1_hvr_must_still_be_ticked():
    body = (
        NO_BK_BOXES + "- [ ] Human Visual Review (beekeeper)\n- [ ] merge authorized\n"
    )
    r = _scoped(body, *T2)
    assert r.returncode == 1, r.stdout
    errs = [ln for ln in r.stdout.splitlines() if ln.startswith("::error::")]
    assert len(errs) == 1 and "Human Visual Review" in errs[0], errs


def test_875_ac1_merge_authorized_box_must_still_be_present():
    for labels, changed in (T2, T3):
        r = _scoped(HVR_TICKED, labels, changed)
        assert r.returncode == 1, r.stdout
        assert (
            "required beekeeper box missing: Merge authorized (beekeeper; QBP lane)"
            in r.stdout
        ), r.stdout


def test_875_ac1_combined_hvr_box_is_not_split():
    body = NO_BK_BOXES + "- [ ] HVR + merge authorized (beekeeper)\n"
    assert not c.is_merge_authorized_box("HVR + merge authorized (beekeeper)")
    r = _scoped(body, *T2)
    assert (
        r.returncode == 1 and "unticked merge-blocking box: HVR" in r.stdout
    ), r.stdout


def test_875_ac1_other_boxes_stay_counted():
    for box in ("Merge-blocking boxes green", "Red Team review", "merge when ready"):
        r = _scoped(
            _ma_body("Merge authorized (beekeeper; QBP lane)") + f"- [ ] {box}\n", *T2
        )
        assert r.returncode == 1 and f"unticked merge-blocking box: {box}" in r.stdout
        assert "unticked merge-blocking box: Merge authorized" not in r.stdout, r.stdout


def test_875_ac1_pure_housekeeping_plain_tier1_and_unscoped_unchanged():
    body = _ma_body("Merge authorized (beekeeper; QBP lane)")
    for r in (
        _scoped(body, HK, ["scripts/x.py"]),  # pure housekeeping
        _scoped(body, ["tier-1-review"], ["docs/x.md"]),  # plain Tier 1
        run(body),  # no scope inputs
    ):
        assert r.returncode == 1, r.stdout
        assert "unticked merge-blocking box: Merge authorized" in r.stdout, r.stdout
        assert "SPLIT" not in r.stdout, r.stdout


# -- AC2 ---------------------------------------------------------------------------


def _ac2_rows_hold(fn):
    """(body, labels, changed, want) rows the AC2 verdict must get right."""
    rows = []
    for box in MA_VARIANTS:
        rows += [
            (_ma_body(box, "x"), *T2, 0),
            (_ma_body(box, " "), *T2, 1),
            (_ma_body(f"~~{box}~~ ⊘ n/a", " "), *T2, 1),  # nil'd = NOT authorized
        ]
    rows += [
        (_ma_body("~~Merge authorized~~", " "), *T3, 1),  # whole text struck
        (HVR_TICKED, *T2, 1),  # missing
        (_ma_body("Merge authorized", "x") + "- [ ] merge authorised\n", *T2, 1),
        (_ma_body("Merge authorized", "x") + "- [x] merge-authorized\n", *T3, 0),
        (NO_BK_BOXES + "- [x] HVR + merge authorized\n", *T2, 0),  # combined, ticked
        (NO_BK_BOXES + "- [ ] HVR + merge authorized\n", *T2, 1),
        (_ma_body("Merge authorized", " "), HK, ["scripts/x.py"], 0),  # not required
        (_ma_body("Merge authorized", " "), ["tier-1-review"], ["docs/x.md"], 0),
        (_ma_body("Merge authorized", " "), ["tier-1-review"], ["paper/a.tex"], 1),
        (_ma_body("Merge authorized", " "), HK, ["proofs/a.lean"], 1),
        (_ma_body("Merge authorized", " "), None, None, 1),  # unscoped: fail closed
        (_ma_body("Merge authorized", "x"), None, None, 0),
    ]
    for body, labels, changed, want in rows:
        got = _inproc(fn, body, labels, changed)
        assert got == want, (body, labels, changed, got, want)


def test_875_ac2_red_until_the_box_is_ticked():
    _ac2_rows_hold(c.check_merge_authorized)
    r = _ma(_ma_body("Merge authorized (beekeeper; QBP lane)"), *T2)
    assert r.returncode == 1, r.stdout
    assert (
        "::error::Beekeeper: merge authorized: box unticked: Merge authorized"
        in r.stdout
    ), r.stdout
    r = _ma(_ma_body("Merge authorized (beekeeper; QBP lane)", "x"), *T2)
    assert (
        r.returncode == 0
        and "::notice::Beekeeper: merge authorized: authorized" in (r.stdout)
    ), (r.stdout)


def test_875_ac2_nil_is_not_an_authorization():
    for box in (
        "~~Merge authorized (beekeeper; QBP lane)~~ ⊘ x",
        "~~merge authorized~~",
    ):
        r = _ma(_ma_body(box), *T3)
        assert r.returncode == 1 and "not an authorization" in r.stdout, r.stdout


def test_875_ac2_pure_housekeeping_is_green_not_required():
    r = _ma(_ma_body("~~Merge authorized~~ ⊘ pure housekeeping"), HK, ["scripts/x.py"])
    assert r.returncode == 0, r.stdout
    assert "::notice::Beekeeper: merge authorized: not required" in r.stdout, r.stdout
    assert "pure housekeeping" in r.stdout, r.stdout
    r = _ma(NO_BK_BOXES, ["tier-1-review"], ["docs/x.md"])
    assert r.returncode == 0 and "plain Tier 1" in r.stdout, r.stdout


def test_875_ac2_absent_region_follows_merge_blocking_boxes():
    assert _ma(ABSENT, *T2).returncode == 0  # #781 warn-only policy
    assert "::warning::" in _ma(ABSENT, *T2).stdout
    assert _ma(ABSENT, *T2, "--absent-blocks").returncode == 1
    assert _ma(ABSENT, *T3).returncode == 1  # theory PR: red, as Merge-blocking boxes


def test_875_ac2_mutant_nil_counts_as_authorized_is_killed():
    mut = _mutant(
        "check_merge_authorized",
        'ticked = [t for t in res["ticked"] if MA_BOX_RE.search(_norm(t))]',
        'ticked = [t for t in res["ticked"] + res["nil"] if MA_BOX_RE.search(_norm(t))]'
        "\n    res['nil'] = []",
        "ac2-nil",
    )
    try:
        _ac2_rows_hold(mut)
        killed = False
    except AssertionError:
        killed = True
    assert killed, "AC2 mutant (nil'd box counted as authorized) survived"


def test_875_ac2_mutant_any_ticked_box_suffices_is_killed():
    mut = _mutant(
        "check_merge_authorized",
        "if unticked or nil or not ticked:",
        "if not ticked:",
        "ac2-any",
    )
    try:
        _ac2_rows_hold(mut)
        killed = False
    except AssertionError:
        killed = True
    assert killed, "AC2 mutant (one ticked box hides an unticked one) survived"


PRE875_SHA = "657d5d1"  # master just before #875 (PR #887's base)


def _split_bodies():
    boxes = (
        "",
        "- [ ] Merge authorized (beekeeper; QBP lane)\n",
        "- [x] Merge authorized (beekeeper; QBP lane)\n",
        "- [ ] ~~Merge authorized~~ ⊘ pure housekeeping\n",
        "- [x] merge authorized\n- [ ] merge-authorized\n",
        "- [ ] HVR + merge authorized\n",
        "* [ ] Merge authorized\n",  # `*` list marker
        "+ [x] Merge authorized\n",  # `+` list marker
        "1. [ ] Merge authorized\n",  # ordered marker: not a box to either parser
        # a box after a closer is informational
        "Informational (non-blocking):\n- [ ] Merge authorized\n",
        "- [x] Merge authorized\nInformational (non-blocking):\n- [ ] merge authorized\n",
    )
    hvr = (
        "",
        "- [x] Human Visual Review (beekeeper)\n",
        "- [ ] Human Visual Review\n",
        "* [x] Human Visual Review\n",
    )
    bodies = [NO_BK_BOXES + h + b for b in boxes for h in hvr]
    # two §2.2 regions (label + sentinel), the beekeeper's boxes in the second
    for ma in (" ", "x"):
        bodies.append(
            "Sign-off required (merge-blocking):\n- [x] Red Team review\n\n"
            "## Notes\nprose\n\n<!-- merge-blocking -->\n"
            "- [x] Human Visual Review (beekeeper)\n"
            f"- [{ma}] Merge authorized (beekeeper; QBP lane)\n<!-- /merge-blocking -->\n"
        )
    return bodies


SPLIT_SCOPES = (
    T2,
    T3,
    (HK, ["scripts/x.py"]),
    (["tier-1-review"], ["docs/x.md"]),
    (None, None),
)


@contextlib.contextmanager
def _memo_lane(*globs):
    """Memoise each judge's own `touches_lane` per changed-file list (the lane
    derivation reads the repo; the inputs here never change), then restore it.
    Each judge keeps its OWN derivation (old tree vs new tree)."""
    reals = [g["touches_lane"] for g in globs]

    def cached(real):
        cache = {}

        def f(changed, *a, **k):
            key = tuple(changed)
            if key not in cache:
                cache[key] = real(changed, *a, **k)
            return cache[key]

        return f

    for g, real in zip(globs, reals):
        g["touches_lane"] = cached(real)
    try:
        yield
    finally:
        for g, real in zip(globs, reals):
            g["touches_lane"] = real


def _split_equivalence_holds(old_check):
    with _memo_lane(c.__dict__, old_check.__globals__):
        _split_equivalence_rows(old_check)


def _split_equivalence_rows(old_check):
    for body in _split_bodies():
        for labels, changed in SPLIT_SCOPES:
            new = (
                _inproc(c.check, body, labels, changed) == 0
                and _inproc(c.check_merge_authorized, body, labels, changed) == 0
            )
            was = _inproc(old_check, body, labels, changed) == 0
            if labels is None:
                # unscoped (never in CI since #835): the AC2 verdict fails
                # closed on a MISSING box, so the pair is only ever stricter
                assert was or not new, (body, new, was)
            else:
                assert new == was, (body, labels, changed, new, was)


def test_875_split_blocks_exactly_what_the_one_check_blocked():
    """Both verdicts green ⇔ the pre-#875 `Merge-blocking boxes` green, with the
    AC1 mutant standing in for the pre-#875 check (runs everywhere, CI included).
    The split moves the last tick, it drops nothing.  Unscoped runs: the pair is
    never looser (AC2 fails closed on a missing box)."""
    old = _mutant(
        "check",
        "unticked = [t for t in unticked if not is_merge_authorized_box(t)]",
        "pass",
        "pre875",
    )
    _split_equivalence_holds(old)


def _skip(reason):
    """pytest skip under pytest; under the plain-script runner (the judge's
    self-test) print SKIP and let the caller return."""
    if "pytest" in sys.modules:
        sys.modules["pytest"].skip(reason)
    _SKIPPED.append(reason)  # counted in the plain runner's summary line
    print(f"SKIP: {reason}")


_SKIPPED: list = []


def _load_pre875_check(tmp):
    """`check` from the REAL pre-#875 tree (git archive of PRE875_SHA: scripts,
    workflows, lane docs) loaded in isolation, or None when history is absent
    (a shallow CI checkout)."""
    import importlib.util
    import tarfile
    import io

    r = subprocess.run(
        [
            "git",
            "-C",
            REPO,
            "archive",
            "--format=tar",
            PRE875_SHA,
            "scripts",
            ".github",
            "docs/workflows",
        ],
        capture_output=True,
    )
    if r.returncode != 0:
        return None
    with tarfile.open(fileobj=io.BytesIO(r.stdout)) as tf:
        tf.extractall(tmp)
    sdir = os.path.join(tmp, "scripts")
    saved = {k: sys.modules.get(k) for k in ("pr_merge_blocking_boxes",)}
    saved_path = list(sys.path)
    try:
        mods = {}
        for name in ("pr_merge_blocking_boxes", "merge_blocking_check"):
            spec = importlib.util.spec_from_file_location(
                name if name == "pr_merge_blocking_boxes" else "mbc_pre875",
                os.path.join(sdir, name + ".py"),
            )
            mod = importlib.util.module_from_spec(spec)
            if name == "pr_merge_blocking_boxes":
                sys.modules[name] = mod  # the old check imports the OLD parser
            spec.loader.exec_module(mod)
            mods[name] = mod
        old = mods["merge_blocking_check"]
        assert not hasattr(old, "check_merge_authorized"), "not the pre-#875 code"
        assert old.REPO_ROOT == os.path.realpath(tmp) or old.REPO_ROOT == tmp
        return old.check
    finally:
        for k, v in saved.items():
            if v is None:
                sys.modules.pop(k, None)
            else:
                sys.modules[k] = v
        sys.path[:] = saved_path


def test_875_f5_split_matches_the_real_pre875_code():
    """F5 (Red Team, PR #887): the same equivalence against the REAL pre-#875
    check (`git archive 657d5d1`), not a mutant of the new one."""
    import tempfile

    with tempfile.TemporaryDirectory() as tmp:
        old = _load_pre875_check(tmp)
        if old is None:
            _skip(f"pre-#875 commit {PRE875_SHA} not in this clone (shallow checkout)")
            return
        _split_equivalence_holds(old)
        # and the mutant really is the pre-#875 check on every row (scoped)
        mut = _mutant(
            "check",
            "unticked = [t for t in unticked if not is_merge_authorized_box(t)]",
            "pass",
            "pre875b",
        )
        with _memo_lane(old.__globals__, mut.__globals__, c.__dict__):
            for body in _split_bodies():
                for labels, changed in SPLIT_SCOPES:
                    assert _inproc(old, body, labels, changed) == _inproc(
                        mut, body, labels, changed
                    ), (body, labels)


def test_875_f5_mutant_equivalence_catches_a_dropped_box():
    """The equivalence is not vacuous: a 'new' pair that never asks for the
    merge-authorized tick (AC2 always green) must break it."""
    real = c.check_merge_authorized
    c.check_merge_authorized = lambda *a, **k: 0
    try:
        old = _mutant(
            "check",
            "unticked = [t for t in unticked if not is_merge_authorized_box(t)]",
            "pass",
            "pre875c",
        )
        try:
            _split_equivalence_holds(old)
            killed = False
        except AssertionError:
            killed = True
    finally:
        c.check_merge_authorized = real
    assert killed, "mutant (AC2 always green) survived the equivalence"


def _judge_jobs():
    import yaml

    jobs = yaml.safe_load(open(WORKFLOW, encoding="utf-8"))["jobs"]
    return jobs, ("merge-blocking-boxes", "beekeeper-merge-authorized")


def test_875_ac2_job_wiring_reads_the_judge_from_base():
    jobs, judges = _judge_jobs()
    job = jobs["beekeeper-merge-authorized"]
    assert job["name"] == "Beekeeper: merge authorized" == c.MA_CHECK, job["name"]
    steps = job["steps"]
    base_co = [s for s in steps if s.get("with", {}).get("path") == "base"]
    assert len(base_co) == 1, steps
    assert base_co[0]["with"]["ref"] == "${{ github.event.pull_request.base.sha }}"
    sel = [s for s in steps if s.get("id") == "src"][0]["run"]
    assert "SEL=base/scripts/merge_blocking_verdict_source.py" in sel, sel
    verdict = steps[-1]
    assert verdict["env"]["SRC_DIR"] == "${{ steps.src.outputs.dir }}", verdict
    assert (
        'python3 -I "$SRC_DIR/scripts/merge_blocking_check.py" --merge-authorized '
        '--body-file /tmp/body.md ${SCOPE:+"--labels=$LABELS" '
        "--changed-file=/tmp/changed.txt --head-root=.}" in verdict["run"]
    ), verdict["run"]
    # bootstrap: a pre-#875 base passes with a warning (its Merge-blocking boxes
    # still counts the box), never runs a head copy
    assert (
        "grep -q -- '--merge-authorized' \"$SRC_DIR/scripts/merge_blocking_check.py\""
        in (verdict["run"])
    ), verdict["run"]
    # the same scope + PyYAML steps as the Merge-blocking boxes job
    assert [s.get("name") for s in steps[:-1]] == [
        s.get("name") for s in jobs["merge-blocking-boxes"]["steps"][:-1]
    ]
    assert [s.get("run") for s in steps[:-1]] == [
        s.get("run") for s in jobs["merge-blocking-boxes"]["steps"][:-1]
    ]


_PY_CALL_RE = re.compile(r"(?<![\w./-])python[0-9.]*(?![\w.-])((?:[ \t]+\S+){0,2})")
_JUDGE_TARGETS = ('"$SRC_DIR/', "$SRC_DIR/", '"$SEL"', "$SEL", "base/")
# head-relative imports / exec other than a python call: env-driven import paths,
# installs, sourcing scripts, moving the cwd
_HEAD_EXEC_RE = re.compile(
    r"PYTHON(?:PATH|HOME|STARTUP|USERBASE)|\bpip[0-9.]*\b"
    r"|(?:^|[;&|(]|\bthen|\bdo)[ \t]*(?:source|\.)[ \t]+\S"  # sourcing a script
    r"|\b(?:cd|pushd)\s",
    re.M,
)


def _judge_head_code_violations(jobs, judges):
    """(job, problem) for every judge-job step that could run HEAD code (#875 F1).

    Every python call must start `python3 -I` (isolated: neither the cwd — the head
    checkout — nor the script dir on sys.path, PYTHON* env ignored), then either
    `-c` or a judge-side target ($SRC_DIR / the base selector / base/).  No `-m`,
    no other flag first, and no PYTHONPATH / pip / source / cd anywhere in the job.
    """
    bad = []
    for jid in judges:
        for st in jobs[jid]["steps"]:
            run_ = st.get("run", "")
            for m in _PY_CALL_RE.finditer(run_):
                args = m.group(1).split()
                if not args or args[0] != "-I":
                    bad.append((jid, f"python call without -I: {m.group(0).strip()}"))
                    continue
                nxt = args[1] if len(args) > 1 else ""
                if not (nxt == "-c" or nxt.startswith(_JUDGE_TARGETS)):
                    bad.append(
                        (jid, f"python target not judge-side: {m.group(0).strip()}")
                    )
            if _HEAD_EXEC_RE.search(run_):
                bad.append((jid, f"head-relative exec/import form in: {run_[:80]!r}"))
            for k in st.get("env", {}) or {}:
                if str(k).upper().startswith("PYTHON"):
                    bad.append((jid, f"env {k}"))
        for k in jobs[jid].get("env", {}) or {}:
            if str(k).upper().startswith("PYTHON"):
                bad.append((jid, f"job env {k}"))
    return bad


def test_875_no_judge_job_runs_head_code():
    jobs, judges = _judge_jobs()
    assert _judge_head_code_violations(jobs, judges) == []
    # not vacuous: both judge jobs call python, all of them isolated
    for jid in judges:
        runs = " ".join(st.get("run", "") for st in jobs[jid]["steps"])
        assert runs.count("python3 -I ") >= 4, (jid, runs.count("python3 -I "))


def test_875_f1_mutant_pre_fix_pyyaml_step_is_killed():
    """The pre-fix step `python3 -c 'import yaml'` (cwd = head checkout, so a PR's
    top-level yaml.py would run on the judge runner) must be rejected."""
    import copy

    jobs, judges = _judge_jobs()
    for jid in judges:
        for old, new in (
            ("python3 -I -c 'import yaml'", "python3 -c 'import yaml'"),
            (
                'python3 -I "$SRC_DIR/scripts/merge_blocking_check.py"',
                'python3 "$SRC_DIR/scripts/merge_blocking_check.py"',
            ),
            ('python3 -I "$SEL"', "python3 -I -m merge_blocking_verdict_source"),
            ("set -euo pipefail", "set -euo pipefail; export PYTHONPATH=."),
        ):
            mut = copy.deepcopy(jobs)
            hit = False
            for st in mut[jid]["steps"]:
                if old in st.get("run", ""):
                    st["run"] = st["run"].replace(old, new)
                    hit = True
            assert hit, (jid, old)
            assert _judge_head_code_violations(mut, judges), (jid, new)


# ---- #875 N1 (Red Team round 2, PR #887): ALLOWLIST PIN of both judge jobs ------
# The denylist above (`_judge_head_code_violations`) is a second layer only: it
# cannot see an absolute interpreter path, `..` traversal, `-c 'exec(open(…))'`,
# bash/sh/make/./ of a head file, BASH_ENV / LD_PRELOAD via $GITHUB_ENV or `env:`,
# a local or setup-python action, or `shell: python`.  The pin below holds the
# EXACT text of every step of both judge jobs (and the workflow's trigger,
# permissions, concurrency and top-level keys), so ANY edit to a judge job fails
# here until the pin is updated in the same visible diff.
#
# REVIEWER DUTY when JUDGE_PIN changes: re-read every changed step for head code
# (the judge's cwd is the PR HEAD checkout): any interpreter / shell / make /
# ./ call of a head path, `..` out of base/ or $SRC_DIR, exec/runpy/import of a
# cwd file, env that a shell or the loader reads (BASH_ENV, ENV, LD_*, PYTHON*),
# writes to $GITHUB_ENV / $GITHUB_PATH, any `uses:` other than actions/checkout,
# any `shell:`, `working-directory:` or `continue-on-error:`.
# Pin history: 2026-12-22 Gemini t2 on PR #887 — two step names quoted so YAML no
# longer cuts them at ` #838` (cosmetic display-name change only; no run text,
# env, uses or with changed).
# Regenerate: python3 -c 'import sys; sys.path.insert(0, "scripts");
#   import test_merge_blocking_check as t, json;
#   print(json.dumps(t._judge_pin_view(), indent=1, ensure_ascii=False, sort_keys=True))'

JUDGE_STEP_KEYS = frozenset({"name", "id", "if", "run", "env", "uses", "with"})
JUDGE_JOB_KEYS = frozenset({"name", "runs-on", "steps"})
JUDGE_CHECKOUT = "actions/checkout@v4"
# R3-1/R3-2 (Red Team round 3, PR #887): the exact step env keys and checkout
# shapes the judge jobs use today (checked against the workflow), and run-text
# markers that hand the runner's environment to later steps.
# R4-1 (Red Team round 4): the env VALUES are structural too — each key has one
# fixed expression in both judge jobs today (checked against the workflow), and
# e.g. `SRC_DIR: .` on the verdict step would make the HEAD copy the judge.
JUDGE_ENV = {
    "GH_TOKEN": "${{ github.token }}",
    "PR": "${{ github.event.pull_request.number }}",
    "REPO": "${{ github.repository }}",
    "SRC_DIR": "${{ steps.src.outputs.dir }}",
    "SCOPE": "${{ steps.scope.outputs.supported }}",
    "LABELS": "${{ steps.scope.outputs.labels }}",
}
JUDGE_ENV_KEYS = frozenset(JUDGE_ENV)
# R4-1: the base-selector step (`id: src`) run, exactly — its `--base base` is
# what keeps the judge on the base checkout.
JUDGE_SELECTOR_RUN = (
    "set -euo pipefail\n"
    "SEL=base/scripts/merge_blocking_verdict_source.py\n"
    '[ -f "$SEL" ] || { echo "::error::base selector missing — refusing to run a head '
    'copy"; exit 1; }\n'
    'python3 -I "$SEL" --base base --head .\n'
)
JUDGE_BASE_WITH = {"path": "base", "ref": "${{ github.event.pull_request.base.sha }}"}
JUDGE_RUN_MARKERS_RE = re.compile(r"GITHUB_ENV|GITHUB_PATH|BASH_ENV|LD_")
JUDGE_VERDICT_CALL = {
    "merge-blocking-boxes": 'python3 -I "$SRC_DIR/scripts/merge_blocking_check.py" --body-file',
    "beekeeper-merge-authorized": 'python3 -I "$SRC_DIR/scripts/merge_blocking_check.py"'
    " --merge-authorized --body-file",
}


def _judge_pin_view(wf=None):
    """Canonical, diff-friendly view: workflow header + both judge jobs, every
    `run:` split into lines."""
    import copy

    import yaml

    if wf is None:
        wf = yaml.safe_load(open(WORKFLOW, encoding="utf-8"))
    wf = copy.deepcopy(wf)
    jobs, judges = wf["jobs"], ("merge-blocking-boxes", "beekeeper-merge-authorized")
    view = {
        "top_level_keys": sorted(str(k) for k in wf),
        "name": wf.get("name"),
        "on": wf.get("on", wf.get(True)),
        "permissions": wf.get("permissions"),
        "concurrency": wf.get("concurrency"),
        "job_ids": sorted(jobs),
        "jobs": {},
    }
    for jid in judges:
        job = jobs.get(jid)
        if isinstance(job, dict):
            for st in job.get("steps") or []:
                if isinstance(st, dict) and isinstance(st.get("run"), str):
                    st["run"] = st["run"].split("\n")
        view["jobs"][jid] = job
    return view


def _judge_pin_violations(wf=None):
    """None when both judge jobs pass the structural allowlist AND match JUDGE_PIN
    exactly; else a readable report (unified diff of the canonical view).

    Two layers, different strengths:
      * JUDGE_PIN is a REVIEW TRIPWIRE, not enforcement: under `pull_request` the
        PR can edit the workflow and the pin together.  What it guarantees is that
        any judge-job edit shows up as a JUDGE_PIN diff for the reviewer.
      * The structural allowlist holds even after a blind pin regeneration: job
        and step keys, `uses:` (checkout only), the two checkouts' exact shapes,
        step env keys AND values (R4-1), the exact selector run, workflow/job-level
        env/defaults, the named run-text
        markers (GITHUB_ENV / GITHUB_PATH / BASH_ENV / LD_) and the verdict step
        (no `if:`, the isolated judge call).  It cannot judge free `run:` text —
        that is the reviewer's job when the pin changes."""
    import difflib

    view = _judge_pin_view(wf)
    problems = []
    for jid, job in view["jobs"].items():
        if not isinstance(job, dict):
            problems.append(f"{jid}: job missing")
            continue
        extra = set(job) - JUDGE_JOB_KEYS
        if extra:
            problems.append(f"{jid}: job keys beyond the allowlist: {sorted(extra)}")
        for i, st in enumerate(job.get("steps") or []):
            extra = set(st) - JUDGE_STEP_KEYS
            if extra:
                problems.append(
                    f"{jid} step {i}: keys beyond the allowlist: {sorted(extra)}"
                )
            if "uses" in st and st["uses"] != JUDGE_CHECKOUT:
                problems.append(
                    f"{jid} step {i}: uses {st['uses']!r} (only {JUDGE_CHECKOUT})"
                )
            for k, v in (
                (st.get("env") or {}).items() if isinstance(st.get("env"), dict) else ()
            ):
                if k in JUDGE_ENV and v != JUDGE_ENV[k]:
                    problems.append(
                        f"{jid} step {i}: env {k}={v!r} (only {JUDGE_ENV[k]!r})"
                    )
            if st.get("id") == "src":
                sel = st.get("run")
                sel = "\n".join(sel) if isinstance(sel, list) else str(sel or "")
                if sel != JUDGE_SELECTOR_RUN:
                    problems.append(
                        f"{jid} step {i}: selector run differs from JUDGE_SELECTOR_RUN"
                    )
            env_extra = set(st.get("env") or {}) - JUDGE_ENV_KEYS
            if env_extra or not isinstance(st.get("env") or {}, dict):
                problems.append(
                    f"{jid} step {i}: env keys beyond the allowlist: {sorted(env_extra)}"
                )
            run_text = st.get("run")
            run_text = (
                "\n".join(run_text)
                if isinstance(run_text, list)
                else str(run_text or "")
            )
            mk = JUDGE_RUN_MARKERS_RE.findall(run_text)
            if mk:
                problems.append(f"{jid} step {i}: run text names {sorted(set(mk))}")
        steps = job.get("steps") or []
        if [st.get("id") for st in steps].count("src") != 1:
            problems.append(f"{jid}: exactly one `id: src` selector step required")
        checkouts = [i for i, st in enumerate(steps) if "uses" in st]
        if checkouts != [0, 1]:
            problems.append(
                f"{jid}: checkout steps at {checkouts} (only steps 0 and 1)"
            )
        if steps and "with" in steps[0]:
            problems.append(
                f"{jid} step 0 (head checkout): `with:` {steps[0]['with']!r} not allowed"
            )
        if len(steps) > 1 and steps[1].get("with") != JUDGE_BASE_WITH:
            problems.append(
                f"{jid} step 1 (base checkout): with {steps[1].get('with')!r} != {JUDGE_BASE_WITH!r}"
            )
        if steps:
            last = steps[-1]
            last_run = last.get("run")
            last_run = (
                "\n".join(last_run)
                if isinstance(last_run, list)
                else str(last_run or "")
            )
            if "if" in last:
                problems.append(f"{jid}: verdict step carries `if: {last['if']}`")
            if JUDGE_VERDICT_CALL.get(jid, "\0") not in last_run:
                problems.append(
                    f"{jid}: verdict step does not run {JUDGE_VERDICT_CALL.get(jid)!r}"
                )
    for k in ("env", "defaults"):
        if k in view["top_level_keys"]:
            problems.append(f"workflow-level `{k}:` reaches the judge jobs")
    dump = lambda v: json.dumps(v, indent=1, ensure_ascii=False, sort_keys=True)
    want, got = dump(JUDGE_PIN), dump(view)
    if want != got:
        diff = "\n".join(
            difflib.unified_diff(
                want.splitlines(),
                got.splitlines(),
                "JUDGE_PIN",
                "workflow",
                lineterm="",
            )
        )
        problems.append("judge jobs differ from JUDGE_PIN:\n" + diff)
    return "\n".join(problems) or None


def test_875_n1_judge_jobs_match_the_allowlist_pin():
    v = _judge_pin_violations()
    assert v is None, v + "\n(update JUDGE_PIN in the same diff; see REVIEWER DUTY)"
    # second layer stays: every python call isolated
    jobs, judges = _judge_jobs()
    assert _judge_head_code_violations(jobs, judges) == []


# Red Team's evade vectors (round 2, scratchpad evade.py) plus the obvious
# siblings: each inserted / applied to EITHER judge job must break the pin.
N1_EVADE_RUNS = (
    "/usr/bin/python3 scripts/evil.py",
    "PY=python3; $PY scripts/evil.py",
    "bash scripts/evil.sh",
    "sh ./evil.sh",
    "./scripts/evil",
    "python3 -I base/../scripts/evil.py",
    'python3 -I "$SRC_DIR/../scripts/evil.py"',
    "python3 -I -c 'import runpy; runpy.run_path(\"evil.py\")'",
    "python3 -I -c 'exec(open(\"evil.py\").read())'",
    'echo "BASH_ENV=./evil.sh" >> "$GITHUB_ENV"',
    'echo "LD_PRELOAD=./evil.so" >> "$GITHUB_ENV"',
    'echo "$PWD/scripts" >> "$GITHUB_PATH"',
    "make -f evil.mk",
    "python3 -I -m evil",
    "python3 -c 'import yaml'",
)
N1_EVADE_STEPS = (
    {"uses": "./.github/actions/evil"},
    {
        "uses": "actions/setup-python@v5",
        "with": {"python-version-file": ".python-version"},
    },
    {"name": "x", "shell": "python {0}", "run": "import yaml"},
    {"name": "x", "run": "echo hi", "env": {"BASH_ENV": "./evil.sh"}},
    {"name": "x", "run": "echo hi", "working-directory": "scripts"},
)


def _n1_mutants():
    """(label, mutated workflow dict, structural) for every evade vector × judge
    job.  `structural` = the structural layer alone must catch it (even after a
    blind JUDGE_PIN regeneration); False = free `run:` text, caught only by the
    pin diff (and, for python calls, the -I denylist)."""
    import copy

    import yaml

    wf = yaml.safe_load(open(WORKFLOW, encoding="utf-8"))
    out = []

    def add(label, m, structural):
        out.append((label, m, structural))

    for jid in ("merge-blocking-boxes", "beekeeper-merge-authorized"):
        for run_ in N1_EVADE_RUNS:
            marked = bool(JUDGE_RUN_MARKERS_RE.search(run_))
            for where in ("insert", "append-to-verdict"):
                m = copy.deepcopy(wf)
                steps = m["jobs"][jid]["steps"]
                if where == "insert":
                    steps.insert(-1, {"name": "x", "run": run_})
                else:  # hidden inside an existing, pinned step
                    steps[-1]["run"] = run_ + "\n" + steps[-1]["run"]
                add(f"{jid}/{where}: {run_}", m, marked)
        for st in N1_EVADE_STEPS:
            m = copy.deepcopy(wf)
            m["jobs"][jid]["steps"].insert(-1, copy.deepcopy(st))
            add(f"{jid}/step: {st}", m, True)
        # env / shell at job level, a continue-on-error verdict, a changed checkout
        for key, val in (
            ("env", {"BASH_ENV": "./evil.sh"}),
            ("defaults", {"run": {"shell": "python {0}"}}),
            ("container", "ubuntu"),
        ):
            m = copy.deepcopy(wf)
            m["jobs"][jid][key] = val
            add(f"{jid}/job {key}", m, True)
        m = copy.deepcopy(wf)
        m["jobs"][jid]["steps"][-1]["continue-on-error"] = True
        add(f"{jid}/continue-on-error verdict", m, True)
        # R3 (Red Team round 3, scratchpad evade3.py) — all structural
        r3 = (
            (
                "base checkout points at head",
                lambda st: st[1]["with"].__setitem__(
                    "ref", "${{ github.event.pull_request.head.sha }}"
                ),
            ),
            (
                "base checkout repository: evil/x",
                lambda st: st[1]["with"].__setitem__("repository", "evil/x"),
            ),
            (
                "head checkout path: base",
                lambda st: st[0].__setitem__("with", {"path": "base"}),
            ),
            (
                "verdict step env BASH_ENV",
                lambda st: st[-1]["env"].__setitem__("BASH_ENV", "./evil.sh"),
            ),
            (
                "existing step env LD_PRELOAD",
                lambda st: st[-2]["env"].__setitem__("LD_PRELOAD", "./x.so"),
            ),
            (
                "run writes $GITHUB_ENV",
                lambda st: st[-2].__setitem__(
                    "run", st[-2]["run"] + '\necho "X=1" >> "$GITHUB_ENV"'
                ),
            ),
            ("verdict if: false", lambda st: st[-1].__setitem__("if", "false")),
            # R4-1 (Red Team round 4)
            (
                "verdict env SRC_DIR: .",
                lambda st: st[-1]["env"].__setitem__("SRC_DIR", "."),
            ),
            (
                "GH_TOKEN swapped",
                lambda st: [
                    e["env"].__setitem__("GH_TOKEN", "${{ secrets.EVIL }}")
                    for e in st
                    if "GH_TOKEN" in (e.get("env") or {})
                ],
            ),
            (
                "selector run --base .",
                lambda st: [
                    e.__setitem__("run", e["run"].replace("--base base", "--base ."))
                    for e in st
                    if e.get("id") == "src"
                ],
            ),
            (
                "selector id renamed",
                lambda st: [
                    e.__setitem__("id", "src2") for e in st if e.get("id") == "src"
                ],
            ),
            (
                "LABELS value swapped",
                lambda st: st[-1]["env"].__setitem__("LABELS", "housekeeping"),
            ),
            ("verdict run: exit 0", lambda st: st[-1].__setitem__("run", "exit 0")),
            (
                "third checkout of attacker repo",
                lambda st: st.insert(
                    -1,
                    {
                        "uses": JUDGE_CHECKOUT,
                        "with": {"repository": "evil/x", "path": "base"},
                    },
                ),
            ),
        )
        for label, f in r3:
            m = copy.deepcopy(wf)
            f(m["jobs"][jid]["steps"])
            add(f"{jid}/R3 {label}", m, True)
    for key, val in (
        ("env", {"BASH_ENV": "./evil.sh"}),
        ("defaults", {"run": {"shell": "python {0}"}}),
    ):
        m = copy.deepcopy(wf)
        m[key] = val
        add(f"workflow {key}", m, True)
    m = copy.deepcopy(wf)
    m["on"] = {"pull_request_target": {"types": ["opened"]}}
    m.pop(True, None)
    add("trigger pull_request_target", m, False)
    m = copy.deepcopy(wf)
    m["permissions"] = {"contents": "write", "pull-requests": "write"}
    add("write permissions", m, False)
    return out


def test_875_n1_every_evade_vector_breaks_the_pin():
    """The pin as a REVIEW TRIPWIRE: every evade vector (round 2 + round 3) shows
    up as a JUDGE_PIN diff.  Not enforcement under `pull_request` (a PR can edit
    the workflow and the pin together); the structural test below is the layer
    that survives a blind regeneration."""
    muts = _n1_mutants()
    assert len(muts) >= 2 * (2 * len(N1_EVADE_RUNS) + len(N1_EVADE_STEPS)), len(muts)
    survivors = [label for label, wf, _ in muts if _judge_pin_violations(wf) is None]
    assert survivors == [], f"pin mutants SURVIVED: {survivors}"
    # and the report is readable: a unified diff naming the inserted text
    label, wf, _ = muts[0]
    assert "+" in _judge_pin_violations(wf) and "evil" in _judge_pin_violations(wf)


def test_875_n1_structural_allowlist_alone_catches_new_keys_and_actions():
    """After a BLIND pin regeneration (JUDGE_PIN rebuilt from each mutant, as if a
    reviewer waved the diff through), the structural layer alone must still catch
    every mutant marked structural: foreign actions, shell / working-directory /
    continue-on-error keys, job/workflow env and defaults, step env beyond the
    six keys or with any value other than its fixed expression (R4-1), the
    selector run (exact), any change to the two checkouts' shapes, GITHUB_ENV / GITHUB_PATH /
    BASH_ENV / LD_ in run text, and a verdict step with `if:` or without the
    isolated judge call.  It cannot judge free `run:` text (marked False)."""
    global JUDGE_PIN
    real = JUDGE_PIN
    caught, survivors = [], []
    try:
        for label, wf, structural in _n1_mutants():
            if not structural:
                continue
            JUDGE_PIN = json.loads(json.dumps(_judge_pin_view(wf)))
            (caught if _judge_pin_violations(wf) is not None else survivors).append(
                label
            )
    finally:
        JUDGE_PIN = real
    assert survivors == [], f"structural mutants SURVIVED a blind regen: {survivors}"
    # the six R3 vectors Red Team named, per judge job, are among the caught
    for jid in ("merge-blocking-boxes", "beekeeper-merge-authorized"):
        for name in (
            "verdict step env BASH_ENV",
            "base checkout repository: evil/x",
            "head checkout path: base",
            "run writes $GITHUB_ENV",
            "verdict if: false",
            "verdict run: exit 0",
            "verdict env SRC_DIR: .",
            "GH_TOKEN swapped",
            "selector run --base .",
        ):
            assert f"{jid}/R3 {name}" in caught, (jid, name)
        assert any("'env': {'BASH_ENV'" in x and jid in x for x in caught), jid
    assert _judge_pin_violations() is None  # the real workflow still passes


JUDGE_PIN = json.loads(r"""
{
 "concurrency": {
  "cancel-in-progress": true,
  "group": "merge-blocking-boxes-${{ github.event.pull_request.number }}"
 },
 "job_ids": [
  "beekeeper-merge-authorized",
  "merge-blocking-boxes",
  "merge-blocking-head-selftest"
 ],
 "jobs": {
  "beekeeper-merge-authorized": {
   "name": "Beekeeper: merge authorized",
   "runs-on": "ubuntu-latest",
   "steps": [
    {
     "uses": "actions/checkout@v4"
    },
    {
     "uses": "actions/checkout@v4",
     "with": {
      "path": "base",
      "ref": "${{ github.event.pull_request.base.sha }}"
     }
    },
    {
     "id": "src",
     "name": "Select the verdict source (base selector only — never a head script, F1 PR #838)",
     "run": [
      "set -euo pipefail",
      "SEL=base/scripts/merge_blocking_verdict_source.py",
      "[ -f \"$SEL\" ] || { echo \"::error::base selector missing — refusing to run a head copy\"; exit 1; }",
      "python3 -I \"$SEL\" --base base --head .",
      ""
     ]
    },
    {
     "env": {
      "SRC_DIR": "${{ steps.src.outputs.dir }}"
     },
     "if": "steps.src.outputs.source == 'base'",
     "name": "Self-test the base copy (the judge must pass its own fixtures before it judges)",
     "run": [
      "set -euo pipefail",
      "for t in test_pr_merge_blocking_boxes test_merge_blocking_check; do",
      "  if [ -f \"$SRC_DIR/scripts/$t.py\" ]; then",
      "    python3 -I \"$SRC_DIR/scripts/$t.py\"",
      "  else",
      "    echo \"::warning::$SRC_DIR/scripts/$t.py absent on the base — base self-test skipped\"",
      "  fi",
      "done",
      ""
     ]
    },
    {
     "name": "Require PyYAML (H3, PR #838 — the backstop parses workflows with it)",
     "run": [
      "python3 -I -c 'import yaml' || { echo \"::error::PyYAML missing on the runner — the #835 backstop cannot judge workflows\"; exit 1; }",
      ""
     ]
    },
    {
     "env": {
      "GH_TOKEN": "${{ github.token }}",
      "PR": "${{ github.event.pull_request.number }}",
      "REPO": "${{ github.repository }}"
     },
     "name": "Fetch the PR body (latest, via API — not the event snapshot)",
     "run": [
      "set -euo pipefail",
      "gh api \"repos/$REPO/pulls/$PR\" --jq '.body // \"\"' > /tmp/body.md",
      "echo \"body: $(wc -c < /tmp/body.md) bytes for PR #$PR\"",
      ""
     ]
    },
    {
     "env": {
      "GH_TOKEN": "${{ github.token }}",
      "PR": "${{ github.event.pull_request.number }}",
      "REPO": "${{ github.repository }}",
      "SRC_DIR": "${{ steps.src.outputs.dir }}"
     },
     "id": "scope",
     "name": "Fetch the PR labels and changed files (#835 scope guard; latest, via API)",
     "run": [
      "set -euo pipefail",
      "labels=$(gh api \"repos/$REPO/pulls/$PR\" --jq '[.labels[].name] | join(\",\")')",
      "echo \"labels=$labels\" >> \"$GITHUB_OUTPUT\"",
      "# paginated REST (gh pr view --json files caps at 100 files — K10); fail closed on mismatch.",
      "# One TSV row per changed file: filename + previous_filename (set only on a rename),",
      "# so a file renamed OUT of a theory path is still seen (F1 on PR #838).",
      "gh api \"repos/$REPO/pulls/$PR/files?per_page=100\" --paginate \\",
      "  --jq '.[] | [.filename, (.previous_filename // \"\")] | @tsv' > /tmp/files.tsv",
      "n_api=$(grep -c . /tmp/files.tsv || true)   # entries, not paths (renames add a path)",
      "tr '\\t' '\\n' < /tmp/files.tsv | grep -v '^$' > /tmp/changed.txt || true",
      "n_pr=$(gh api \"repos/$REPO/pulls/$PR\" --jq .changed_files)",
      "if [ \"$n_pr\" -gt 3000 ]; then",
      "  echo \"::warning::PR has $n_pr changed files; the files API caps at 3000 — treated as theory-bearing (when in doubt, theory)\"",
      "  echo \"proofs/__enumeration_incomplete__\" >> /tmp/changed.txt",
      "elif [ \"$n_api\" != \"$n_pr\" ]; then",
      "  echo \"::error::changed-file enumeration mismatch (api=$n_api, pr=$n_pr) — failing closed\"; exit 1",
      "fi",
      "echo \"labels=[$labels] changed=$n_api\"",
      "if grep -q -- '--changed-file' \"$SRC_DIR/scripts/merge_blocking_check.py\"; then",
      "  echo \"supported=1\" >> \"$GITHUB_OUTPUT\"",
      "else",
      "  echo \"::warning::judging copy predates the #835 scope guard — scope flags not passed\"",
      "  echo \"supported=\" >> \"$GITHUB_OUTPUT\"",
      "fi",
      ""
     ]
    },
    {
     "env": {
      "LABELS": "${{ steps.scope.outputs.labels }}",
      "SCOPE": "${{ steps.scope.outputs.supported }}",
      "SRC_DIR": "${{ steps.src.outputs.dir }}"
     },
     "name": "Beekeeper: merge authorized (red until the merge-authorized box is ticked)",
     "run": [
      "set -euo pipefail",
      "if ! grep -q -- '--merge-authorized' \"$SRC_DIR/scripts/merge_blocking_check.py\"; then",
      "  echo \"::warning::judging copy predates #875 (no --merge-authorized mode) — not judged here; its Merge-blocking boxes still counts the merge-authorized box\"",
      "  exit 0",
      "fi",
      "python3 -I \"$SRC_DIR/scripts/merge_blocking_check.py\" --merge-authorized --body-file /tmp/body.md ${SCOPE:+\"--labels=$LABELS\" --changed-file=/tmp/changed.txt --head-root=.}",
      ""
     ]
    }
   ]
  },
  "merge-blocking-boxes": {
   "name": "Merge-blocking boxes",
   "runs-on": "ubuntu-latest",
   "steps": [
    {
     "uses": "actions/checkout@v4"
    },
    {
     "uses": "actions/checkout@v4",
     "with": {
      "path": "base",
      "ref": "${{ github.event.pull_request.base.sha }}"
     }
    },
    {
     "id": "src",
     "name": "Select the verdict source (base selector only — never a head script, F1 PR #838)",
     "run": [
      "set -euo pipefail",
      "SEL=base/scripts/merge_blocking_verdict_source.py",
      "[ -f \"$SEL\" ] || { echo \"::error::base selector missing — refusing to run a head copy\"; exit 1; }",
      "python3 -I \"$SEL\" --base base --head .",
      ""
     ]
    },
    {
     "env": {
      "SRC_DIR": "${{ steps.src.outputs.dir }}"
     },
     "if": "steps.src.outputs.source == 'base'",
     "name": "Self-test the base copy (the judge must pass its own fixtures before it judges)",
     "run": [
      "set -euo pipefail",
      "for t in test_pr_merge_blocking_boxes test_merge_blocking_check; do",
      "  if [ -f \"$SRC_DIR/scripts/$t.py\" ]; then",
      "    python3 -I \"$SRC_DIR/scripts/$t.py\"",
      "  else",
      "    echo \"::warning::$SRC_DIR/scripts/$t.py absent on the base — base self-test skipped\"",
      "  fi",
      "done",
      ""
     ]
    },
    {
     "name": "Require PyYAML (H3, PR #838 — the backstop parses workflows with it)",
     "run": [
      "python3 -I -c 'import yaml' || { echo \"::error::PyYAML missing on the runner — the #835 backstop cannot judge workflows\"; exit 1; }",
      ""
     ]
    },
    {
     "env": {
      "GH_TOKEN": "${{ github.token }}",
      "PR": "${{ github.event.pull_request.number }}",
      "REPO": "${{ github.repository }}"
     },
     "name": "Fetch the PR body (latest, via API — not the event snapshot)",
     "run": [
      "set -euo pipefail",
      "gh api \"repos/$REPO/pulls/$PR\" --jq '.body // \"\"' > /tmp/body.md",
      "echo \"body: $(wc -c < /tmp/body.md) bytes for PR #$PR\"",
      ""
     ]
    },
    {
     "env": {
      "GH_TOKEN": "${{ github.token }}",
      "PR": "${{ github.event.pull_request.number }}",
      "REPO": "${{ github.repository }}",
      "SRC_DIR": "${{ steps.src.outputs.dir }}"
     },
     "id": "scope",
     "name": "Fetch the PR labels and changed files (#835 scope guard; latest, via API)",
     "run": [
      "set -euo pipefail",
      "labels=$(gh api \"repos/$REPO/pulls/$PR\" --jq '[.labels[].name] | join(\",\")')",
      "echo \"labels=$labels\" >> \"$GITHUB_OUTPUT\"",
      "# paginated REST (gh pr view --json files caps at 100 files — K10); fail closed on mismatch.",
      "# One TSV row per changed file: filename + previous_filename (set only on a rename),",
      "# so a file renamed OUT of a theory path is still seen (F1 on PR #838).",
      "gh api \"repos/$REPO/pulls/$PR/files?per_page=100\" --paginate \\",
      "  --jq '.[] | [.filename, (.previous_filename // \"\")] | @tsv' > /tmp/files.tsv",
      "n_api=$(grep -c . /tmp/files.tsv || true)   # entries, not paths (renames add a path)",
      "tr '\\t' '\\n' < /tmp/files.tsv | grep -v '^$' > /tmp/changed.txt || true",
      "n_pr=$(gh api \"repos/$REPO/pulls/$PR\" --jq .changed_files)",
      "if [ \"$n_pr\" -gt 3000 ]; then",
      "  echo \"::warning::PR has $n_pr changed files; the files API caps at 3000 — treated as theory-bearing (when in doubt, theory)\"",
      "  echo \"proofs/__enumeration_incomplete__\" >> /tmp/changed.txt",
      "elif [ \"$n_api\" != \"$n_pr\" ]; then",
      "  echo \"::error::changed-file enumeration mismatch (api=$n_api, pr=$n_pr) — failing closed\"; exit 1",
      "fi",
      "echo \"labels=[$labels] changed=$n_api\"",
      "if grep -q -- '--changed-file' \"$SRC_DIR/scripts/merge_blocking_check.py\"; then",
      "  echo \"supported=1\" >> \"$GITHUB_OUTPUT\"",
      "else",
      "  echo \"::warning::judging copy predates the #835 scope guard — scope flags not passed\"",
      "  echo \"supported=\" >> \"$GITHUB_OUTPUT\"",
      "fi",
      ""
     ]
    },
    {
     "env": {
      "LABELS": "${{ steps.scope.outputs.labels }}",
      "SCOPE": "${{ steps.scope.outputs.supported }}",
      "SRC_DIR": "${{ steps.src.outputs.dir }}"
     },
     "name": "Merge-blocking boxes (red iff an unticked box sits in a §2.2 region)",
     "run": [
      "python3 -I \"$SRC_DIR/scripts/merge_blocking_check.py\" --body-file /tmp/body.md ${SCOPE:+\"--labels=$LABELS\" --changed-file=/tmp/changed.txt --head-root=.}"
     ]
    }
   ]
  }
 },
 "name": "Merge-blocking boxes",
 "on": {
  "pull_request": {
   "types": [
    "opened",
    "edited",
    "synchronize",
    "reopened",
    "labeled",
    "unlabeled"
   ]
  }
 },
 "permissions": {
  "contents": "read",
  "pull-requests": "read"
 },
 "top_level_keys": [
  "True",
  "concurrency",
  "jobs",
  "name",
  "permissions"
 ]
}
""")


if __name__ == "__main__":
    tests = [v for k, v in sorted(globals().items()) if k.startswith("test_")]
    failed = 0
    for t in tests:
        try:
            n_skip = len(_SKIPPED)
            t()
            print(f"{'SKIP' if len(_SKIPPED) > n_skip else 'PASS'} {t.__name__}")
        except AssertionError as e:
            failed += 1
            print(f"FAIL {t.__name__}: {e}")
    # a skipped test returns normally here; count it apart so CI logs show when
    # a leg (e.g. the real pre-#875 comparison on a shallow clone) did not run
    skipped = len(_SKIPPED)
    print(f"{len(tests) - failed - skipped}/{len(tests)} passed, {skipped} skipped")
    for why in _SKIPPED:
        print(f"SKIPPED: {why}")
    sys.exit(1 if failed else 0)
