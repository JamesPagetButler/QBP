#!/usr/bin/env python3
"""PR tier label: classify a PR's tier from its changed paths, re-classify upward (issue #822).

Called by `.github/workflows/pr-check-status.yml`, job `tier-label` (display name
`pr-tier-label`), on `pull_request` opened / reopened / synchronize.

Rules:
  * No `tier-N-review` label yet (any event)  -> apply the computed tier
    (unchanged from the old inline bash).
  * opened / reopened with a tier label       -> leave as-is (unchanged).
  * synchronize with exactly one tier label:
      - the label was applied by the workflow itself (the actor of its most recent
        `labeled` timeline event is `github-actions[bot]`) AND the computed tier is
        HIGHER -> add the computed label, remove the old one   (AC1: upward)
      - computed tier equal or lower            -> no change   (AC2: never downgrades)
      - the label was set by anyone else         -> no change  (AC3: a human or
        orchestrator choice is never overridden)
      - the timeline could not be read, or holds no `labeled` event for the label
        -> no change + a warning (fail closed toward no-override)
  * more than one tier label                    -> no change (ambiguous; leave it to
    a human).

Changed paths are read with `previous_filename` as well as `filename` (issue #839), so a
rename out of a theory path classifies tier-3 from the OLD path.

Classification mirrors the old inline bash `case` exactly, plus (issue #839) the guard's
theory prefixes, which are a superset of the globs (docs/theory/, any file under proofs/ or
archive/cth-inventory/, not only .lean / .json):
  tier-3: any path matching scripts/check_tier3_label.py THEORY_GLOBS, OR starting with a
          prefix of scripts/merge_blocking_check.py THEORY_PATHS (the merge guard's own
          list, issue #839 AC1) — both single-sourced, neither copied
  tier-2: otherwise any path matching TIER2_GLOBS below
  tier-1: otherwise.
Bash `case` patterns and `fnmatch.fnmatchcase` agree here: `*` crosses `/` in both, a
leading `.` is matched by `*` in both (case patterns are not pathname expansion), both
are case-sensitive, and none of the patterns uses `[`, `?` or extglob syntax.

Usage (workflow):  pr_tier_label.py --repo OWNER/NAME --pr N --event synchronize
Add --dry-run to print the action without editing the PR.
"""

from __future__ import annotations

import argparse
import fnmatch
import importlib.util
import json
import os
import subprocess
import sys
from typing import Iterable, List, Optional, Sequence, Tuple

HERE = os.path.dirname(os.path.abspath(__file__))
BOT_LOGIN = "github-actions[bot]"
TIER_LABELS = {1: "tier-1-review", 2: "tier-2-review", 3: "tier-3-review"}
LABEL_TIERS = {v: k for k, v in TIER_LABELS.items()}
# Mirrors the old inline bash tier-2 arm verbatim, in the same order.
TIER2_GLOBS = [
    "*.py",
    "*.lean",
    "*.yml",
    "*.yaml",
    "*.json",
    "*.sh",
    "*.toml",
    "tests/*",
    "scripts/*",
    "proofs/*",
    "src/*",
]


def _load_theory_globs() -> List[str]:
    """Import THEORY_GLOBS from check_tier3_label.py by file path.

    The workflow runs this script under `python3 -I`, which does not put the script's
    directory on sys.path, so a plain `import check_tier3_label` would fail there.
    """
    spec = importlib.util.spec_from_file_location(
        "check_tier3_label", os.path.join(HERE, "check_tier3_label.py")
    )
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return list(mod.THEORY_GLOBS)


THEORY_GLOBS = _load_theory_globs()


def _load_guard_theory_paths() -> Tuple[str, ...]:
    """THEORY_PATHS (path PREFIXES) from scripts/merge_blocking_check.py, the merge guard's
    own theory list (issue #839 AC1: one list, not a copy). Read with `ast`, not imported:
    that module pulls in the box parser and the label job must not depend on it importing.
    Fails loudly if the assignment is missing or not a literal tuple of strings."""
    import ast

    path = os.path.join(HERE, "merge_blocking_check.py")
    with open(path, encoding="utf-8") as fh:
        tree = ast.parse(fh.read(), filename=path)
    for node in tree.body:
        if isinstance(node, ast.Assign) and any(
            getattr(t, "id", "") == "THEORY_PATHS" for t in node.targets
        ):
            val = ast.literal_eval(node.value)
            if (
                not isinstance(val, tuple)
                or not val
                or not all(isinstance(x, str) and x for x in val)
            ):
                raise SystemExit(
                    "merge_blocking_check.THEORY_PATHS is not a tuple of str"
                )
            return val
    raise SystemExit("THEORY_PATHS not found in merge_blocking_check.py")


GUARD_THEORY_PATHS = _load_guard_theory_paths()


def _matches(path: str, globs: Iterable[str]) -> bool:
    return any(fnmatch.fnmatchcase(path, g) for g in globs)


def classify(paths: Iterable[str]) -> int:
    """Tier (1, 2 or 3) of a PR from its changed paths."""
    tier = 1
    for p in paths:
        if _matches(p, THEORY_GLOBS) or p.startswith(GUARD_THEORY_PATHS):
            return 3
        if _matches(p, TIER2_GLOBS):
            tier = 2
    return tier


def tier_labels_of(labels: Iterable[str]) -> List[str]:
    return [lb for lb in labels if lb in LABEL_TIERS]


def last_label_actor(events: Iterable[dict], label: str) -> Optional[str]:
    """Login of the actor of the most recent `labeled` event for `label`, else None.

    Timeline events arrive oldest first, so the last match wins.
    """
    actor = None
    for ev in events:
        if not isinstance(ev, dict) or ev.get("event") != "labeled":
            continue
        if (ev.get("label") or {}).get("name") != label:
            continue
        actor = (ev.get("actor") or {}).get("login")
    return actor


# An action is (labels_to_add, labels_to_remove, reason). Empty lists mean no change.
Action = Tuple[List[str], List[str], str]


def decide(
    current_labels: Sequence[str],
    label_actor: Optional[str],
    computed_tier: int,
    event: str,
) -> Action:
    """Pure decision. `label_actor` is the actor of the most recent `labeled` event for
    the PR's single current tier label, or None when unknown (timeline unread / failed /
    no such event)."""
    new = TIER_LABELS[computed_tier]
    present = tier_labels_of(current_labels)
    if not present:
        return [new], [], f"no tier label yet: apply {new}"
    if event != "synchronize":
        return [], [], f"{event}: tier label already present — leaving as-is"
    if len(present) > 1:
        return (
            [],
            [],
            f"more than one tier label {sorted(present)} — leaving as-is",
        )
    old = present[0]
    if label_actor is None:
        return (
            [],
            [],
            f"actor of {old} unknown — fail closed, leaving as-is",
        )
    if label_actor != BOT_LOGIN:
        return (
            [],
            [],
            f"{old} was set by @{label_actor} (not the workflow) — never overridden",
        )
    if computed_tier > LABEL_TIERS[old]:
        return [new], [old], f"upward re-classification {old} -> {new}"
    return [], [], f"computed {new} is not above {old} — never downgrades"


# ── thin CLI (gh I/O) ────────────────────────────────────────────────────────


# pulls-API files cap, and the sentinel that makes an over-cap PR theory-bearing; the same
# values merge-blocking-boxes.yml uses (a path under a guard theory prefix, so tier-3).
ENUMERATION_CAP = 3000
ENUMERATION_INCOMPLETE = "proofs/__enumeration_incomplete__"


def _gh(args: List[str]) -> str:
    return subprocess.run(
        ["gh", *args], check=True, capture_output=True, text=True
    ).stdout


def read_labels(repo: str, pr: str) -> List[str]:
    out = _gh(
        ["pr", "view", pr, "--repo", repo, "--json", "labels", "--jq", ".labels[].name"]
    )
    return [ln for ln in out.splitlines() if ln]


def read_changed_paths(repo: str, pr: str) -> List[str]:
    """Changed paths for classification: BOTH the new `filename` and, for a rename, the
    old `previous_filename` (issue #839). `gh pr view --json files` carries only the new
    path (and caps at 100 files), so a rename OUT of a theory path (e.g. proofs/A.lean ->
    misc/A.lean) was not classified theory-bearing. This is the same paginated pulls-API
    read, with the same count check and 3000-file cap handling, as merge-blocking-boxes.yml
    (PR #838 F1 / K10): one TSV row per changed file, fail closed on a row/changed_files
    mismatch, and a PR past the API's 3000-file cap gets a theory sentinel path ("when in
    doubt, theory").  A failed read raises (never an empty list that classifies tier 1).
    """
    out = _gh(
        [
            "api",
            f"repos/{repo}/pulls/{pr}/files?per_page=100",
            "--paginate",
            "--jq",
            '.[] | [.filename, (.previous_filename // "")] | @tsv',
        ]
    )
    rows = [ln for ln in out.splitlines() if ln]
    paths = [x for row in rows for x in row.split("\t") if x]
    n_pr = int(
        _gh(["api", f"repos/{repo}/pulls/{pr}", "--jq", ".changed_files"]).strip()
    )
    if n_pr > ENUMERATION_CAP:
        print(
            f"::warning::PR has {n_pr} changed files; the files API caps at "
            f"{ENUMERATION_CAP}: treated as theory-bearing"
        )
        paths.append(ENUMERATION_INCOMPLETE)
    elif len(rows) != n_pr:
        raise SystemExit(
            f"::error::changed-file enumeration mismatch (api={len(rows)}, pr={n_pr}): "
            "failing closed, no label change"
        )
    return paths


def read_timeline(repo: str, pr: str) -> List[dict]:
    out = _gh(
        ["api", f"repos/{repo}/issues/{pr}/timeline", "--paginate", "--jq", ".[]"]
    )
    return [json.loads(ln) for ln in out.splitlines() if ln.strip()]


def main(argv: Optional[Sequence[str]] = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--repo", required=True)
    ap.add_argument("--pr", required=True)
    ap.add_argument("--event", required=True)
    ap.add_argument("--dry-run", action="store_true")
    a = ap.parse_args(argv)

    labels = read_labels(a.repo, a.pr)
    tier = classify(read_changed_paths(a.repo, a.pr))
    present = tier_labels_of(labels)
    actor: Optional[str] = None
    if a.event == "synchronize" and len(present) == 1:
        try:
            actor = last_label_actor(read_timeline(a.repo, a.pr), present[0])
        except (subprocess.CalledProcessError, ValueError, OSError) as exc:
            print(f"::warning::timeline read failed ({exc}); making no label change")
            return 0
        if actor is None:
            print(
                f"::warning::no `labeled` timeline event found for {present[0]}; "
                "making no label change"
            )
    add, remove, reason = decide(labels, actor, tier, a.event)
    print(f"computed {TIER_LABELS[tier]}; {reason}")
    if not add and not remove:
        return 0
    cmd = ["pr", "edit", a.pr, "--repo", a.repo]
    for lb in add:
        cmd += ["--add-label", lb]
    for lb in remove:
        cmd += ["--remove-label", lb]
    if a.dry_run:
        print("dry-run: gh " + " ".join(cmd))
        return 0
    _gh(cmd)
    print(f"applied: +{add} -{remove}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
