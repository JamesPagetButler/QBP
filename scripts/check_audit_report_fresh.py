#!/usr/bin/env python3
"""Committed inverse-anchor audit report freshness gate (#818).

`analysis/foundations-inverse-anchor-audit.{json,md}` is a committed snapshot of
`scripts/anchor_inverse_audit.py`. Nothing used to check it against the ledger, so it
drifted on master (it read 347/70 when a fresh run gave 348/73) and the next PR that
regenerated it showed count jumps it did not cause (#803).

This gate compares the committed report's `stats` with a report regenerated from the
PR head (CI runs the audit tool with a fixed `--stamp` into a temp dir first) and fails
on any difference. It checks the JSON `stats` object AND the markdown summary table,
because both are committed and either can be hand-edited out of step.

Fail closed: a missing file, a JSON parse error, a missing/non-object `stats`, or a
missing markdown summary row is a failure, never a pass.

Usage:
  check_audit_report_fresh.py --committed-json analysis/foundations-inverse-anchor-audit.json
                              --committed-md analysis/foundations-inverse-anchor-audit.md
                              --fresh-json /tmp/audit.json
Exit 0 when the committed report matches, 1 on drift or any read/parse problem.

Fix on failure: re-run the tool and commit its output, e.g.
  python3 scripts/anchor_inverse_audit.py --stamp "<date> <reason>"
"""

from __future__ import annotations

import argparse
import json
import re
import sys

MD_ROW_RE = re.compile(r"^\|\s*([^|]+?)\s*\|\s*([^|]+?)\s*\|\s*$")


class ReportError(Exception):
    """A report could not be read or does not have the expected shape."""


def load_stats(path):
    """Return the `stats` dict of an audit JSON report; raise ReportError otherwise."""
    try:
        with open(path, encoding="utf-8") as f:
            doc = json.load(f)
    except FileNotFoundError:
        raise ReportError(f"{path}: file not found")
    except (OSError, ValueError) as e:
        raise ReportError(f"{path}: cannot read/parse JSON ({e})")
    if not isinstance(doc, dict) or not isinstance(doc.get("stats"), dict):
        raise ReportError(f"{path}: no `stats` object")
    if not doc["stats"]:
        raise ReportError(f"{path}: `stats` is empty")
    return doc["stats"]


def md_summary_stats(text):
    """Parse the markdown `## 1. Summary` table into {stat_key: int-or-str}.

    The tool writes each row as `| <key with spaces> | <value> |`, so the key is
    recovered by turning spaces back into underscores.
    """
    out = {}
    in_summary = False
    for line in text.splitlines():
        if line.startswith("## "):
            in_summary = line.strip().lower().startswith("## 1. summary")
            continue
        if not in_summary:
            continue
        m = MD_ROW_RE.match(line.strip())
        if not m:
            continue
        key, val = m.group(1), m.group(2)
        if key == "Metric" or set(key) <= {"-"}:
            continue
        val = int(val) if re.fullmatch(r"-?\d+", val) else val
        out[key.replace(" ", "_")] = val
    return out


def compare_stats(committed, fresh, label="committed"):
    """Return a list of human-readable differences (empty = in sync)."""
    diffs = []
    for k in sorted(set(committed) | set(fresh)):
        if k not in committed:
            diffs.append(f"{label}: `{k}` missing (fresh={fresh[k]})")
        elif k not in fresh:
            diffs.append(
                f"{label}: `{k}`={committed[k]} not produced by the tool (stale key)"
            )
        elif committed[k] != fresh[k]:
            diffs.append(f"{label}: `{k}` committed={committed[k]} fresh={fresh[k]}")
    return diffs


def check(committed_json, committed_md, fresh_json):
    """Return (ok, messages)."""
    msgs = []
    try:
        fresh = load_stats(fresh_json)
        committed = load_stats(committed_json)
    except ReportError as e:
        return False, [str(e)]
    msgs += compare_stats(committed, fresh, label=committed_json)
    if committed_md is not None:
        try:
            with open(committed_md, encoding="utf-8") as f:
                md = md_summary_stats(f.read())
        except OSError as e:
            return False, msgs + [f"{committed_md}: cannot read ({e})"]
        if not md:
            msgs.append(f"{committed_md}: no `## 1. Summary` table found")
        else:
            msgs += compare_stats(md, fresh, label=committed_md)
    return not msgs, msgs


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument(
        "--committed-json", default="analysis/foundations-inverse-anchor-audit.json"
    )
    ap.add_argument(
        "--committed-md", default="analysis/foundations-inverse-anchor-audit.md"
    )
    ap.add_argument("--fresh-json", required=True)
    args = ap.parse_args(argv)
    ok, msgs = check(args.committed_json, args.committed_md, args.fresh_json)
    if ok:
        print(
            f"committed audit report in sync with a fresh run "
            f"({args.committed_json} + {args.committed_md})"
        )
        return 0
    for m in msgs:
        print(f"::error::audit report drift — {m}")
    print(
        "Regenerate and commit: python3 scripts/anchor_inverse_audit.py "
        '--stamp "<date> <reason>"'
    )
    return 1


if __name__ == "__main__":
    sys.exit(main())
