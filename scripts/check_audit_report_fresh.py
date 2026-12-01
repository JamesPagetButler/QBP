#!/usr/bin/env python3
"""Committed inverse-anchor audit report freshness gate (#818).

`analysis/foundations-inverse-anchor-audit.{json,md}` is a committed snapshot of
`scripts/anchor_inverse_audit.py`. Nothing used to check it against the ledger, so it
drifted on master (it read 347/70 when a fresh run gave 348/73) and the next PR that
regenerated it showed count jumps it did not cause (#803).

This gate compares the committed report with a report regenerated from the PR head
(CI runs the audit tool with a fixed `--stamp` into a temp dir first) and fails on any
difference:

  * JSON `stats`: every stat must be a bare int (bool/float/str rejected) and equal.
  * every OTHER top-level JSON key (`orphans`, `phantoms`, `stale`): full equality, so
    a 1-for-1 swap inside a list (same count, different member) is caught.
  * the markdown `## 1. Summary` table: every value a bare integer, equal to the fresh
    stats.

Stamp exclusion: `anchor_inverse_audit.py` writes its `--stamp` ONLY into the markdown
`**Generated:**` line (never into the JSON), and this gate reads only the summary table
from the markdown. So no JSON key is excluded (`STAMP_KEYS` is empty); if the tool ever
puts a stamp/timestamp into the JSON, name that key in `STAMP_KEYS`.

Fail closed: a missing file, a JSON parse error, a missing/empty/non-object `stats`, a
non-int stat, or a missing markdown summary table is a failure, never a pass.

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
MD_SEP_RE = re.compile(r"^[:\- ]+$")
BARE_INT_RE = re.compile(r"-?\d+", re.ASCII)  # ASCII digits only (Gemini r2 NIT)
SUMMARY_HEADING = "## 1. summary"

# Top-level JSON keys that carry the generation stamp and are therefore excluded from
# the full comparison. Empty: the tool's --stamp only reaches the markdown (see above).
STAMP_KEYS: frozenset = frozenset()


class ReportError(Exception):
    """A report could not be read or does not have the expected shape."""


def load_report(path):
    """Return the parsed audit JSON report; raise ReportError on any shape problem."""
    try:
        with open(path, encoding="utf-8") as f:
            doc = json.load(f)
    except FileNotFoundError:
        raise ReportError(f"{path}: file not found")
    except (OSError, ValueError) as e:
        raise ReportError(f"{path}: cannot read/parse JSON ({e})")
    if not isinstance(doc, dict) or not isinstance(doc.get("stats"), dict):
        raise ReportError(f"{path}: no `stats` object")
    stats = doc["stats"]
    if not stats:
        raise ReportError(f"{path}: `stats` is empty")
    for k, v in stats.items():
        if isinstance(v, bool) or not isinstance(v, int):
            raise ReportError(
                f"{path}: stat `{k}`={v!r} is not an integer ({type(v).__name__})"
            )
    return doc


def load_stats(path):
    """Return the validated `stats` dict of an audit JSON report."""
    return load_report(path)["stats"]


def md_summary_stats(text):
    """Parse the FIRST markdown `## 1. Summary` table into {stat_key: raw_value_str}.

    The tool writes each row as `| <key with spaces> | <value> |`, so the key is
    recovered by turning spaces back into underscores. Separator rows (`|---|---|`,
    `|:--|--:|`) and the `Metric | Count` header are skipped. Parsing stops at the
    first heading after the summary section, so a later duplicate `## 1. Summary`
    is never read. Values are returned raw; `md_value_errors` checks they are bare
    integers.
    """
    out = {}
    in_summary = False
    for line in text.splitlines():
        if line.startswith("## "):
            if in_summary:
                break  # first summary section ended; never re-activate
            in_summary = line.strip().lower().startswith(SUMMARY_HEADING)
            continue
        if not in_summary:
            continue
        m = MD_ROW_RE.match(line.strip())
        if not m:
            continue
        key, val = m.group(1), m.group(2)
        if MD_SEP_RE.fullmatch(key) and MD_SEP_RE.fullmatch(val):
            continue
        if key == "Metric":
            continue
        norm = key.replace(" ", "_")
        if norm in out:
            # Gemini r2 NIT: a duplicated summary row must not let the last copy win (a stale
            # row followed by a correct one would pass); poison the value so it fails closed.
            val = f"DUPLICATE ROW ({out[norm]} / {val})"
        out[norm] = val
    return out


def md_value_errors(md_stats, label):
    """Messages for summary-table values that are not bare integers (fail closed)."""
    return [
        f"{label}: `{k}` value `{v}` is not a bare integer"
        for k, v in sorted(md_stats.items())
        if not BARE_INT_RE.fullmatch(v)
    ]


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


def _canon(item):
    return json.dumps(item, sort_keys=True, ensure_ascii=False)


def compare_bodies(committed, fresh, label="committed"):
    """Full comparison of every top-level key except `stats` and STAMP_KEYS."""
    diffs = []
    skip = {"stats"} | set(STAMP_KEYS)
    for k in sorted((set(committed) | set(fresh)) - skip):
        if k not in committed:
            diffs.append(f"{label}: top-level `{k}` missing (present in fresh run)")
            continue
        if k not in fresh:
            diffs.append(f"{label}: top-level `{k}` not produced by the tool")
            continue
        c, f = committed[k], fresh[k]
        if c == f:
            continue
        if isinstance(c, list) and isinstance(f, list):
            cs, fs = {_canon(x) for x in c}, {_canon(x) for x in f}
            only_c, only_f = sorted(cs - fs), sorted(fs - cs)
            msg = f"{label}: `{k}` differs (committed {len(c)} items, fresh {len(f)})"
            if only_c:
                msg += f"; only committed: {', '.join(only_c[:3])}"
            if only_f:
                msg += f"; only fresh: {', '.join(only_f[:3])}"
            if not only_c and not only_f:
                msg += "; same members, different order/multiplicity"
            diffs.append(msg)
        else:
            diffs.append(f"{label}: `{k}` differs")
    return diffs


def check(committed_json, committed_md, fresh_json):
    """Return (ok, messages)."""
    msgs = []
    try:
        fresh = load_report(fresh_json)
        committed = load_report(committed_json)
    except ReportError as e:
        return False, [str(e)]
    msgs += compare_stats(committed["stats"], fresh["stats"], label=committed_json)
    msgs += compare_bodies(committed, fresh, label=committed_json)
    if committed_md is not None:
        try:
            with open(committed_md, encoding="utf-8") as f:
                md = md_summary_stats(f.read())
        except OSError as e:
            return False, msgs + [f"{committed_md}: cannot read ({e})"]
        if not md:
            msgs.append(f"{committed_md}: no `## 1. Summary` table found")
        else:
            bad = md_value_errors(md, committed_md)
            msgs += bad
            if not bad:
                md_int = {k: int(v) for k, v in md.items()}
                msgs += compare_stats(md_int, fresh["stats"], label=committed_md)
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
