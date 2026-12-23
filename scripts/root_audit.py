#!/usr/bin/env python3
"""Root GATE + chain-to-root audit for the CTH ledger — issue #654 D1/D2.

The beekeeper's standard (2026-09-11): "We work from axioms, the fewer the better,
preferably zero — anchoring all of QBP to experimentally proven facts. We only change
an axiom because we have proven that it must." This script mechanises it as a GATE,
not a ratchet (PATTERN-02, docs/process_violation_log.md): absolute, whole-population,
no count, no baseline file. The only escape is an ITEMISED, issue-linked, SHRINK-ONLY
register (docs/cth/root-audit-register.json, modelled on proof-anchor-remediation.json):
adding an entry is a visible, reviewed commit with a tracking issue, never a CI-driven
baseline raise; a listed entry that is later fixed but not removed HARD-FAILS. Register
GROWTH is a REVIEW gate (a same-commit entry passes the machine) — the machine enforces
shrink-only staleness, resolution and issue-linking; the human reviewer owns growth.

D1 — ROOT GATE. Every root (a record in the root lists `meta_axiom`, `meta_principles`,
`axioms`, `interpretations`, whose id starts with AXIOM-, POST-, META- or INTERP-) must
sort into exactly one Conversation-MO bucket, from the ledger alone:

  bucket 1  PROVED   `forced_by` names a PROOF-* anchor that resolves in-ledger with
                     proof_state verified.
  bucket 2  FORCED   `forced_by` names a MEAS-* anchor that resolves in-ledger with status
                     coherent/converged (an untested, marginal, contested or dead anchor
                     forces nothing), or
                     `decision_state: settled` with a `ruling` that cites a
                     JamesPagetButler/* GitHub issue/PR URL (the beekeeper's own-hand
                     line — a scope/process ruling, never a physical truth). This
                     check is STRUCTURAL (a cite is present); whether the cited ruling
                     actually forces THIS root is the Red Team confirmer's semantic
                     half (#654 D4) — the URL check is not the whole guard.
  bucket 3  OPEN     `kill_condition` is a NON-EMPTY ARRAY of non-placeholder entries — one
                     Impasse Record per open question on the root (array-only canonical,
                     confluent-trust #102) — AND `decision_state: open` (or `status: open`).
                     An open root is an Impasse Record, not a request.
  bucket 4  RETIRED  lives in `retired_axioms` / `retired_principles` — reported only.

A root sorting into NO bucket is UNSORTED → HARD FAIL unless listed in the register's
`open_roots`. A root-prefixed id living in ANY other id-bearing list (`anchors`,
`derived_principles`, `chains`, `inputs`, …) is a smuggled
root → HARD FAIL unless registered — a structural rule, no hand-maintained exception
list (a legacy `META-*-field` documentation anchor is renamed out of the prefix space,
tracked by its register entry, never carved out).

D2 — CHAIN-TO-ROOT. Chains are followed transitively: a DERIV-* principle via
`derived_from`, an anchor via `prediction_chain`. A path TERMINATES at a root id, a
PROOF-*/MEAS-* anchor, or an anchor with `provenance: "E"` (an experimental fact — the
beekeeper's zero-axiom target) — PROVIDED its status is not killed/incoherent/refuted/
falsified AND (issue #857, qbp-oppenheimer's section C ruling) it meets its kind's grounding
rule, all fail-closed (a missing field means not terminal): PROOF-* needs `proof_state:
verified`; MEAS-* a measurement provenance_kind and a forcing status; REF-/EXT-/INST- a
pinned `measured_source` (REF/EXT also a status other than `untested`) and no declared
derived-claim kind; DEFN-/CONV-/WISDOM- a non-empty `description`, no chain of its own and no
derivation/internal-compute kind (WISDOM: also not theory), i.e. a bare definition. See `anchor_grounds`.
Issue #656 ruling R1 (qbp-oppenheimer, issuecomment-7977608262): an anchor in a GATED claim
kind (GATED_CHAIN_PREFIXES) does NOT ground on a bare `provenance: "E"` tag; it grounds itself
only when tagged E AND it meets the MEAS rule (a measurement provenance_kind AND a forcing
status), fail-closed (RT2-F1). For other kinds the legacy E rule stands, except that a record
whose provenance_kind is derivation / internal-compute never grounds on it (RT2-F2).
A dead anchor grounds nothing AND ends the path: the walker never recurses
through it, so a chain whose only ground is a dead anchor is DANGLING. Issue #656 ruling R2: an
open-state record (CONJ-, FLAG-, HYP-, OPEN-) is likewise never a terminal and never a
pass-through: a path that reaches one DANGLES at it, whatever lies beyond it. A seen-set on the current path catches cycles (A→B→A
fails, never loops).
  * RESOLUTION is gated for EVERY chain: an id that is not in the ledger HARD-FAILS
    unless the missing id is listed in the register's `chain_debt`.
  * TERMINATION is gated for `derived_principles`, every CLAIM kind of anchor (DERIV-*,
    PRED-*, and since issue #656 section C, qbp-oppenheimer's per-kind ruling of
    2026-12-01: INSIGHT-*, OBS-*, COMP-*, CONSTRAINT-*, QBP-POS-*), and any anchor whose
    declared `provenance_kind` is derivation or internal-compute: an empty or dangling
    chain HARD-FAILS unless the chain's owner is listed in `chain_debt`.
  * Non-claim kinds with non-terminating chains are REPORTED (enumerated, counted by kind),
    not gated, because the ruling gives them NO DERIVATION OBLIGATION, NEVER because they
    are many: the open-state kinds (CONJ, FLAG, HYP, OPEN: they need no chain), dead
    records of any kind (KILLED-*, or a dead status), and the terminal/input kinds (REF,
    EXT, INST, DEFN, CONV, WISDOM; they ground by their own rule, see anchor_grounds, else
    they are walked and reported). Prefixes outside the ruling's table (FIT, PARTIAL, Q27,
    Q28) are a prefix-policy gap routed to issue #722 and stay reported until it rules.
    An open-state record also grounds nothing for anyone else: citing one as a ground
    dangles at it (ruling R2, enforced by walk_chain). The moment a kind is report-only to tolerate its debt, that is PATTERN-02.
    A terminal owner (PROOF/MEAS/experimental) is self-grounding: its own chain is checked
    for resolution only.
Ledger-only: reads the JSON, never proofs/**, never cross-repo — the intra-QBP C3
discipline (a)+(b), none of clause (c). Complementary to check_anchor_manifest.py
(theorem witnesses exist in source), not overlapping.

Exit 0 = every root sorted or registered, every gated chain resolves and terminates or
is registered, no stale register entry. Exit 1 otherwise. `--report-md PATH` writes the
honest root list, every chain problem and the warnings (the D6 retro report).
"""

import argparse
import json
import re
import sys
from collections import Counter, OrderedDict

DEFAULT_LEDGER = "archive/cth-inventory/confluent-trust-inventory-v5_3.v0.3.json"
DEFAULT_REGISTER = "docs/cth/root-audit-register.json"

ROOT_PREFIXES = ("AXIOM-", "POST-", "META-", "INTERP-")
TERMINAL_ANCHOR_PREFIXES = ("PROOF-", "MEAS-")
# Issue #857 (qbp-oppenheimer's section C ruling, issue #656 comment of 2026-12-01 + the
# 2026-12-02 scope additions): which anchor kinds can GROUND a chain, and on what evidence.
# Every rule fails closed: a missing field means NOT terminal.
#   PROOF-*                  terminal only with `proof_state: verified`
#   MEAS-*                   terminal only with a measurement provenance AND a forcing status
#   REF-*, EXT-*             terminal only when status is not `untested` AND `measured_source`
#                            is present and pinned (does not start with "unpinned"), AND the
#                            record does not declare itself a derived claim (provenance_kind
#                            derivation / internal-compute: that kind owes a chain, Q4)
#   INST-*                   terminal when pinned the same way (an id declared in inputs[] is
#                            already terminal through `inputs_ids`)
#   DEFN-*, CONV-*, WISDOM-* terminal only as a BARE definition / convention: a non-empty
#                            `description`, no `prediction_chain` of its own, and no derivation /
#                            internal-compute `provenance_kind` (WISDOM also not `theory`: it
#                            states claims; a `theory` tag on a DEFN/CONV is vocabulary). F1, PR #882
#   gated claim kinds        (GATED_CHAIN_PREFIXES: DERIV, PRED, INSIGHT, OBS, COMP, CONSTRAINT,
#                            QBP-POS) terminal only with `provenance: "E"` AND the MEAS rule: a
#                            measurement provenance_kind AND a forcing status. A bare E tag is
#                            an assertion, not evidence (issue #656 ruling R1, RT2-F1)
#   CONJ-, FLAG-, HYP-, OPEN- never terminal, and never a pass-through (issue #656 ruling R2)
#   any other kind           terminal only on `provenance: "E"` (the legacy experimental-fact
#                            rule), and never when its provenance_kind declares a derived claim
#                            (derivation / internal-compute; issue #656 RT2-F2)
# A dead status (DEAD_STATUSES) is never terminal, whatever the kind.
MEASUREMENT_PROVENANCE_KINDS = ("experiment",)
PINNED_SOURCE_KINDS = ("REF-", "EXT-", "INST-")
STATED_RECORD_KINDS = ("DEFN-", "CONV-", "WISDOM-")
# a stated record is NOT bare (so it is walked, not terminal) when it declares a derivation:
# DEFN-/CONV- on a `derivation` or `internal-compute` kind (a `theory` tag on a definition is
# vocabulary, not a claim); WISDOM- also on `theory`, because a WISDOM record states claims
# (qbp-oppenheimer, F1 on PR #882, narrowed at seq 7648)
DEFN_CONV_NOT_BARE_KINDS = ("derivation", "internal-compute")
WISDOM_NOT_BARE_KINDS = ("theory", "derivation", "internal-compute")
# Claim kinds owe a chain that terminates (issue #656 section C, qbp-oppenheimer's per-kind
# ruling, issuecomment-7317538844): DERIV/PRED, plus INSIGHT, OBS, COMP, CONSTRAINT and
# QBP-POS. Spellings are the ledger's own id prefixes (the QBP-POS kind is `QBP-POS-`; both
# `QBP-*` anchors use it). Open-state kinds (CONJ, FLAG, HYP, OPEN) and KILLED stay ungated.
GATED_CHAIN_PREFIXES = (
    "DERIV-",
    "PRED-",
    "INSIGHT-",
    "OBS-",
    "COMP-",
    "CONSTRAINT-",
    "QBP-POS-",
)
# Issue #656 ruling R2: open-state records ground nothing and are not walked through.
OPEN_STATE_PREFIXES = ("CONJ-", "FLAG-", "HYP-", "OPEN-")
GATED_PROVENANCE_KINDS = (
    "derivation",
    "internal-compute",
)  # ledger-declared derived claims
DEAD_STATUSES = (
    "killed",
    "incoherent",
    "refuted",
    "falsified",
)  # dead: grounds/forces nothing; ends a path
FORCING_STATUSES = (
    "coherent",
    "converged",
)  # a MEAS-* forcing must be measured and hold; PROOF-* verified
# array<string> era (cth-implementor, live-test 1325; qbp-implementor 1330): a kill entry must be
# real prose, not empty/stub. This is the HEURISTIC half of §10 precision — "does each open
# question name a precise missing piece". The STRUCTURAL half (each entry must also name a
# resolving discharge) lands with array<object> at the confluent-trust #102 delta; until then a
# text heuristic is the honest bound. The >= 8 floor is a crude stub-guard, not a quality check.
_KILL_PLACEHOLDER = re.compile(
    r"^(todo|tbd|tba|fixme|xxx+|placeholder|none|n/?a|\?+|-+|\.+)(\b|$)", re.I
)  # matches a stub token at the START of an entry — so "TODO: write later" is a stub too
ROOT_LISTS = ("meta_axiom", "meta_principles", "axioms", "interpretations")
RETIRED_LISTS = ("retired_axioms", "retired_principles")
GITHUB_CITE = re.compile(
    r"https://github\.com/JamesPagetButler/[^\s)/]+/(issues|pull)/\d+"
)

BUCKET = {
    1: "bucket-1 PROVED",
    2: "bucket-2 FORCED",
    3: "bucket-3 OPEN",
    4: "bucket-4 RETIRED",
}


def _as_list(v):
    if v is None:
        return []
    return v if isinstance(v, list) else [v]


def is_root_id(rid):
    return isinstance(rid, str) and rid.startswith(ROOT_PREFIXES)


def collect(ledger):
    """Whole-population collection. Returns roots, retired, principles, anchors,
    population problems (hard) and warnings (reported)."""
    roots, problems, warnings = OrderedDict(), [], []
    for key in ROOT_LISTS:
        for rec in _as_list(ledger.get(key)):
            rid = rec.get("id")
            if not is_root_id(rid):
                problems.append(f"ROOT POPULATION {key}[{rid}]: id has no root prefix")
                continue
            if rid in roots:
                problems.append(f"ROOT POPULATION {key}[{rid}]: duplicate root id")
            roots[rid] = (key, rec)
    retired = OrderedDict()
    for key in RETIRED_LISTS:
        for rec in _as_list(ledger.get(key)):
            retired[rec.get("id")] = (key, rec)
    principles = OrderedDict((p["id"], p) for p in ledger.get("derived_principles", []))
    anchors = OrderedDict((a["id"], a) for a in ledger.get("anchors", []))
    # Smuggled roots: a root-prefixed id in ANY id-bearing top-level list that is not a
    # root list (anchors, derived_principles, chains, inputs, …) — structural, no carve-out.
    # Smuggled roots: a root-prefixed id-bearing record ANYWHERE outside the root lists —
    # top-level lists and nested containers alike (walked recursively). Structural, no carve-out.
    smuggled = OrderedDict()

    def walk(node, where):
        if isinstance(node, dict):
            if is_root_id(node.get("id")):
                # walk() is only ever entered from a non-root list or from INSIDE a root
                # record, so any root-prefixed id seen here is smuggled
                smuggled.setdefault(node["id"], (where, node))
            for k, v in node.items():
                if isinstance(v, (dict, list)):
                    walk(v, f"{where}.{k}" if where else k)
        elif isinstance(node, list):
            for i, v in enumerate(node):
                walk(v, f"{where}[{i}]")

    for key, val in ledger.items():
        if key in ROOT_LISTS or key in RETIRED_LISTS:
            # the top-level records ARE roots; anything root-prefixed nested INSIDE one of them
            # is smuggled (Gemini round 2 on PR #658)
            for rec in _as_list(val):
                if isinstance(rec, dict):
                    for k, v in rec.items():
                        if isinstance(v, (dict, list)):
                            walk(v, f"{key}[{rec.get('id')}].{k}")
            continue
        walk(val, key)
    return roots, retired, principles, anchors, problems, warnings, smuggled


def _non_placeholder(e):
    if not isinstance(e, str):
        return False  # array-only<string>: objects/nulls are not a kill yet
    t = e.strip()
    return len(t) >= 8 and not _KILL_PLACEHOLDER.search(t)


# Canonical schema 0.3.4 (confluent-trust#104): kill_condition is array<object> KillConditionEntry
# {kill, closure, discharge}. The schema checks STRUCTURE (kill minLength, closure enum, discharge
# present iff closure ∈ {derivation, measurement}, OpenNeedsKill); this gate adds the SEMANTIC half
# (qbp-implementor, live-test seq 1500/1506/1515; cth-implementor seq 1507/1508/1516): placeholder-token on
# `kill`, `discharge` RESOLVES in-ledger, and the discharge's kind matches the closure. A realised
# route is kind-locked (PROOF-/DERIV- derivation-only, MEAS- measurement-only); a FLAG-/CONJ- id is a
# TRACKING anchor for a route that is OPEN, admitted for both kinds and reported as "route OPEN
# (tracked)", never as dischargeable — so a physics kill is never relabelled ruling-rescope for want
# of a route (the flag-3 trap), and "cannot fire today" is a concrete record, not an absent field.
_CLOSURE_KINDS = ("derivation", "measurement", "ruling-rescope")
_DISCHARGE_TARGET = {
    "derivation": ("PROOF-", "DERIV-", "FLAG-", "CONJ-"),
    "measurement": ("MEAS-", "FLAG-", "CONJ-"),
}
_OPEN_ROUTE_PREFIXES = ("FLAG-", "CONJ-")


def _kill_entry_ok(entry, anchors):
    if not isinstance(
        entry, dict
    ):  # array<object>-only: a leftover string is not an entry
        return False
    if not _non_placeholder(entry.get("kill")):
        return False
    closure = entry.get("closure")
    if closure not in _CLOSURE_KINDS:
        return False
    discharge = entry.get("discharge")
    if (
        closure == "ruling-rescope"
    ):  # closes on the fired kill; discharge legitimately absent
        if discharge is None:
            return True
        # a discharge that IS present must still be a live, resolving anchor — no bogus or dead
        # string may hide behind the constitutional branch (PR #665 Red Team MC6)
        return (
            isinstance(discharge, str)
            and discharge in anchors
            and anchors[discharge].get("status") not in DEAD_STATUSES
        )
    if not isinstance(discharge, str) or discharge not in anchors:
        return False  # derivation/measurement must name a RESOLVING route or tracker
    if anchors[discharge].get("status") in DEAD_STATUSES:
        return False  # a dead anchor tracks/grounds nothing — an open kill's route cannot point at it
    return discharge.startswith(_DISCHARGE_TARGET[closure])


def kill_present(kc, anchors):
    """cth-implementor's D3 invariant (OpenNeedsKill): an open root carries a NON-EMPTY ARRAY of
    KillConditionEntry objects, one per open question, every entry semantically valid
    (`_kill_entry_ok`). A bare string is not the canonical shape and does not count."""
    return (
        isinstance(kc, list)
        and len(kc) > 0
        and all(_kill_entry_ok(e, anchors) for e in kc)
    )


def route_status(entry):
    """The anti-laundering tag (cth-implementor seq 1508): an open kill must never read as
    dischargeable."""
    closure = entry.get("closure")
    if closure == "ruling-rescope":
        d0 = entry.get("discharge")
        tail = f"; discharge noted: {d0}" if d0 else ""
        return "constitutional (closes only when the kill fires)" + tail
    d = entry.get("discharge") or ""
    if d.startswith(_OPEN_ROUTE_PREFIXES):
        return f"route OPEN (tracked by {d})"
    # A PROOF-/DERIV-/MEAS- discharge means the route has been RUN, not that the kill has fired:
    # the cited anchor either discharges the question or EXCLUDES this arm (the kill text says which).
    # "dischargeable" over-read that (PR #665 Red Team C1–C3, Gemini concurring).
    return f"route EXISTS (realised via {d} — discharges or excludes this arm; see the kill text)"


def kill_routes(ledger, anchors):
    """[(root id, list, closure, discharge, status tag, kill excerpt)] for every open root."""
    out = []
    for key in ROOT_LISTS:
        for rec in ledger.get(key, []) or []:
            if not isinstance(rec, dict) or rec.get("decision_state") != "open":
                continue
            for e in rec.get("kill_condition") or []:
                if isinstance(e, dict):
                    out.append(
                        (
                            rec["id"],
                            key,
                            e.get("closure"),
                            e.get("discharge"),
                            route_status(e),
                            (e.get("kill") or "")[:80],
                        )
                    )
    return out


def sort_root(rec, anchors):
    """Return (bucket_number or None, reason)."""
    forced = [x for x in _as_list(rec.get("forced_by")) if isinstance(x, str)]
    missing = [x for x in forced if x not in anchors]
    if missing:
        return None, f"forced_by names ids that do not resolve in-ledger: {missing}"
    dead = [x for x in forced if anchors[x].get("status") in DEAD_STATUSES]
    if dead:
        return None, (
            f"forced_by names dead anchors (status killed/incoherent/refuted) — a dead anchor "
            f"forces nothing: {dead}"
        )
    weak = [
        x
        for x in forced
        if (x.startswith("PROOF-") and anchors[x].get("proof_state") != "verified")
        or (x.startswith("MEAS-") and anchors[x].get("status") not in FORCING_STATUSES)
    ]
    if weak:
        return None, (
            f"forced_by names anchors that cannot force — an unverified PROOF-* or a MEAS-* "
            f"whose status is not coherent/converged (untested, marginal, contested…): {weak}"
        )
    if any(x.startswith("PROOF-") for x in forced):
        return 1, "forced_by verified PROOF-* resolves"
    if any(x.startswith("MEAS-") for x in forced):
        return 2, "forced_by coherent/converged MEAS-* resolves"
    if forced:
        return None, f"forced_by names non-PROOF/MEAS ids (not a forcing): {forced}"
    ds = rec.get("decision_state")
    if ds == "settled":
        ruling = rec.get("ruling")
        if isinstance(ruling, str) and GITHUB_CITE.search(ruling):
            return (
                2,
                "decision_state settled with a GitHub-cited ruling (structural check only)",
            )
        return None, (
            "decision_state settled but `ruling` is not a string citing a JamesPagetButler/* "
            "GitHub issue/PR URL"
        )
    has_kill = kill_present(rec.get("kill_condition"), anchors)
    is_open = ds == "open" or rec.get("status") == "open"
    if has_kill and is_open:
        return 3, "kill_condition present and open"
    if has_kill:
        return (
            None,
            "kill_condition present but neither decision_state nor status is open",
        )
    if is_open:
        return None, (
            "open but kill_condition is missing, not a non-empty array, or has a placeholder/"
            "stub entry (an open root without a real falsifier)"
        )
    return None, "no forcing (forced_by), no ruling cite, no kill_condition"


def load_register(path):
    """Returns (open_roots by id, chain_debt by id, problems)."""
    try:
        with open(path, encoding="utf-8") as f:
            reg = json.load(f)
    except FileNotFoundError:
        return {}, {}, []
    problems = []
    out = []
    for section in ("open_roots", "chain_debt"):
        byid = {}
        for e in reg.get(section, []):
            if not (e.get("id") and e.get("issue")):
                problems.append(f"REGISTER {section} entry without id+issue: {e}")
                continue
            if e["id"] in byid:
                problems.append(f"REGISTER {section}: duplicate entry {e['id']}")
            byid[e["id"]] = e
        out.append(byid)
    return out[0], out[1], problems


def is_terminal(node, roots, anchors, inputs_ids=frozenset()):
    if node in roots:
        return True
    if node in inputs_ids:
        # #656 (AC-R): a chain target that is a DECLARED input/instrument constant in the
        # ledger's inputs[] list grounds the chain — an experimental/instrument datum is a
        # legitimate terminal, same class as a root / PROOF / MEAS / provenance:E anchor.
        # Fail-closed: only ids ACTUALLY present in inputs[] terminate here; an id absent
        # from inputs[] (and not a root/terminal anchor) still falls through to unresolved.
        # Terminating here means the chain is GROUNDED (resolved), not FORCED (derived): e.g.
        # INST-f0 is a free input — #479's SELECTED tag carries its evidential weight, not this audit.
        return True
    a = anchors.get(node)
    if a is None:
        return False
    if a.get("status") in DEAD_STATUSES:
        return False  # a killed / incoherent / refuted anchor grounds nothing
    return anchor_grounds(node, a)


def _pinned_source(a):
    """`measured_source` present, a non-empty string, and not marked `unpinned…`."""
    ms = a.get("measured_source")
    return (
        isinstance(ms, str)
        and bool(ms.strip())
        and not ms.strip().startswith("unpinned")
    )


def meets_meas_rule(a):
    """The MEAS rule: a measurement provenance_kind AND a forcing status (fail-closed). Used for
    MEAS-* and, by issue #656 ruling R1, for every gated claim kind."""
    return (
        a.get("provenance_kind") in MEASUREMENT_PROVENANCE_KINDS
        and a.get("status") in FORCING_STATUSES
    )


def _declares_derived_claim(a):
    """The record's own `provenance_kind` says it is a derived claim (GATED_PROVENANCE_KINDS)."""
    return a.get("provenance_kind") in GATED_PROVENANCE_KINDS


def anchor_grounds(node, a):
    """Can the LIVE anchor `node` ground a chain? The per-kind rules above; fail closed."""
    if node.startswith("PROOF-"):
        return a.get("proof_state") == "verified"
    if node.startswith("MEAS-"):
        return meets_meas_rule(a)
    if node.startswith(PINNED_SOURCE_KINDS):
        if a.get("provenance_kind") in GATED_PROVENANCE_KINDS:
            # a record that DECLARES itself a derived claim (derivation / internal-compute)
            # owes a derivation chain; it cannot ground by being named REF/EXT/INST. The
            # qbp-oppenheimer Q4 ruling: such a tag is corrected to the record's true kind,
            # never just to ungate (REF-algebraic-crystallisation-paper, EXT-dm-*).
            return False
        if node.startswith(("REF-", "EXT-")):
            st = a.get("status")
            if not isinstance(st, str) or not st.strip() or st.strip() == "untested":
                return False  # missing, empty, non-string or untested: not terminal
        return _pinned_source(a)
    if node.startswith(STATED_RECORD_KINDS):
        # qbp-oppenheimer's F1 ruling on PR #882: a record that claims a derivation owes it.
        # It grounds only as a BARE definition / convention: no chain of its own and no
        # theory / derived-claim kind; otherwise it is walked, and grounds only if its own
        # chain does.
        if _as_list(a.get("prediction_chain")):
            return False  # any chain, even a self-reference: it is walked (a cycle fails closed)
        not_bare = (
            WISDOM_NOT_BARE_KINDS
            if node.startswith("WISDOM-")
            else DEFN_CONV_NOT_BARE_KINDS
        )
        if a.get("provenance_kind") in not_bare:
            return False
        d = a.get("description")
        return isinstance(d, str) and bool(d.strip())
    if node.startswith(OPEN_STATE_PREFIXES):
        return False  # issue #656 ruling R2: an open question grounds nothing
    if node.startswith(GATED_CHAIN_PREFIXES):
        # issue #656 ruling R1 (+ RT2-F1): a claim kind grounds itself only when tagged
        # experimental AND it meets the MEAS rule. A bare `provenance: "E"` tag does not ground
        # it, and an untagged `experiment` record is self-contradictory and grounds nothing
        return a.get("provenance") == "E" and meets_meas_rule(a)
    if _declares_derived_claim(a):
        # issue #656 RT2-F2: a record that declares itself a derived claim (derivation /
        # internal-compute) owes a chain whatever its prefix; a bare E tag never grounds it
        return False
    return a.get("provenance") == "E"


def chain_terminators(
    owner, start_ids, roots, principles, anchors, inputs_ids=frozenset()
):
    """Report-only (issue #857): every terminal id the owner's chain reaches, following the
    same edges and the same `is_terminal` as `walk_chain` (a seen-set on the current path
    stops cycles). Dead anchors and non-terminal dead ends contribute nothing."""
    found = set()

    def visit(node, path):
        if node in path:
            return
        if is_terminal(node, roots, anchors, inputs_ids):
            found.add(node)
            return
        if node in principles:
            for n in _as_list(principles[node].get("derived_from")):
                visit(n, path + [node])
            return
        a = anchors.get(node)
        if (
            a is not None
            and a.get("status") not in DEAD_STATUSES
            and not node.startswith(OPEN_STATE_PREFIXES)
        ):
            for n in _as_list(a.get("prediction_chain")):
                if n != node:
                    visit(n, path + [node])

    for s in start_ids:
        if s != owner:
            visit(s, [owner])
    return found


# Report-only grade (issue #857, qbp-oppenheimer 2026-12-02): a gated owner whose kind is a
# physics claim and whose EVERY terminator is a PROOF-* is "algebra-grounded; physical
# identification ungrounded". chain_debt measures chain STRUCTURE; this stops a closed chain
# being read as physics grounding. NOT a gate: it feeds no failure and no exit code.
PHYSICS_CLAIM_PREFIXES = ("PRED-", "INSIGHT-", "OBS-")
ALGEBRA_GROUNDED_LABEL = "algebra-grounded; physical identification ungrounded"


def algebra_grounded_owners(
    owners,
    roots,
    principles,
    anchors,
    inputs_ids,
    gated_owner,
    not_grounded=frozenset(),
):
    """[(owner, sorted terminators, also_ungrounded)] for the grade above: a gated PRED-/
    INSIGHT-/OBS- owner that reaches at least one terminal id and EVERY terminal id it
    reaches is a PROOF-* (qbp-oppenheimer's definition, issue #857). `also_ungrounded` is
    True when the owner ALSO carries a dangling path or cites an id missing from the ledger
    (`not_grounded`, passed by the audit): the grade still lists it, flagged, so a
    half-grounded chain is never hidden and never read as fully grounded."""
    out = []
    for owner, chain in owners:
        if not owner.startswith(PHYSICS_CLAIM_PREFIXES) or not gated_owner(owner):
            continue
        terms = chain_terminators(
            owner, _as_list(chain), roots, principles, anchors, inputs_ids
        )
        if terms and all(t.startswith("PROOF-") for t in terms):
            out.append((owner, sorted(terms), owner in not_grounded))
    return out


def walk_chain(owner, start_ids, roots, principles, anchors, inputs_ids=frozenset()):
    """DFS from the owner's chain. Returns (unresolved_ids, dangling_paths, cycles)."""
    unresolved, dangling, cycles = [], [], []

    def visit(node, path):
        if node in path:
            cycles.append(" -> ".join(path[path.index(node) :] + [node]))
            return
        if is_terminal(node, roots, anchors, inputs_ids):
            return
        if node in principles:
            nxt = _as_list(principles[node].get("derived_from"))
            if not nxt:
                dangling.append(" -> ".join(path + [node]) + " (empty derived_from)")
            for n in nxt:
                visit(n, path + [node])
            return
        if node in anchors:
            if anchors[node].get("status") in DEAD_STATUSES:
                # a dead anchor is the END of a path, never a node to recurse through: the
                # chain must ground elsewhere (PR #658 round-2 NF-1)
                dangling.append(
                    " -> ".join(path + [node])
                    + f" (dead anchor, status {anchors[node].get('status')}: grounds nothing)"
                )
                return
            if node.startswith(OPEN_STATE_PREFIXES):
                # issue #656 ruling R2: an open-state step ends the path as dangling; the
                # walker never recurses through an open question
                dangling.append(
                    " -> ".join(path + [node])
                    + " (open-state record: grounds nothing, not a pass-through)"
                )
                return
            nxt = [
                x for x in _as_list(anchors[node].get("prediction_chain")) if x != node
            ]
            if not nxt:
                dangling.append(
                    " -> ".join(path + [node]) + " (empty prediction_chain)"
                )
            for n in nxt:
                visit(n, path + [node])
            return
        unresolved.append((node, " -> ".join(path + [node])))

    starts = [x for x in start_ids if x != owner]
    if not starts and not is_terminal(owner, roots, anchors, inputs_ids):
        dangling.append(f"{owner} (empty chain)")
    for s in starts:
        visit(s, [owner])
    return unresolved, dangling, cycles


def forcing_grounds_pa(rec, anchors):
    """Report-only (Refs #692): the proof-assurance grade of each PROOF-*/MEAS- ground a
    root is `forced_by`. For every such ground it reports pa_local / pa_effective (the
    grades the encoder recomputes from Notary evidence and #701's reconcile guards against
    hand-edits) and whether that ground currently forces — the same per-ground test
    sort_root applies (`PROOF-*` verified / `MEAS-*` in a forcing status, and not dead).

    This SURFACES PA next to the `proof_state` verdict sort_root already uses; it is
    visibility ONLY and feeds nothing — not sort_root, not the buckets, not the failures,
    not the exit code. A `verified` ground with pa_effective 0 (proof checks in-ledger but
    carries no Notary PA-evidence yet) is exactly what this makes visible without changing
    what forces. Gating forcing on PA is a separate, architecture-ruled decision (#692).
    """
    out = []
    for aid in _as_list(rec.get("forced_by")):
        if not isinstance(aid, str) or not aid.startswith(TERMINAL_ANCHOR_PREFIXES):
            continue
        a = anchors.get(aid)
        if not isinstance(a, dict):  # missing or malformed anchor -> empty, never raise
            a = {}
        forces = bool(
            a.get("status") not in DEAD_STATUSES
            and (
                (aid.startswith("PROOF-") and a.get("proof_state") == "verified")
                or (aid.startswith("MEAS-") and a.get("status") in FORCING_STATUSES)
            )
        )
        out.append(
            {
                "id": aid,
                "pa_local": a.get("pa_local"),
                "pa_effective": a.get("pa_effective"),
                "forces": forces,
            }
        )
    return out


def terminator_pa(anchors):
    """Report-only (Refs #692): PA grade of every PROOF-*/MEAS- anchor root_audit accepts as
    a chain TERMINATOR (is_terminal / anchor_grounds: a live PROOF-* with proof_state verified,
    a live MEAS-* with a measurement provenance and a forcing status, issue #857). A live
    chain that reaches such a node is treated as resolved-and-terminated regardless of PA;
    this surfaces each terminator's pa_local / pa_effective so a `verified`-but-PA-0
    terminator (proof checks in-ledger, no Notary PA-evidence recorded yet) is visible on the
    report. Visibility ONLY — it feeds no termination verdict, no failure, no exit code. This
    is the broad surface for #692: it is the terminator pool, not just root forcings."""
    out = []
    for aid, a in anchors.items():
        if not (isinstance(aid, str) and aid.startswith(TERMINAL_ANCHOR_PREFIXES)):
            continue
        if not isinstance(a, dict) or a.get("status") in DEAD_STATUSES:
            continue  # dead anchors are not terminators (is_terminal rejects them)
        if not anchor_grounds(aid, a):
            continue  # issue #857: an unverified PROOF / a non-measurement MEAS grounds nothing
        out.append(
            {
                "id": aid,
                "proof_state": a.get("proof_state"),
                "status": a.get("status"),
                "pa_local": a.get("pa_local"),
                "pa_effective": a.get("pa_effective"),
            }
        )
    return out


def _pa_tally(pa_rows, key="pa_effective"):
    """Report-only: {pa value -> count} over PA rows, for the summary lines."""
    return Counter(r.get(key) for r in pa_rows)


def audit(ledger, open_roots_reg, chain_debt_reg, register_problems):
    roots, retired, principles, anchors, pop_problems, warnings, smuggled = collect(
        ledger
    )
    # #656 (AC-R): ids declared in the ledger's inputs[] list are valid chain terminators
    # (input/instrument constants). Fail-closed — only ids literally present here terminate.
    inputs_ids = frozenset(
        r["id"]
        for r in _as_list(ledger.get("inputs"))
        if isinstance(r, dict) and isinstance(r.get("id"), str)
    )
    failures = list(pop_problems) + list(register_problems)
    for sid, (where, _) in smuggled.items():
        reg = open_roots_reg.get(sid)
        if reg is None:
            failures.append(
                f"SMUGGLED ROOT {sid}: a root-prefixed id living in {where}[] — roots live in "
                f"{ROOT_LISTS} where the root gate sees them; rename it out of the root prefix "
                f"space or move it, and register it meanwhile"
            )
        else:
            warnings.append(
                f"registered smuggled root {sid} in {where}[] (issue {reg.get('issue')})"
            )

    sorted_roots = OrderedDict()
    forcing_pa = (
        OrderedDict()
    )  # report-only (Refs #692): PA of each root's forcing grounds
    for rid, (where, rec) in roots.items():
        b, why = sort_root(rec, anchors)
        fg = forcing_grounds_pa(rec, anchors)
        if fg:
            forcing_pa[rid] = fg
        reg = open_roots_reg.get(rid)
        if b is None and reg is None:
            failures.append(
                f"UNSORTED ROOT {rid} ({where}): {why} — sorts into no bucket (needs "
                f"{BUCKET[1]}/{BUCKET[2]} forcing, or {BUCKET[3]} kill_condition + open) "
                f"and is not in the register's open_roots"
            )
        elif b is not None and reg is not None:
            failures.append(
                f"STALE REGISTER open_roots {rid}: now sorts into {BUCKET[b]} ({why}) — "
                f"remove the entry (shrink-only; issue {reg.get('issue')})"
            )
        sorted_roots[rid] = (where, b, why, reg)
    for rid in open_roots_reg:
        if rid not in roots and rid not in smuggled:
            failures.append(
                f"STALE REGISTER open_roots {rid}: no such root in the ledger — remove it"
            )

    # Chains. Owners: every principle and every non-terminal anchor.
    unresolved_by_id = OrderedDict()  # missing id -> [owners]
    dangling_by_owner = OrderedDict()  # owner -> [paths]
    cycles_by_owner = OrderedDict()

    def gated_owner(o):
        # termination obligation = the ledger says it is a derived claim: by id prefix OR by
        # its declared provenance_kind (never by volume — PATTERN-02)
        if o in anchors and anchors[o].get("status") in DEAD_STATUSES:
            return False  # a killed / incoherent / refuted claim has no live derivation obligation
        return (
            o in principles
            or o.startswith(GATED_CHAIN_PREFIXES)
            or (
                o in anchors
                and anchors[o].get("provenance_kind") in GATED_PROVENANCE_KINDS
            )
        )

    owners = [(pid, _as_list(p.get("derived_from"))) for pid, p in principles.items()]
    owners += [(aid, _as_list(a.get("prediction_chain"))) for aid, a in anchors.items()]
    dead_owners = [
        o
        for o, _ in owners
        if o in anchors and anchors[o].get("status") in DEAD_STATUSES
    ]
    dead_terminators_hit = (
        Counter()
    )  # dead anchor id -> number of live chains that reach it
    for owner, chain in owners:
        if owner in dead_owners:
            continue
        for node in _as_list(chain):
            a = anchors.get(node)
            if a is not None and a.get("status") in DEAD_STATUSES:
                dead_terminators_hit[node] += 1
    for owner, chain in owners:
        unresolved, dangling, cycles = walk_chain(
            owner, chain, roots, principles, anchors, inputs_ids
        )
        for mid, path in unresolved:
            unresolved_by_id.setdefault(mid, []).append(path)
        if dangling:
            dangling_by_owner[owner] = dangling
        if cycles:
            cycles_by_owner[owner] = cycles

    used_debt = set()
    for mid, paths in unresolved_by_id.items():
        if mid in chain_debt_reg:
            used_debt.add(mid)
        else:
            failures.append(
                f"CHAIN UNRESOLVED {mid}: cited but not in the ledger — via "
                f"{paths[0]}" + (f" (+{len(paths)-1} more)" if len(paths) > 1 else "")
            )
    for owner, cycs in cycles_by_owner.items():
        for c in cycs:
            failures.append(f"CHAIN CYCLE {owner}: {c}")
    ungated_dangling = Counter()
    for owner, paths in dangling_by_owner.items():
        if gated_owner(owner):
            if owner in chain_debt_reg:
                used_debt.add(owner)
            else:
                failures.append(
                    f"CHAIN DANGLING {owner}: does not terminate in "
                    f"a grounding terminal (root, input, or an anchor passing its kind's rule) — {paths[0]}"
                )
        else:
            ungated_dangling[owner.split("-")[0]] += 1
    for did, e in chain_debt_reg.items():
        if did not in used_debt:
            failures.append(
                f"STALE REGISTER chain_debt {did}: no longer unresolved/dangling — remove the "
                f"entry (shrink-only; issue {e.get('issue')})"
            )

    # an owner is only fully grounded if NO path dangles and NO cited id is missing
    not_grounded = (
        set(dangling_by_owner)
        | set(cycles_by_owner)
        | {
            path.split(" -> ")[0]
            for paths in unresolved_by_id.values()
            for path in paths
        }
    )
    algebra_grounded = algebra_grounded_owners(
        owners, roots, principles, anchors, inputs_ids, gated_owner, not_grounded
    )
    return {
        "algebra_grounded": algebra_grounded,
        "roots": sorted_roots,
        "retired": retired,
        "unresolved": unresolved_by_id,
        "dangling": dangling_by_owner,
        "cycles": cycles_by_owner,
        "ungated_dangling": ungated_dangling,
        "gated_owner": gated_owner,
        "warnings": warnings,
        "dead_owners": dead_owners,
        "dead_terminators_hit": dead_terminators_hit,
        "dead_forcings": [
            f for f in failures if f.startswith("UNSORTED ROOT") and "dead anchors" in f
        ],
        "failures": failures,
        "n_principles": len(principles),
        "n_anchors": len(anchors),
        "n_owners": len(owners),
        # report-only (Refs #692): PA of forcing grounds + of the full terminator pool. Pure
        # visibility — none of these feed failures or the exit code by design.
        "forcing_pa": forcing_pa,
        "forcing_pa_summary": Counter(
            g["pa_effective"] for gs in forcing_pa.values() for g in gs if g["forces"]
        ),
        "terminator_pa": terminator_pa(anchors),
    }


def write_report(res, path, ledger_path, register_path):
    L = ["# Root audit report (issue #654 D6)", ""]
    L.append(f"Ledger: `{ledger_path}` — register: `{register_path}`")
    L += [
        "",
        "## Scope of the root population",
        "",
        f"Roots are the id-bearing records of the root lists {list(ROOT_LISTS)} (plus any "
        "root-prefixed id found elsewhere, reported as smuggled). A ledger may carry roots the "
        "programme names but has not yet encoded as records — e.g. the #654 D6 expectation of "
        "six roots (AXIOM-1, POST-hosting, the rule, META-2, the crystal definition, the "
        "state-space identification) against the three records below: POST-hosting and META-2 "
        "are not encoded until the #652 encode lands; the rule (#635), the crystal definition and "
        "the state-space identification live inside other records under non-root prefixes and "
        "are outside this gate's reach until encoded as roots. The gate audits what is written, "
        "and says so.",
    ]
    L += ["", "## Roots (whole population of the root lists)", ""]
    L.append("| Root | lives in | bucket | reason | register issue |")
    L.append("|---|---|---|---|---|")
    for rid, (where, b, why, reg) in res["roots"].items():
        bl = BUCKET[b] if b else "UNSORTED"
        L.append(
            f"| {rid} | {where} | {bl} | {why} | {reg.get('issue') if reg else ''} |"
        )
    if res["retired"]:
        L += ["", "## Retired (bucket-4, reported not gated)", ""]
        for rid, (where, rec) in res["retired"].items():
            L.append(f"- {rid} ({where})")
    cnt = Counter(b for (_, b, _, _) in res["roots"].values())
    L += ["", "## Counts", "", "| bucket | roots |", "|---|---|"]
    for b in (1, 2, 3):
        L.append(f"| {BUCKET[b]} | {cnt.get(b, 0)} |")
    L.append(f"| UNSORTED (registered or failing) | {cnt.get(None, 0)} |")
    L.append(f"| {BUCKET[4]} | {len(res['retired'])} |")
    fpa = res.get("forcing_pa", {})
    fsum = res.get("forcing_pa_summary", Counter())
    tpa = res.get("terminator_pa", [])
    ttally = _pa_tally(tpa)

    def _tally_str(c):
        return (
            ", ".join(
                f"PA-{k}×{v}" for k, v in sorted(c.items(), key=lambda kv: str(kv[0]))
            )
            or "none"
        )

    L += [
        "",
        "## PA of the grounds root_audit counts (report-only — Refs #692)",
        "",
        "Report-only: the proof-assurance grade (pa_local / pa_effective, recomputed from "
        "Notary evidence and reconcile-guarded by #701) of the PROOF-*/MEAS- grounds this gate "
        "relies on. It SURFACES PA next to the `proof_state` / `status` verdict the gate "
        "already uses; it does NOT gate anything — no bucket, chain-termination verdict, failure "
        "or exit code changes. A `verified` ground with pa_effective 0 means the proof checks "
        "in-ledger but has no Notary PA-evidence recorded yet. Gating on PA is a separate, "
        "architecture-ruled decision (#692).",
        "",
        f"### Chain terminator pool ({len(tpa)})",
        "",
        "Every non-dead PROOF-*/MEAS- anchor `is_terminal` accepts — the pool a live chain MAY "
        "terminate at, not only those some chain currently reaches. (Count is the pool size.)",
        "",
        f"pa_effective tally: {_tally_str(ttally)}",
        "",
        "| terminator | proof_state | status | pa_local | pa_effective |",
        "|---|---|---|---|---|",
    ]
    for t in tpa:
        L.append(
            f"| {t['id']} | {t.get('proof_state') or ''} | {t.get('status') or ''} | "
            f"{t['pa_local']} | {t['pa_effective']} |"
        )
    L += [
        "",
        f"### Root forcings ({sum(len(g) for g in fpa.values())}) — grounds a root is forced_by",
        "",
        "`ground forces?` is this ground's per-ground forcing *capability* (the sort_root test), "
        "NOT the root's outcome: sort_root rejects the whole root if any co-ground is dead/missing, "
        "so a `yes` ground can still sit under an UNSORTED root (see the Roots table for the bucket).",
        "",
        f"pa_effective tally (forcing grounds only): {_tally_str(fsum)}",
        "",
        "| Root | ground | ground forces? | pa_local | pa_effective |",
        "|---|---|---|---|---|",
    ]
    for rid, grounds in fpa.items():
        for g in grounds:
            L.append(
                f"| {rid} | {g['id']} | {'yes' if g['forces'] else 'no'} | "
                f"{g['pa_local']} | {g['pa_effective']} |"
            )
    L += [
        "",
        f"## Chains: {res['n_principles']} principles + {res['n_anchors']} anchors; "
        f"{res['n_owners']} chain owners walked",
        "",
        f"### Unresolved ids ({len(res['unresolved'])}) — gated for every owner",
        "",
    ]
    for mid, paths in res["unresolved"].items():
        L.append(f"- `{mid}` cited via: " + "; ".join(paths))
    gated = {o: p for o, p in res["dangling"].items() if res["gated_owner"](o)}
    L += [
        "",
        f"### Dangling gated chains — principles / "
        + " / ".join(f"{p}*" for p in GATED_CHAIN_PREFIXES)
        + f" / derived-claim provenance_kind ({len(gated)})",
        "",
    ]
    for owner, paths in gated.items():
        L.append(f"- `{owner}`: " + "; ".join(paths))
    L += ["", f"### Cycles ({len(res['cycles'])})", ""]
    for owner, cycs in res["cycles"].items():
        L.append(f"- `{owner}`: " + "; ".join(cycs))
    other = {o: p for o, p in res["dangling"].items() if not res["gated_owner"](o)}
    L += [
        "",
        f"### Reported, not gated — ungated kinds (open-state, dead, terminal/input, "
        f"and prefixes the per-kind ruling leaves to issue #722) with non-terminating chains "
        f"({len(other)})",
        "",
        "| kind | owners |",
        "|---|---|",
    ]
    for k, n in sorted(res["ungated_dangling"].items()):
        L.append(f"| {k} | {n} |")
    L += [""]
    for owner, paths in other.items():
        L.append(f"- `{owner}`: " + "; ".join(paths))
    L += [
        "",
        "## What can ground a chain (issue #857, report-only description of `is_terminal`)",
        "",
        "| kind | grounds a chain only when |",
        "|---|---|",
        "| PROOF-* | `proof_state: verified` |",
        "| MEAS-* | `provenance_kind` is a measurement kind "
        f"({', '.join(MEASUREMENT_PROVENANCE_KINDS)}) AND a forcing status ({', '.join(FORCING_STATUSES)}) |",
        "| REF-*, EXT-* | status is not `untested` AND `measured_source` is present and pinned "
        "(not `unpinned…`) AND the record does not declare itself a derived claim "
        f"({', '.join(GATED_PROVENANCE_KINDS)}) |",
        "| INST-* | pinned `measured_source`, not a derived-claim kind (an id in `inputs[]` is terminal already) |",
        "| DEFN-*, CONV-*, WISDOM-* | a BARE definition: non-empty `description`, no `prediction_chain` of its own, no "
        f"{'/'.join(DEFN_CONV_NOT_BARE_KINDS)} `provenance_kind` (WISDOM also not "
        "`theory`); otherwise it is walked |",
        "| gated claim kinds ("
        + ", ".join(f"{p}*" for p in GATED_CHAIN_PREFIXES)
        + ") | `provenance: E` AND the MEAS rule (a measurement `provenance_kind` AND a forcing "
        "status); a bare E tag does not ground them (issue #656 R1, RT2-F1) |",
        "| "
        + ", ".join(f"{p}*" for p in OPEN_STATE_PREFIXES)
        + " | never; a path that reaches one dangles at it (issue #656 R2) |",
        "| any other kind | `provenance: E` (legacy experimental-fact rule), never when its "
        f"`provenance_kind` is {'/'.join(GATED_PROVENANCE_KINDS)} (issue #656 RT2-F2) |",
        "",
        "Every rule fails closed (a missing field means not terminal) and a dead status grounds "
        "nothing. `status` on a non-numeric REF/EXT record is informational, not a fit: its only "
        "role here is the `untested` exclusion.",
        "",
        f"## {ALGEBRA_GROUNDED_LABEL} — report-only ({len(res.get('algebra_grounded', []))})",
        "",
        "Gated PRED-/INSIGHT-/OBS- owners whose every terminator is a PROOF-*. An owner that "
        "also carries a dangling path or cites a missing id is listed and flagged, never hidden. NOT a gate: "
        "`chain_debt` measures chain structure, and this grade stops a closed chain being read "
        "as physics grounding. The mathematics terminates; the physical identification does not.",
        "",
    ]
    for owner, terms, half in res.get("algebra_grounded", []):
        L.append(
            f"- `{owner}` <- "
            + ", ".join(f"`{t}`" for t in terms)
            + (
                " — ALSO has a dangling path or a missing id (not fully grounded)"
                if half
                else ""
            )
        )
    L += [
        "",
        f"## Dead anchors (status killed / incoherent / refuted) — visibility (qbp-implementor, live-test 1336)",
        "",
        "A dead anchor carries no derivation obligation of its own AND satisfies nobody else's: it is",
        "not a terminator and not a forcing. Marking an anchor dead is a reviewed status change; this",
        "section makes a wave of such changes visible on the report, not only in a diff.",
        "",
        f"- dead owners (ungated for termination): {len(res['dead_owners'])} — "
        + (", ".join(f"`{o}`" for o in res["dead_owners"]) or "none"),
        f"- dead anchors reached directly by live chains (each such chain must ground elsewhere): "
        f"{len(res['dead_terminators_hit'])} — "
        + (
            ", ".join(
                f"`{k}` (×{v})" for k, v in res["dead_terminators_hit"].most_common()
            )
            or "none"
        ),
        f"- roots rejected for a dead `forced_by`: {len(res['dead_forcings'])}",
    ]
    if res.get("kill_routes") is not None:
        L += [
            "",
            "## Open-root kill entries — route status (schema 0.3.4; anti-laundering tag)",
            "",
            "| root | closure | discharge | status | kill (excerpt) |",
            "|---|---|---|---|---|",
        ]
        for rid, key, closure, d, tag, ex in res["kill_routes"]:
            L.append(f"| {rid} | {closure} | {d or ''} | {tag} | {ex}… |")
    L += ["", f"## Warnings ({len(res['warnings'])})", ""]
    for w in res["warnings"]:
        L.append(f"- {w}")
    verdict = "PASS" if not res["failures"] else f"FAIL ({len(res['failures'])})"
    L += ["", f"## Gate: {verdict}", ""]
    for f in res["failures"]:
        L.append(f"- {f}")
    with open(path, "w", encoding="utf-8") as f:
        f.write("\n".join(L) + "\n")


def main():
    ap = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    ap.add_argument("--ledger", default=DEFAULT_LEDGER)
    ap.add_argument("--register", default=DEFAULT_REGISTER)
    ap.add_argument("--report-md", default=None, help="write the D6 retro report")
    args = ap.parse_args()

    with open(args.ledger, encoding="utf-8") as f:
        ledger = json.load(f)
    open_roots_reg, chain_debt_reg, reg_problems = load_register(args.register)
    res = audit(ledger, open_roots_reg, chain_debt_reg, reg_problems)
    res["kill_routes"] = kill_routes(
        ledger, {a["id"]: a for a in ledger.get("anchors", []) if isinstance(a, dict)}
    )
    if args.report_md:
        write_report(res, args.report_md, args.ledger, args.register)

    cnt = Counter(b for (_, b, _, _) in res["roots"].values())
    gated = sum(1 for o in res["dangling"] if res["gated_owner"](o))
    print(
        f"roots {len(res['roots'])}: {BUCKET[1]}={cnt.get(1, 0)} {BUCKET[2]}={cnt.get(2, 0)} "
        f"{BUCKET[3]}={cnt.get(3, 0)} unsorted={cnt.get(None, 0)} "
        f"(registered open_roots={len(open_roots_reg)}); retired={len(res['retired'])}; "
        f"chains: unresolved ids={len(res['unresolved'])}, dangling gated={gated}, "
        f"cycles={len(res['cycles'])}, reported-only dangling="
        f"{sum(res['ungated_dangling'].values())} (registered chain_debt={len(chain_debt_reg)}; "
        f"report-only, {ALGEBRA_GROUNDED_LABEL}={len(res['algebra_grounded'])}, "
        f"of which also ungrounded={sum(1 for _, _, h in res['algebra_grounded'] if h)}); "
        f"warnings={len(res['warnings'])}"
    )
    ttally = _pa_tally(res.get("terminator_pa", []))
    t_total = sum(ttally.values())
    t_pa0 = ttally.get(0, 0)
    t_ge1 = sum(v for k, v in ttally.items() if isinstance(k, int) and k >= 1)
    n_forcings = sum(len(g) for g in res.get("forcing_pa", {}).values())
    print(
        f"PA (report-only, Refs #692): {t_total} chain terminators "
        f"(pa_effective 0={t_pa0}, >=1={t_ge1}, other={t_total - t_pa0 - t_ge1}); "
        f"{n_forcings} root-forcing grounds"
    )
    if res["failures"]:
        print(f"FAIL ({len(res['failures'])}):")
        for f in res["failures"]:
            print("  " + f)
        return 1
    print(
        "PASS: every root sorted or registered (shrink-only); every gated chain resolves "
        "and terminates in a grounding terminal (a root, an input, or an anchor that passes its kind's rule, see anchor_grounds) or is registered; no cycles."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
