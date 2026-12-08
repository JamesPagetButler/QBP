#!/usr/bin/env python3
"""Tests for scripts/list_numeric_anchors.py (QBP #479).

Per docs/cth/proof-anchor-best-practices.md ("a gate is judged by what it catches") the
centrepiece is a set of ADVERSARIAL synthetic ledgers: bools and string-numbers that must
NOT count as numeric, bookkeeping fields that must be excluded, a drifted override quote
that must raise, a chain cycle that must terminate, one record per OWN tag rule so the
precedence order is pinned, and a small chain fixture for the EFFECTIVE tag (AC4 Q4: a
SELECTED ancestor, a dangling ancestor, a clean FORCED chain, a neutral non-anchor node).
The real ledger is then checked for structural invariants only (every numeric anchor gets
exactly one own and one effective tag; effective ≤ own; overrides verify; the dangling report
is consistent with the collections) — counts are recorded in the proposal doc, not pinned
here, because the ledger moves.

Run: python3 scripts/test_list_numeric_anchors.py
(also pytest-collectible: python3 -m pytest scripts/test_list_numeric_anchors.py)
"""

from __future__ import annotations

import copy
import importlib.util
import json
import os
import re
import subprocess
import sys
import tempfile
from typing import Any, Dict, List

HERE = os.path.dirname(os.path.abspath(__file__))
SCRIPT = os.path.join(HERE, "list_numeric_anchors.py")


def _check(cond: bool, msg: str) -> None:
    """`assert` that survives `python3 -O`."""
    if not cond:
        raise AssertionError(msg)


def _load():
    spec = importlib.util.spec_from_file_location("list_numeric_anchors", SCRIPT)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


M = _load()


def _anchor(aid: str, **kw: Any) -> Dict[str, Any]:
    base: Dict[str, Any] = {
        "id": aid,
        "name": aid,
        "tier": 2,
        "provenance": "T",
        "status": "untested",
        "description": "synthetic",
        "prediction_chain": [],
        "provenance_kind": "theory",
    }
    base.update(kw)
    return base


def _ledger(
    anchors: List[Dict[str, Any]], inputs=None, **collections: List[Dict[str, Any]]
) -> Dict[str, Any]:
    led: Dict[str, Any] = {
        "programme": "SYN",
        "version": "0.0.0",
        "schema_version": "v0.3",
        "anchors": anchors,
        "inputs": inputs or [],
    }
    led.update(collections)  # e.g. derived_principles=[{"id": "DERIV-x", ...}]
    return led


# ── numeric detection ────────────────────────────────────────────────────────


def test_numeric_detection_excludes_bool_string_empty_and_bookkeeping():
    _check(M.is_numeric_value(3) and M.is_numeric_value(2.5), "ints/floats are numeric")
    _check(not M.is_numeric_value(True), "bool is not numeric")
    _check(not M.is_numeric_value("128.05"), "string-typed number is not numeric")
    _check(
        not M.is_numeric_value([]) and not M.is_numeric_value({}), "empty containers"
    )
    _check(M.is_numeric_value([1, 2.0]), "numeric list")
    _check(
        M.is_numeric_value([1, "x"]), "mixed list with a numeric leaf IS numeric (G1)"
    )
    _check(not M.is_numeric_value(["x", {"a": "b"}]), "container with no numeric leaf")
    _check(
        M.is_numeric_value({"test_type": "IFU", "F_max_best_fit": 13.4}),
        "mixed experimental_backing dict counts (PRED-a0-redshift-linear case)",
    )
    _check(M.is_numeric_value({"a": {"b": 1}}), "nested numeric dict")
    a = _anchor("X-bookkeeping", tier=3, sorry_count=0, pa_local=2, pa_effective=1)
    _check(M.numeric_fields(a) == {}, "bookkeeping-only record is NOT numeric")
    b = _anchor("X-num", measured_value=1.0)
    _check(M.numeric_fields(b) == {"measured_value": 1.0}, "measured_value counts")
    led = _ledger([a, b])
    _check(
        [x["id"] for x in M.list_numeric_anchors(led)] == ["X-num"], "inclusion rule"
    )


# ── rule precedence ──────────────────────────────────────────────────────────


def _rows(led):
    return {r["id"]: r for r in M.classify_all(led)}


def test_rule_fit_beats_everything():
    led = _ledger(
        [
            _anchor("FIT-x", predicted_value=3.0, prediction_chain=["INST-p"]),
            _anchor(
                "PRED-y",
                predicted_value=1.0,
                independent=False,
                provenance_kind="proof",
            ),
        ],
        inputs=[{"id": "INST-p", "name": "p", "type": "input", "status": "measurable"}],
    )
    r = _rows(led)
    _check(
        r["FIT-x"]["tag"] == "SELECTED" and r["FIT-x"]["rule"] == "R-FIT", "FIT- prefix"
    )
    _check(r["PRED-y"]["rule"] == "R-FIT", "independent:false")
    _check(r["FIT-x"]["ac3_note"] == M.G2_TRIVIAL_NOTE, "AC3 note on SELECTED")


def test_effective_free_parameter_direct_and_inherited_with_dof():
    # AC4 Q4: a free parameter in the chain never changes the OWN tag; it sets the EFFECTIVE
    # tag to SELECTED (direct or inherited) and the closure-wide dof.
    led = _ledger(
        [
            _anchor(
                "MEAS-a", predicted_value=1.0, prediction_chain=["INST-p", "PROOF-q"]
            ),
            _anchor("MEAS-b", predicted_value=1.0, prediction_chain=["MEAS-a"]),
            _anchor(
                "MEAS-c", predicted_value=1.0, prediction_chain=["MEAS-a", "INST-r"]
            ),
            _anchor("PROOF-q", predicted_value=7),
        ],
        inputs=[
            {"id": "INST-p", "name": "p", "type": "input", "status": "measurable"},
            {"id": "INST-r", "name": "r", "type": "input", "status": "irreducible"},
        ],
    )
    r = _rows(led)
    for aid in ("MEAS-a", "MEAS-b", "MEAS-c"):
        _check(r[aid]["tag_effective"] == "SELECTED", f"{aid}: effective SELECTED")
        _check(r[aid]["ac3_note"] == M.G2_TRIVIAL_NOTE, f"{aid}: AC3 note on effective")
    # direct: the record's OWN chain names the input => own SELECTED (R-FREE)
    _check(
        r["MEAS-a"]["tag"] == "SELECTED"
        and r["MEAS-a"]["rule"] == "R-FREE"
        and r["MEAS-a"]["free_params_own"] == ["INST-p"]
        and r["MEAS-a"]["dof"] == 1
        and r["MEAS-a"]["effective_via"] == [],
        "direct INST => own SELECTED, nothing on the chain lowered it further",
    )
    # inherited only: own tag ignores the inheritance; the effective side carries it
    _check(
        r["MEAS-b"]["tag"] == "UNDECIDED"
        and r["MEAS-b"]["rule"] == "default"
        and r["MEAS-b"]["free_params_own"] == []
        and r["MEAS-b"]["dof"] == 1
        and r["MEAS-b"]["effective_via"] == ["INST-p", "MEAS-a"],
        "inherited INST: own UNDECIDED, effective SELECTED via MEAS-a and INST-p",
    )
    _check(
        r["MEAS-c"]["rule"] == "R-FREE"
        and r["MEAS-c"]["free_params_own"] == ["INST-r"]
        and r["MEAS-c"]["dof"] == 2
        and r["MEAS-c"]["free_params"] == ["INST-p", "INST-r"],
        "direct INST-r + inherited INST-p: dof=2",
    )
    _check(
        r["PROOF-q"]["tag"] == "UNDECIDED"
        and r["PROOF-q"]["tag_effective"] == "UNDECIDED"
        and r["PROOF-q"]["effective_via"] == [],
        "no chain: effective == own, nothing set it",
    )


def test_effective_cycle_terminates():
    led = _ledger(
        [
            _anchor("A-1", predicted_value=1, prediction_chain=["A-2"]),
            _anchor("A-2", predicted_value=1, prediction_chain=["A-1", "INST-p"]),
        ],
        inputs=[{"id": "INST-p", "name": "p", "type": "input", "status": "measurable"}],
    )
    r = _rows(led)
    _check(
        r["A-1"]["tag_effective"] == "SELECTED"
        and r["A-2"]["tag_effective"] == "SELECTED",
        "cycle-safe closure",
    )


def test_effective_weakest_link_fixture():
    """The AC4 Q4 fixture: SELECTED ancestor / dangling ancestor / clean FORCED chain /
    UNDECIDED ancestor / neutral non-anchor node. SELECTED < UNDECIDED < FORCED."""
    led = _ledger(
        [
            # leaves
            _anchor(
                "OBS-ext", measured_value=1.0, provenance_kind="experiment"
            ),  # FORCED R-EXT
            _anchor(
                "OBS-sel", predicted_value=1.0, independent=False
            ),  # SELECTED R-FIT
            _anchor("PRED-und", predicted_value=2.0),  # UNDECIDED default
            # (1) clean FORCED chain: measured-only over a FORCED leaf and resolved non-anchor
            #     terminals (a derived principle and an axiom) — neutral, never lowering
            _anchor(
                "Q-forced",
                measured_value=3.0,
                prediction_chain=["OBS-ext", "DERIV-neutral", "AXIOM-1"],
            ),
            # (2) SELECTED ancestor lowers a FORCED own tag to SELECTED
            _anchor(
                "Q-sel", measured_value=3.0, prediction_chain=["OBS-ext", "OBS-sel"]
            ),
            # (3) dangling ancestor lowers FORCED to UNDECIDED and is named
            _anchor("Q-dang", measured_value=3.0, prediction_chain=["PROOF-missing"]),
            # (4) UNDECIDED ancestor lowers FORCED to UNDECIDED
            _anchor("Q-und", measured_value=3.0, prediction_chain=["PRED-und"]),
            # (5) SELECTED own stays SELECTED over a dangling ancestor (min), dangling still named
            _anchor(
                "FIT-dang", predicted_value=1.0, prediction_chain=["PROOF-missing"]
            ),
            # (6) inherited through a non-numeric anchor
            _anchor("PROOF-nonnumeric", prediction_chain=["OBS-sel"]),
            _anchor(
                "Q-via-nonnum",
                measured_value=1.0,
                prediction_chain=["PROOF-nonnumeric"],
            ),
        ],
        derived_principles=[{"id": "DERIV-neutral", "statement": "neutral node"}],
        axioms=[{"id": "AXIOM-1", "statement": "root"}],
    )
    r = _rows(led)
    _check("PROOF-nonnumeric" not in r, "non-numeric anchor is not a row")
    rep = M.dangling_report(led)
    _check(
        {d["id"] for d in rep["dangling"]} == {"PROOF-missing"}
        and {e["id"]: e["collection"] for e in rep["resolved_elsewhere"]}
        == {"DERIV-neutral": "derived_principles", "AXIOM-1": "axioms"},
        "AXIOM-1 / DERIV-neutral resolve in their sections, not dangling",
    )
    q = r["Q-forced"]
    _check(
        q["tag"] == "FORCED"
        and q["tag_effective"] == "FORCED"
        and q["effective_via"] == []
        and q["dangling"] == []
        and q["dof"] == 0,
        "clean FORCED chain stays FORCED; AXIOM-1 and the DERIV node are terminals",
    )
    q = r["Q-sel"]
    _check(
        q["tag"] == "FORCED"
        and q["tag_effective"] == "SELECTED"
        and q["effective_via"] == ["OBS-sel"]
        and q["ac3_note"] == M.G2_TRIVIAL_NOTE,
        "SELECTED ancestor => effectively SELECTED (via named, AC3 note carried)",
    )
    q = r["Q-dang"]
    _check(
        q["tag"] == "FORCED"
        and q["tag_effective"] == "UNDECIDED"
        and q["effective_via"] == ["PROOF-missing"]
        and q["dangling"] == ["PROOF-missing"],
        "dangling ancestor => UNDECIDED-until-resolved, id named",
    )
    q = r["Q-und"]
    _check(
        q["tag_effective"] == "UNDECIDED" and q["effective_via"] == ["PRED-und"],
        "UNDECIDED ancestor lowers FORCED",
    )
    q = r["FIT-dang"]
    _check(
        q["tag"] == "SELECTED"
        and q["tag_effective"] == "SELECTED"
        and q["effective_via"] == []
        and q["dangling"] == ["PROOF-missing"],
        "SELECTED is already the minimum; dangling id still reported",
    )
    q = r["Q-via-nonnum"]
    _check(
        q["tag_effective"] == "SELECTED" and q["effective_via"] == ["OBS-sel"],
        "closure continues through a non-numeric anchor",
    )
    for x in r.values():
        _check(
            M.TAG_RANK[x["tag_effective"]] <= M.TAG_RANK[x["tag"]],
            f"{x['id']}: effective never stronger than own",
        )
    s = M.summarize(list(r.values()))
    _check(
        s["moves"] == {"FORCED→SELECTED": 2, "FORCED→UNDECIDED": 2},
        f"moves tally: {s['moves']}",
    )
    _check(
        s["dangling_ids_in_scope"] == {"PROOF-missing": 2}
        and s["rows_with_dangling_ancestor"] == 2,
        "dangling summary",
    )


def test_dangling_report_reconciles_not_in_anchors_vs_dangling():
    led = _ledger(
        [
            _anchor(
                "PRED-n",
                predicted_value=1.0,
                prediction_chain=["INST-p", "DERIV-d", "AX-1", "PROOF-gone", "PRED-m"],
            ),
            _anchor("PRED-m", predicted_value=1.0, prediction_chain=["PROOF-gone"]),
            # non-numeric anchor: its dangling ref is ledger-wide but NOT in numeric scope
            _anchor("NOTE-x", prediction_chain=["DERIV-orphan"]),
        ],
        inputs=[{"id": "INST-p", "name": "p", "type": "input", "status": "measurable"}],
        derived_principles=[{"id": "DERIV-d"}],
        axioms=[{"id": "AX-1"}],
    )
    resolv = M.resolvable_ids(led)
    _check(
        resolv["INST-p"] == "inputs"
        and resolv["DERIV-d"] == "derived_principles"
        and resolv["AX-1"] == "axioms"
        and resolv["PRED-n"] == "anchors"
        and "PROOF-gone" not in resolv,
        "ids resolve to their collection",
    )
    rep = M.dangling_report(led)
    dang = {d["id"]: d for d in rep["dangling"]}
    els = {e["id"]: e for e in rep["resolved_elsewhere"]}
    _check(set(dang) == {"PROOF-gone", "DERIV-orphan"}, f"dangling set: {set(dang)}")
    _check(set(els) == {"INST-p", "DERIV-d", "AX-1"}, f"resolved elsewhere: {set(els)}")
    _check(
        dang["PROOF-gone"]["refs"] == 2
        and dang["PROOF-gone"]["referrers"] == ["PRED-m", "PRED-n"]
        and dang["PROOF-gone"]["numeric_rows"] == ["PRED-m", "PRED-n"]
        and dang["PROOF-gone"]["in_numeric_scope"],
        "direct refs + numeric closure reach",
    )
    _check(
        dang["DERIV-orphan"]["refs"] == 1
        and not dang["DERIV-orphan"]["in_numeric_scope"],
        "a dangling id reached only by a non-numeric anchor is ledger-wide, not in scope",
    )
    _check(
        els["AX-1"]["collection"] == "axioms"
        and els["AX-1"]["numeric_rows"] == ["PRED-n"],
        "resolved-elsewhere rows carry their collection",
    )
    _check(
        rep["dangling"][0]["refs"] >= rep["dangling"][-1]["refs"],
        "sorted by ref count desc",
    )
    out = M.render_dangling(rep)
    _check(
        "2 ledger-wide, 1 reachable" in out and "total not-in-anchors = 5" in out,
        f"render header: {out.splitlines()[:2]}",
    )


def test_rule_ext_requires_empty_chain_external_kind_and_no_predicted_side():
    led = _ledger(
        [
            # S1 guard: empty chain + experiment kind BUT a QBP-side predicted number -> default
            _anchor(
                "OBS-e",
                measured_value=5.0,
                predicted_value=5.0,
                provenance_kind="experiment",
            ),
            _anchor("REF-t", predicted_value=100, provenance_kind="theory-external"),
            _anchor(
                "OBS-f",
                measured_value=5.0,
                predicted_value=5.0,
                provenance_kind="experiment",
                prediction_chain=["DERIV-z"],
            ),
            _anchor("OBS-g", measured_value=5.0, provenance_kind="theory"),
            # the genuine R-EXT shape: measured only, empty chain, external kind
            _anchor(
                "OBS-h",
                measured_value=5.0,
                measured_error=0.1,
                provenance_kind="experiment",
            ),
        ]
    )
    r = _rows(led)
    _check(r["OBS-e"]["rule"] == "default", "predicted-side number blocks R-EXT (S1)")
    _check(
        r["REF-t"]["rule"] == "default",
        "theory-external with a predicted number -> default",
    )
    _check(
        r["OBS-f"]["rule"] == "default",
        "non-empty chain with a predicted side => UNDECIDED",
    )
    _check(
        r["OBS-g"]["rule"] == "R-MEAS",
        "theory kind: R-EXT does not fire; measured only => R-MEAS",
    )
    _check(
        r["OBS-h"]["rule"] == "R-EXT" and r["OBS-h"]["tag"] == "FORCED",
        "measured only, empty chain, experiment => R-EXT",
    )


def test_rule_ext_guard_and_precedence_over_meas():
    led = _ledger(
        [
            # experiment kind, measured only, empty chain -> R-EXT (before R-MEAS)
            _anchor("OBS-p", measured_value=1.0, provenance_kind="experiment"),
            # S1: empty chain + external kind but a QBP-side predicted number -> UNDECIDED
            _anchor(
                "INSIGHT-q",
                measured_value=0.1111,
                predicted_value=0.1111,
                provenance_kind="theory-external",
            ),
        ]
    )
    r = _rows(led)
    _check(r["OBS-p"]["rule"] == "R-EXT", "R-EXT precedes R-MEAS")
    _check(
        r["INSIGHT-q"]["rule"] == "default", "predicted-side number blocks R-EXT (S1)"
    )


def test_forced_rows_never_carry_free_params():
    # K2 after the Q4 split: a FORCED OWN tag never names an own free parameter, and a
    # FORCED EFFECTIVE tag has dof 0. A FORCED override whose chain reaches a free
    # parameter keeps its own tag and becomes effectively SELECTED with that dof.
    real = M.load_ledger(M.DEFAULT_LEDGER)
    led = copy.deepcopy(real)
    for a in led["anchors"]:
        if a["id"] == "PROOF-stelle-no-linear":
            a["prediction_chain"] = ["INST-f0"]
    r = {x["id"]: x for x in M.classify_all(led)}["PROOF-stelle-no-linear"]
    _check(r["tag"] == "FORCED" and r["free_params_own"] == [], "own K2 invariant")
    _check(
        r["tag_effective"] == "SELECTED"
        and r["effective_via"] == ["INST-f0"]
        and r["free_params"] == ["INST-f0"]
        and r["dof"] == 1,
        "effective side carries the inherited parameter",
    )
    for x in M.classify_all(real):
        _check(
            x["tag_effective"] != "FORCED" or x["dof"] == 0,
            f"{x['id']}: FORCED-effective with dof>0",
        )


def test_rule_meas_needs_measured_and_no_predicted_side():
    led = _ledger(
        [
            _anchor(
                "Q-m", measured_value=2.2, measured_error=0.2, prediction_chain=["X"]
            ),
            _anchor(
                "Q-n",
                measured_value=2.2,
                predicted_value_lo=1.0,
                prediction_chain=["X"],
            ),
            _anchor("Q-o", discrepancy_pct=3.0, prediction_chain=["X"]),
        ]
    )
    r = _rows(led)
    _check(
        r["Q-m"]["rule"] == "R-MEAS" and r["Q-m"]["tag"] == "FORCED", "measured only"
    )
    _check(r["Q-n"]["rule"] == "default", "a predicted-side field blocks R-MEAS")
    _check(r["Q-o"]["rule"] == "default", "no measured_value => not R-MEAS")


def test_rule_meas_reason_says_what_it_tests_qbp872_item1():
    """QBP#872 item 1: R-MEAS tests for no predicted NUMBER. A record with a
    `predicted_unit` (a string) and a non-empty `prediction_chain` still fires it,
    so the reason must not claim 'no predicted-side field' (the old wording)."""
    led = _ledger(
        [
            _anchor(
                "Q-u",
                measured_value=0.1,
                measured_error=0.03,
                predicted_unit="qualitative: a QBP expectation",
                prediction_chain=["X"],
            )
        ]
    )
    r = _rows(led)["Q-u"]
    _check(r["rule"] == "R-MEAS" and r["tag"] == "FORCED", "predicted_unit + chain")
    _check("no predicted-side field" not in r["reason"], "old overclaiming wording")
    _check("no predicted number" in r["reason"], "says what the rule tests")
    _check("`predicted_value`" in r["reason"], "names predicted_value")
    _check(
        "`predicted_unit`" in r["reason"] and "`prediction_chain`" in r["reason"],
        "says a predicted_unit / prediction_chain may be present",
    )
    # the docstring rule text agrees
    _check("NO predicted-side field" not in (M.__doc__ or ""), "docstring wording")
    # every real R-MEAS row carries a predicted_unit and a chain (why the old text
    # overclaimed), and reads the new reason
    real = M.load_ledger(M.DEFAULT_LEDGER)
    by_id = {a["id"]: a for a in real["anchors"]}
    meas = [x for x in M.classify_all(real) if x["rule"] == "R-MEAS"]
    _check(len(meas) == 5, f"5 R-MEAS rows, got {len(meas)}")
    for x in meas:
        a = by_id[x["id"]]
        _check("predicted_unit" in a and bool(a.get("prediction_chain")), x["id"])
        _check(x["reason"] == r["reason"], f"{x['id']}: same R-MEAS reason")


def test_rule_ext_reason_says_what_it_tests_qbp872():
    """QBP#872 (second fold): R-EXT tests for no predicted NUMBER. A record with a
    `predicted_unit` (a string) and an empty chain still fires it, so the reason
    must not claim 'no predicted-side field' (the old wording)."""
    led = _ledger(
        [
            _anchor(
                "OBS-u",
                measured_value=3.0,
                measured_error=0.5,
                provenance_kind="experiment",
                predicted_unit="ratio (a QBP expectation)",
            )
        ]
    )
    r = _rows(led)["OBS-u"]
    _check(r["rule"] == "R-EXT" and r["tag"] == "FORCED", "predicted_unit, empty chain")
    _check("no predicted-side field" not in r["reason"], "old overclaiming wording")
    _check("no predicted number" in r["reason"], "says what the rule tests")
    _check("`predicted_value`" in r["reason"], "names predicted_value")
    _check("`predicted_unit`" in r["reason"], "says a predicted_unit may be present")
    _check("NO\n          predicted-side field" not in (M.__doc__ or ""), "docstring")
    real = M.load_ledger(M.DEFAULT_LEDGER)
    by_id = {a["id"]: a for a in real["anchors"]}
    ext = [x for x in M.classify_all(real) if x["rule"] == "R-EXT"]
    _check(
        sorted(x["id"] for x in ext)
        == sorted(
            [
                "EXT-dm-null-detection",
                "OBS-rotation-anomaly",
                "OBS-lensing-anomaly",
                "OBS-bullet-offset",
                "OBS-cmb-potential-depth",
                "OBS-a0-threshold",
                "OBS-cbelsa-eta-prime-potential",
                "REF-chiral-condensate-nuclear-density",
                "OBS-nist-big-G-2026",
            ]
        ),
        f"the 9 R-EXT rows, got {sorted(x['id'] for x in ext)}",
    )
    for x in ext:
        _check("predicted_unit" in by_id[x["id"]], f"{x['id']}: carries predicted_unit")
        _check("no predicted number" in x["reason"], f"{x['id']}: new R-EXT reason")


def test_free_parameter_strings_are_normalised_qbp872_item2():
    """QBP#872 item 2: no near-duplicate free-parameter strings in OVERRIDES."""
    params = {
        p
        for (_t, _f, _q, ps, _b) in M.OVERRIDES.values()
        for p in M.override_params(ps)
    }
    _check(
        params
        == {
            # fix round 4 (PR #863 issuecomment-7388468463)
            "redshift exponent n = 4/3 (dim(ℍ)/dim(Im ℍ) ratio, selected to match DESI)",
            "threshold-correction magnitude ε (one-parameter fit; δ ∝ multiplicity map chosen as best of 12 models, analysis/570-constants-target/README.md)",
            "(A+B)^2 = Omega_DE (calibrated input)",
            "quark-triplet choice (scan of 20)",
            "algebraic-ratio choice (closest of candidates)",
            "algebraic-expression choice (closest of candidates)",
            "first of two reported ratios (22.5 vs 21.1)",
            "z_t = 0.7 (calibrated input)",
            "F_max (BTFR best-fit)",
        },
        f"distinct override free-parameter strings: {sorted(params)}",
    )
    _check(
        not any("closest of scanned" in p for p in params), "old near-duplicate gone"
    )
    _check(
        M.OVERRIDES["OBS-alpha-invsqrt3"][3] == M.OVERRIDES["OBS-cmb-314"][3],
        "the two closest-algebraic-ratio rows share one string",
    )


def test_pollack_reads_selected_candidate_scan_qbp872_item3():
    """QBP#872 item 3: the lister itself reads the PR #863 ruling
    (issuecomment-7356630321) on REF-efimov-pollack-2009."""
    real = M.load_ledger(M.DEFAULT_LEDGER)
    rows = M.classify_all(real)
    r = {x["id"]: x for x in rows}["REF-efimov-pollack-2009"]
    _check(
        (r["tag"], r["basis"], r["rule"]) == ("SELECTED", "candidate-scan", "R-OVR"),
        f"Pollack reads {(r['tag'], r['basis'], r['rule'])}",
    )
    _check(
        r["free_params_own"] == ["first of two reported ratios (22.5 vs 21.1)"],
        "Pollack's own free parameter",
    )
    s = M.summarize(rows)
    _check(
        s["tags"] == {"FORCED": 21, "SELECTED": 19, "UNDECIDED": 58},
        f"own totals {s['tags']}",
    )


FIX4_OVERRIDES = {
    # PR #863 issuecomment-7388468463: (field, verbatim quote, basis, own params)
    "OBS-desi-4thirds": (
        "description",
        "4/3 was selected because it matches DESI, not predicted in advance",
        "candidate-scan",
        ["redshift exponent n = 4/3 (dim(ℍ)/dim(Im ℍ) ratio, selected to match DESI)"],
    ),
    "MEAS-mult-threshold": (
        "description",
        "One-parameter fit chi2=0.006, all other models chi2>7",
        "fitted-input",
        [
            "threshold-correction magnitude ε (one-parameter fit; δ ∝ multiplicity map chosen as best of 12 models, analysis/570-constants-target/README.md)"
        ],
    ),
    "PRED-w-not-minus-1": (
        "notes",
        "z_t and (A+B)^2 = Omega_DE were set from the same data families this fit uses",
        "calibrated-input",
        ["z_t = 0.7 (calibrated input)", "(A+B)^2 = Omega_DE (calibrated input)"],
    ),
}


def test_fix4_three_records_read_selected_by_their_own_quote():
    """Fix round 4 (PR #863 issuecomment-7388468463): a named selection step in the
    record's own field => SELECTED via R-OVR; the quote is verbatim in that field."""
    real = M.load_ledger(M.DEFAULT_LEDGER)
    by_id = {a["id"]: a for a in real["anchors"]}
    r = {x["id"]: x for x in M.classify_all(real)}
    for aid, (field, quote, basis, params) in FIX4_OVERRIDES.items():
        _check(quote in by_id[aid][field], f"{aid}: quote verbatim in `{field}`")
        _check(
            M.OVERRIDES[aid][:3] == ("SELECTED", field, quote),
            f"{aid}: OVERRIDES entry",
        )
        _check(
            (r[aid]["tag"], r[aid]["basis"], r[aid]["rule"])
            == ("SELECTED", basis, "R-OVR"),
            f"{aid} reads {(r[aid]['tag'], r[aid]['basis'], r[aid]['rule'])}",
        )
        _check(r[aid]["free_params_own"] == params, f"{aid}: own params")
        _check(r[aid]["reason"] == f"record `{field}`: “{quote}”", f"{aid}: reason")


def test_override_with_a_tuple_of_params_names_each_once():
    """An OVERRIDES entry may name several parameters (PRED-w-not-minus-1); each is
    one own parameter and one closure parameter for a dependent."""
    _check(
        M.override_params(None) == []
        and M.override_params("a") == ["a"]
        and M.override_params(("a", "b")) == ["a", "b"],
        "override_params shapes",
    )
    real = M.load_ledger(M.DEFAULT_LEDGER)
    r = {x["id"]: x for x in M.classify_all(real)}["PRED-w-not-minus-1"]
    _check(r["dof"] == 2, f"PRED-w-not-minus-1 dof {r['dof']}")
    nodes = M.free_parameter_nodes(real)
    _check(
        nodes["PRED-w-not-minus-1"]
        == ["z_t = 0.7 (calibrated input)", "(A+B)^2 = Omega_DE (calibrated input)"],
        "closure-side names",
    )


def test_override_params_rejects_empty_or_blank_names_fix4b():
    """Gemini t3 LOW (PR #863): a malformed OVERRIDES parameter raises, never
    silently counts as zero parameters."""
    for bad in ((), ("",), ("a", "  "), ("a", None), "", "   "):
        try:
            M.override_params(bad)  # type: ignore[arg-type]
        except ValueError:
            continue
        raise AssertionError(f"override_params({bad!r}) did not raise")
    _check(M.override_params(None) == [], "None is the FORCED no-parameter case")
    _check(M.override_params((" a ",)) == [" a "], "a non-blank name passes as written")


def test_effective_params_from_a_two_param_override_node_dedupe_fix4b():
    """Gemini t3 LOW (PR #863): a downstream anchor whose chain reaches a
    non-numeric 2-param R-OVR node and a free input sharing one of its parameter
    strings gets both parameters once each (dof 2, not 3 and not a tuple). The
    input is reached one step removed (via NODE-mid), so R-FREE (direct only)
    does not fire and the own tag stays UNDECIDED."""
    ovr = _anchor("NODE-two-param", description="QUOTE: set from data")
    mid = _anchor("NODE-mid", prediction_chain=["P-shared"])
    inp = {"id": "P-shared", "status": "measurable"}
    down = _anchor(
        "PRED-down",
        predicted_value=1.0,
        prediction_chain=["NODE-two-param", "NODE-mid"],
    )
    led = _ledger([ovr, mid, down], inputs=[inp])
    saved = dict(M.OVERRIDES)
    M.OVERRIDES["NODE-two-param"] = (
        "SELECTED",
        "description",
        "QUOTE: set from data",
        ("P-shared", "P-other"),
        "calibrated-input",
    )
    try:
        _check(M.numeric_fields(ovr) == {}, "the override node is non-numeric")
        _check(
            M.free_parameter_nodes(led)["NODE-two-param"] == ["P-shared", "P-other"],
            "closure-side names of the 2-param node",
        )
        rows = {r["id"]: r for r in M.classify_all(led)}
        r = rows["PRED-down"]
        _check(r["tag"] == "UNDECIDED", f"own tag {r['tag']} (R-FREE is direct only)")
        _check(r["tag_effective"] == "SELECTED", "effective SELECTED")
        _check(
            r["free_params"] == ["P-other", "P-shared"],
            f"both params, shared once: {r['free_params']}",
        )
        _check(r["dof"] == 2, f"dof {r['dof']}")
        s = M.summarize(list(rows.values()))
        _check(
            s["distinct_free_parameters"]
            == {"P-other": ["PRED-down"], "P-shared": ["PRED-down"]},
            f"free-choice params {s['distinct_free_parameters']}",
        )
        _check(s["free_choice_count"] == 1, "one effective-SELECTED row")
    finally:
        M.OVERRIDES.clear()
        M.OVERRIDES.update(saved)


def test_default_reason_says_only_what_the_rule_tests_fix4():
    """Fix round 4 (Red Team r3 check 6): the fall-through tests no text and no
    kernel theorem, so its reason asserts neither."""
    rows = M.classify_all(M.load_ledger(M.DEFAULT_LEDGER))
    dflt = [x for x in rows if x["rule"] == "default"]
    _check(len(dflt) == 55, f"{len(dflt)} default rows")
    for x in dflt:
        _check("no kernel theorem for the number" not in x["reason"], x["id"])
        _check("no fit, scan or calibration" not in x["reason"], x["id"])
        _check(
            x["reason"].startswith(
                "no R-FIT / R-OVR / R-FREE / R-EXT / R-MEAS / R-THM rule fired; "
                "this rule inspects no record text and no theorem metadata"
            ),
            x["id"],
        )
        _check(
            x["reason"].endswith(
                "ruling: Lean derivation from the chain ⇒ FORCED, a named selection "
                "step ⇒ SELECTED"
            ),
            f"{x['id']}: ruling tail kept",
        )


def test_rule_thm_needs_lean_zero_sorry_verified_any_kind_fix4():
    good = _anchor(
        "PRED-t",
        predicted_value=69.3,
        provenance_kind="proof",
        lean_theorem="T.thm",
        sorry_count=0,
        verification={"result": "verified"},
    )
    bad_sorry = dict(good, id="PRED-u", sorry_count=1)
    # fix round 4 (PR #863 issuecomment-7388468463): any provenance_kind
    deriv = dict(good, id="PRED-v", provenance_kind="derivation")
    theory = dict(good, id="PRED-x", provenance_kind="theory")
    bad_ver = dict(good, id="PRED-w", verification={"result": "pending"})
    bad_thm = dict(good, id="PRED-y")
    bad_thm.pop("lean_theorem")
    r = _rows(_ledger([good, bad_sorry, deriv, theory, bad_ver, bad_thm]))
    for aid in ("PRED-t", "PRED-v", "PRED-x"):
        _check(
            r[aid]["rule"] == "R-THM" and r[aid]["tag"] == "UNDECIDED", f"{aid} R-THM"
        )
    for aid in ("PRED-u", "PRED-w", "PRED-y"):
        _check(r[aid]["rule"] == "default", f"{aid} must fall to default")
    real = {x["id"]: x for x in M.classify_all(M.load_ledger(M.DEFAULT_LEDGER))}
    for aid in ("PRED-a0-redshift-linear", "PRED-btfr-mass-correction"):
        _check(
            (real[aid]["rule"], real[aid]["tag"]) == ("R-THM", "UNDECIDED"),
            f"{aid}: verified derivation theorem reads R-THM",
        )


# ── overrides ────────────────────────────────────────────────────────────────


def test_override_quote_drift_raises():
    real = M.load_ledger(M.DEFAULT_LEDGER)
    # Every override, not just the first (Red Team K7).
    for aid, (_tag, field, _quote, _p, _b) in M.OVERRIDES.items():
        drifted = copy.deepcopy(real)
        for a in drifted["anchors"]:
            if a["id"] == aid:
                a[field] = "text without the quote"
        errs, missing = M.verify_overrides(drifted)
        _check(any(aid in e for e in errs), f"{aid}: drifted quote must be reported")
        _check(missing == [], "a drifted quote is drift, not a missing anchor")
        try:
            M.classify_all(drifted)
        except ValueError as exc:
            _check(aid in str(exc), "classify_all raises naming the anchor")
        else:
            raise AssertionError(f"{aid}: classify_all must raise on override drift")


def test_override_missing_anchor_reported():
    led = _ledger([_anchor("X-1", predicted_value=1)])
    errs, missing = M.verify_overrides(led)
    _check(errs == [], "missing anchors are not drift errors")
    _check(sorted(missing) == sorted(M.OVERRIDES), "every override id reported missing")
    _check(
        len(M.classify_all(led)) == 1, "classify_all still runs on a synthetic ledger"
    )


def test_override_selected_introduces_free_parameter_for_dependents():
    real = M.load_ledger(M.DEFAULT_LEDGER)
    rows = {r["id"]: r for r in M.classify_all(real)}
    # PRED-f4-zero-vacuum-energy depends (via prediction_chain) on PRED-lambda-as-cross-term,
    # whose record declares z_t = 0.7 a calibrated INPUT.
    r = rows["PRED-f4-zero-vacuum-energy"]
    _check(
        r["tag"] == "UNDECIDED"
        and r["tag_effective"] == "SELECTED"
        and r["effective_via"] == ["PRED-lambda-as-cross-term"]
        and "z_t = 0.7 (calibrated input)" in r["free_params"]
        and r["free_params_own"] == [],
        "override-SELECTED node propagates its parameter along the chain (effective side)",
    )


# ── real ledger invariants ───────────────────────────────────────────────────


def test_real_ledger_invariants():
    real = M.load_ledger(M.DEFAULT_LEDGER)
    _check(
        M.verify_overrides(real) == ([], []),
        "all override quotes live in the real ledger",
    )
    rows = M.classify_all(real)
    numeric_ids = {a["id"] for a in M.list_numeric_anchors(real)}
    _check({r["id"] for r in rows} == numeric_ids, "one row per numeric anchor")
    _check(len(rows) == len(numeric_ids), "no duplicate rows")
    resolv = M.resolvable_ids(real)
    for r in rows:
        _check(r["tag"] in M.TAGS, f"{r['id']}: tag {r['tag']!r} not in enum")
        _check(r["tag_effective"] in M.TAGS, f"{r['id']}: effective tag not in enum")
        _check(
            M.TAG_RANK[r["tag_effective"]] <= M.TAG_RANK[r["tag"]],
            f"{r['id']}: effective stronger than own",
        )
        _check(
            (r["tag_effective"] != r["tag"]) == bool(r["effective_via"]),
            f"{r['id']}: effective_via iff the chain moved the tag",
        )
        _check(
            (r["ac3_note"] is not None) == (r["tag_effective"] == "SELECTED"),
            f"{r['id']}: AC3 note follows the effective tag",
        )
        _check(r["dof"] == len(r["free_params"]), f"{r['id']}: dof mismatch")
        _check(
            set(r["free_params_own"]) <= set(r["free_params"])
            or r["tag_effective"] == "FORCED",
            f"{r['id']}: own params are part of the closure params",
        )
        _check(
            r["tag"] != "FORCED" or r["free_params_own"] == [],
            f"{r['id']}: FORCED own with an own free parameter (K2)",
        )
        _check(
            r["tag_effective"] != "FORCED" or r["dof"] == 0,
            f"{r['id']}: FORCED effective with dof>0 (K2)",
        )
        _check(
            (r["tag"] == "FORCED")
            == r["basis"].startswith(("external-", "measurement-only")),
            f"{r['id']}: FORCED <-> external/measurement basis",
        )
        _check(
            r["tag"] != "SELECTED" or r["free_params_own"] or r["rule"] == "R-FIT",
            f"{r['id']}: SELECTED own without a named free parameter",
        )
        _check(
            r["tag_effective"] != "SELECTED" or r["dof"] >= 1 or r["rule"] == "R-FIT",
            f"{r['id']}: SELECTED effective without a free parameter in the closure",
        )
        for d in r["dangling"]:
            _check(d not in resolv, f"{r['id']}: {d} reported dangling but resolves")
        _check(
            not r["dangling"] or r["tag_effective"] != "FORCED",
            f"{r['id']}: FORCED effective over a dangling ancestor",
        )
    by_id = {r["id"]: r for r in rows}
    # K3: R-OVR wins over R-INST on the same anchor, and the inherited parameter is kept.
    r = by_id["PRED-inv-alpha-GUT-16pi"]
    _check(
        r["rule"] == "R-OVR"
        and r["tag"] == "SELECTED"
        and r["free_params_own"]
        == ["algebraic-expression choice (closest of candidates)"]
        and r["dof"] == 2,
        "R-OVR own parameter + inherited z_t on the effective side, dof 2",
    )
    # G1: the two mixed-container anchors are in the census.
    _check(
        {"PRED-a0-redshift-linear", "PRED-btfr-mass-correction"} <= set(by_id),
        "mixed experimental_backing anchors included (G1)",
    )
    s = M.summarize(rows)
    _check(sum(s["tags"].values()) == len(rows), "own tag counts sum to total")
    _check(
        sum(s["tags_effective"].values()) == len(rows), "effective counts sum to total"
    )
    _check(sum(s["tag_basis"].values()) == len(rows), "tag/basis counts sum to total")
    _check(
        s["free_choice_count"] == s["tags_effective"]["SELECTED"]
        and s["free_choice_count_own"] == s["tags"]["SELECTED"],
        "free-choice counts = SELECTED (effective / own)",
    )
    _check(
        sum(s["moves"].values())
        == sum(1 for r in rows if r["tag"] != r["tag_effective"]),
        "moves tally",
    )
    # Dangling report is consistent with the collections and with the rows.
    rep = M.dangling_report(real)
    dang_ids = {d["id"] for d in rep["dangling"]}
    chain_ids = {c for a in real["anchors"] for c in a.get("prediction_chain", [])}
    anchor_ids = {a["id"] for a in real["anchors"]}
    _check(
        dang_ids | {e["id"] for e in rep["resolved_elsewhere"]}
        == chain_ids - anchor_ids,
        "dangling + resolved-elsewhere = every chain id outside anchors[]",
    )
    _check(
        all(d not in resolv for d in dang_ids)
        and all(
            e["collection"] not in (None, "anchors") for e in rep["resolved_elsewhere"]
        ),
        "dangling resolve nowhere; the rest resolve in a non-anchor collection",
    )
    _check(
        set(s["dangling_ids_in_scope"])
        == {d["id"] for d in rep["dangling"] if d["in_numeric_scope"]},
        "rows' dangling ids == report's numeric-scope dangling ids",
    )
    # Known inclusion edge: the bookkeeping-only PROOF- anchors must NOT appear.
    for a in real["anchors"]:
        if a["id"] not in numeric_ids:
            _check(
                M.numeric_fields(a) == {}, f"{a['id']} excluded but has numeric fields"
            )


# ── CLI ──────────────────────────────────────────────────────────────────────


def test_discover_ledger_picks_latest_v03_only():
    with tempfile.TemporaryDirectory() as td:
        for name in (
            "confluent-trust-inventory-v5_3.json",  # legacy raw: must be ignored
            "confluent-trust-inventory-v5.13.json",  # legacy raw: must be ignored
            "confluent-trust-inventory-v5_3.v0.3.json",
            "confluent-trust-inventory-v6_0.v0.3.json",
        ):
            open(os.path.join(td, name), "w").close()
        picked = os.path.basename(M.discover_ledger(td))
        _check(
            picked == "confluent-trust-inventory-v6_0.v0.3.json",
            f"latest v0.3 picked: {picked}",
        )
    with tempfile.TemporaryDirectory() as empty:
        _check(
            M.discover_ledger(empty).endswith("v5_3.v0.3.json"),
            "fallback name when none",
        )
    _check(os.path.isfile(M.DEFAULT_LEDGER), "discovered default exists in the repo")
    _check(M.DEFAULT_LEDGER.endswith(".v0.3.json"), "default is the v0.3 ledger")


def test_render_markdown_derives_version_from_the_given_ledger_path_not_the_real_repo():
    """F6 (qbp-architecture, QBP#817 PR-1 review, 2026-11-17): render_markdown
    used to call ledger_version.current_version(ledger_path) with only the
    path, letting changes_dir/repo_root default to ledger_version.py's OWN
    module constants -- the REAL repo, not wherever ledger_path actually is.
    Builds a throwaway git repo with its own fragment and confirms the
    reported version is derived from THAT repo, not the real one (which has
    no fragments at all, so a leak would show the frozen base unchanged --
    this test's throwaway repo's fragment bumps it, so a leak is detectable)."""
    with tempfile.TemporaryDirectory() as td:
        # Generic names throughout (not the real canonical ledger filename or
        # "cth-inventory" directory) -- a literal "confluent-trust-inventory"
        # or "cth-inventory" string in a scripts/*.py write call trips
        # tests/test_cth_ledger_edit.py's AST taint guard, which scans for
        # exactly those substrings to catch a script writing the real ledger
        # outside cth_ledger_edit. This test writes a THROWAWAY ledger, not
        # the real one, so it must not spell the real name.
        repo = os.path.join(td, "repo")
        os.makedirs(os.path.join(repo, "data/ledgerdir"))
        subprocess.run(["git", "init", "-q", "-b", "master"], cwd=repo, check=True)
        subprocess.run(
            ["git", "config", "user.email", "t@example.com"], cwd=repo, check=True
        )
        subprocess.run(["git", "config", "user.name", "t"], cwd=repo, check=True)
        ledger_path = os.path.join(repo, "data/ledgerdir/ledger.json")
        with open(ledger_path, "w") as f:
            json.dump({"version": "9.9.0", "anchors": []}, f)
        subprocess.run(["git", "add", "-A"], cwd=repo, check=True)
        subprocess.run(["git", "commit", "-q", "-m", "init"], cwd=repo, check=True)

        sys.path.insert(0, HERE)
        import ledger_fragment as lf  # noqa: E402  (scripts/ already on sys.path)

        from pathlib import Path as _Path

        changes_dir = _Path(repo) / "data/ledgerdir/changes.d"
        lf.write_fragment(
            issue=1,
            slug="a",
            pr=1,
            encoder="e",
            note="n",
            touched_ids=["X"],
            changes_dir=changes_dir,
        )
        subprocess.run(["git", "add", "-A"], cwd=repo, check=True)
        subprocess.run(["git", "commit", "-q", "-m", "fragment"], cwd=repo, check=True)

        out = M.render_markdown([], {"programme": "test"}, ledger_path=ledger_path)
        _check(
            "9.10.0" in out,
            f"expected the throwaway repo's derived version 9.10.0, got: {out!r}",
        )
        _check(
            "9.9.0" not in out or "derivation failed" in out,
            f"must not silently fall back to the frozen base: {out!r}",
        )


def test_cli_md_json_summary():
    out = subprocess.run(
        [sys.executable, SCRIPT, "--summary"],
        capture_output=True,
        text=True,
        check=True,
    ).stdout
    _check("free-choice count (SELECTED tags):" in out, "summary line")
    js = subprocess.run(
        [sys.executable, SCRIPT, "--format", "json"],
        capture_output=True,
        text=True,
        check=True,
    ).stdout
    data = json.loads(js)
    _check(
        len(data["rows"]) == data["summary"]["numeric_anchors"], "json rows == count"
    )
    _check(
        "effective tags:" in out and "own tags:" in out, "summary shows both columns"
    )
    _check(
        {"dangling", "resolved_elsewhere"} <= set(data["dangling"]),
        "json carries the dangling report",
    )
    md = subprocess.run(
        [sys.executable, SCRIPT], capture_output=True, text=True, check=True
    ).stdout
    _check(
        sum(1 for line in md.splitlines() if re.match(r"^\| \d+ \| `", line))
        == data["summary"]["numeric_anchors"],
        "one table row per anchor",
    )
    _check("| Own tag | Basis | Rule | Effective tag |" in md, "both tag columns")
    eff = subprocess.run(
        [sys.executable, SCRIPT, "--effective"],
        capture_output=True,
        text=True,
        check=True,
    ).stdout
    _check(
        sum(1 for line in eff.splitlines() if re.match(r"^\| \d+ \| `", line))
        == data["summary"]["numeric_anchors"],
        "--effective: one row per anchor",
    )
    dang = subprocess.run(
        [sys.executable, SCRIPT, "--dangling"],
        capture_output=True,
        text=True,
        check=True,
    ).stdout
    n_d = len(data["dangling"]["dangling"])
    _check(
        dang.startswith(f"Dangling `prediction_chain` ids")
        and f"{n_d} ledger-wide" in dang
        and sum(1 for line in dang.splitlines() if line.startswith("| `"))
        == n_d + len(data["dangling"]["resolved_elsewhere"]),
        "--dangling: header count + one table row per non-anchor chain id",
    )


def test_cli_fails_on_drifted_ledger():
    real = M.load_ledger(M.DEFAULT_LEDGER)
    aid, (_t, field, _q, _p, _b) = next(iter(M.OVERRIDES.items()))
    for a in real["anchors"]:
        if a["id"] == aid:
            a[field] = "drifted"
    with tempfile.TemporaryDirectory() as td:
        p = os.path.join(td, "l.json")
        with open(p, "w", encoding="utf-8") as fh:
            json.dump(real, fh)
        res = subprocess.run(
            [sys.executable, SCRIPT, "--ledger", p, "--summary"],
            capture_output=True,
            text=True,
        )
    _check(
        res.returncode == 1 and "OVERRIDES drifted" in res.stderr,
        "CLI exits 1 on drift",
    )
    res2 = subprocess.run(
        [sys.executable, SCRIPT, "--ledger", "/nonexistent/ledger.json", "--summary"],
        capture_output=True,
        text=True,
    )
    _check(
        res2.returncode == 2 and "cannot read ledger" in res2.stderr,
        "CLI exits 2 on bad path",
    )
    res3 = subprocess.run(
        [sys.executable, SCRIPT, "--summary", "--format", "json"],
        capture_output=True,
        text=True,
    )
    _check(res3.returncode == 2, "--summary and --format are mutually exclusive")
    res4 = subprocess.run(
        [sys.executable, SCRIPT, "--dangling", "--effective"],
        capture_output=True,
        text=True,
    )
    _check(res4.returncode == 2, "--dangling and --effective are mutually exclusive")


if __name__ == "__main__":
    tests = [
        v for k, v in sorted(globals().items()) if k.startswith("test_") and callable(v)
    ]
    failed = 0
    for t in tests:
        try:
            t()
            print(f"PASS {t.__name__}")
        except Exception as exc:  # noqa: BLE001 — report every failure
            failed += 1
            print(f"FAIL {t.__name__}: {exc}")
    print(f"{len(tests) - failed}/{len(tests)} passed")
    sys.exit(1 if failed else 0)
