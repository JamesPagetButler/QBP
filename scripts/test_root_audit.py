"""Tests for root_audit.py's report-only PA surfacing (PR-2, Refs #692).

The whole point of this change is that it is REPORT-ONLY: it surfaces each PROOF-*/MEAS-
ground's proof-assurance grade (pa_local / pa_effective) next to the proof_state/status
verdict root_audit already uses, and feeds NOTHING — not sort_root, not the buckets, not
the chain-termination verdict, not the failures, not the exit code. These tests pin that
invariance (so a future edit that quietly turns it into a gate fails here), and check the
two surfacing helpers + the tally.
"""

import importlib.util
import pathlib

_spec = importlib.util.spec_from_file_location(
    "root_audit", pathlib.Path(__file__).resolve().parent / "root_audit.py"
)
ra = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(ra)


def _anchor(aid, **kw):
    a = {"id": aid}
    a.update(kw)
    return a


def _anchors(*anchs):
    return {a["id"]: a for a in anchs}


# ---- report-only invariance: PA never changes the gate's decision --------------------


def test_sort_root_bucket_invariant_to_pa():
    """sort_root buckets a PROOF-forced root identically whatever the ground's PA is
    (or absent): the decision reads proof_state, never pa_*."""
    rec = {"id": "AXIOM-X", "forced_by": ["PROOF-y"]}
    mk = lambda **pa: _anchors(
        _anchor("PROOF-y", proof_state="verified", status="coherent", **pa)
    )
    b0, _ = ra.sort_root(rec, mk(pa_local=0, pa_effective=0))
    b2, _ = ra.sort_root(rec, mk(pa_local=2, pa_effective=2))
    bN, _ = ra.sort_root(rec, mk())  # no pa fields at all
    assert b0 == b2 == bN == 1  # PROVED regardless of PA


def test_forces_flag_independent_of_pa():
    """Mutation sentinel: forcing_grounds_pa's `forces` must NOT depend on pa_effective.
    A PA-gate (the thing this PR deliberately does NOT do) would break this test."""
    mk = lambda pe: ra.forcing_grounds_pa(
        {"id": "AXIOM-X", "forced_by": ["PROOF-v"]},
        _anchors(
            _anchor(
                "PROOF-v", proof_state="verified", status="coherent", pa_effective=pe
            )
        ),
    )[0]["forces"]
    assert mk(0) is True and mk(2) is True and mk(None) is True


def test_audit_report_only_invariance():
    """End-to-end: audit()'s gate outputs (roots, failures) are byte-identical whether the
    forcing proof is PA-0, PA-2, or carries no PA field — while terminator_pa DOES reflect
    the PA value. This is the report-only guarantee at the top level."""

    def ledger(pe, with_pa=True):
        anc = {
            "id": "PROOF-y",
            "proof_state": "verified",
            "status": "coherent",
            "prediction_chain": [],
        }
        if with_pa:
            anc["pa_local"] = pe
            anc["pa_effective"] = pe
        return {
            "axioms": [{"id": "AXIOM-X", "forced_by": ["PROOF-y"]}],
            "anchors": [anc],
        }

    r0 = ra.audit(ledger(0), {}, {}, [])
    r2 = ra.audit(ledger(2), {}, {}, [])
    rN = ra.audit(ledger(0, with_pa=False), {}, {}, [])
    for key in ("roots", "failures"):
        assert r0[key] == r2[key] == rN[key], f"gate output {key} changed with PA"
    assert r0["roots"]["AXIOM-X"][1] == 1  # PROVED, forced by the verified proof
    assert not r0["failures"]
    # PA is nonetheless surfaced and tracks the value
    assert ra._pa_tally(r0["terminator_pa"])[0] == 1
    assert ra._pa_tally(r2["terminator_pa"])[2] == 1
    assert ra._pa_tally(rN["terminator_pa"])[None] == 1


# ---- forcing_grounds_pa: surfacing + the per-ground forces flag ----------------------


def test_forcing_grounds_pa_surfaces_and_flags():
    anchors = _anchors(
        _anchor(
            "PROOF-v",
            proof_state="verified",
            status="coherent",
            pa_local=0,
            pa_effective=0,
        ),
        _anchor(
            "PROOF-u",
            proof_state="unverified",
            status="coherent",
            pa_local=2,
            pa_effective=2,
        ),
        _anchor("MEAS-c", status="converged", pa_effective=1),
        _anchor("MEAS-x", status="marginal", pa_effective=2),
        _anchor("PROOF-dead", proof_state="verified", status="killed", pa_effective=2),
    )
    rec = {
        "id": "AXIOM-X",
        "forced_by": [
            "PROOF-v",
            "PROOF-u",
            "MEAS-c",
            "MEAS-x",
            "PROOF-dead",
            "DERIV-skip",
            "INSIGHT-skip",
        ],
    }
    by = {r["id"]: r for r in ra.forcing_grounds_pa(rec, anchors)}
    # only PROOF-*/MEAS- grounds are surfaced; DERIV-/INSIGHT- skipped
    assert set(by) == {"PROOF-v", "PROOF-u", "MEAS-c", "MEAS-x", "PROOF-dead"}
    assert by["PROOF-v"]["forces"] is True and by["PROOF-v"]["pa_effective"] == 0
    assert by["PROOF-u"]["forces"] is False  # unverified PROOF does not force
    assert by["MEAS-c"]["forces"] is True  # converged MEAS forces
    assert by["MEAS-x"]["forces"] is False  # marginal MEAS does not force
    assert by["PROOF-dead"]["forces"] is False  # dead anchor forces nothing


def test_forces_matches_sort_root():
    """Drift guard: the per-ground `forces` flag agrees with sort_root's bucketing, so a
    future change to sort_root's forcing rule that isn't mirrored here is caught."""
    v = _anchors(_anchor("PROOF-v", proof_state="verified", status="coherent"))
    u = _anchors(_anchor("PROOF-u", proof_state="unverified", status="coherent"))
    rec_v = {"id": "AXIOM-A", "forced_by": ["PROOF-v"]}
    rec_u = {"id": "AXIOM-B", "forced_by": ["PROOF-u"]}
    assert ra.sort_root(rec_v, v)[0] == 1
    assert ra.forcing_grounds_pa(rec_v, v)[0]["forces"] is True
    assert ra.sort_root(rec_u, u)[0] is None  # weak: unsorted
    assert ra.forcing_grounds_pa(rec_u, u)[0]["forces"] is False
    # widen (Gemini/Red Team N3): the dead-PROOF and MEAS branches too
    d = _anchors(_anchor("PROOF-d", proof_state="verified", status="killed"))
    mc = _anchors(_anchor("MEAS-c", status="converged"))
    mm = _anchors(_anchor("MEAS-m", status="marginal"))
    rec_d = {"id": "AXIOM-C", "forced_by": ["PROOF-d"]}
    rec_mc = {"id": "AXIOM-D", "forced_by": ["MEAS-c"]}
    rec_mm = {"id": "AXIOM-E", "forced_by": ["MEAS-m"]}
    assert ra.sort_root(rec_d, d)[0] is None  # dead ground -> whole root rejected
    assert ra.forcing_grounds_pa(rec_d, d)[0]["forces"] is False
    assert ra.sort_root(rec_mc, mc)[0] == 2  # FORCED by a converged MEAS
    assert ra.forcing_grounds_pa(rec_mc, mc)[0]["forces"] is True
    assert ra.sort_root(rec_mm, mm)[0] is None  # marginal MEAS -> weak/unsorted
    assert ra.forcing_grounds_pa(rec_mm, mm)[0]["forces"] is False


def test_forcing_grounds_pa_missing_anchor():
    """A forced_by id that doesn't resolve in-ledger is still listed (forces False, PA None)
    — report-only never raises; sort_root is what fails the root for the missing id."""
    rows = ra.forcing_grounds_pa({"id": "AXIOM-X", "forced_by": ["PROOF-gone"]}, {})
    assert rows == [
        {"id": "PROOF-gone", "pa_local": None, "pa_effective": None, "forces": False}
    ]


# ---- terminator_pa: the full terminator pool -----------------------------------------


def test_terminator_pa_pool():
    anchors = _anchors(
        _anchor(
            "PROOF-a",
            proof_state="verified",
            status="coherent",
            pa_local=0,
            pa_effective=0,
        ),
        _anchor(
            "PROOF-b", proof_state="verified", status="killed", pa_effective=2
        ),  # dead
        _anchor(
            "MEAS-c",
            provenance_kind="experiment",
            status="converged",
            pa_effective=2,
        ),
        _anchor("DERIV-d", pa_effective=2),  # not a terminal prefix
        _anchor("AXIOM-e", pa_effective=2),  # not a terminal prefix
        _anchor("PROOF-n", proof_state="verified", status="coherent"),  # no pa field
    )
    by = {r["id"]: r for r in ra.terminator_pa(anchors)}
    # dead + non-terminal-prefix anchors are excluded (is_terminal rejects them)
    assert set(by) == {"PROOF-a", "MEAS-c", "PROOF-n"}
    assert by["PROOF-a"]["pa_effective"] == 0 and by["PROOF-a"]["pa_local"] == 0
    assert by["MEAS-c"]["status"] == "converged"
    assert by["PROOF-n"]["pa_effective"] is None  # missing field surfaces as None


def test_pa_tally():
    rows = [
        {"pa_effective": 0},
        {"pa_effective": 0},
        {"pa_effective": 2},
        {"pa_effective": None},
    ]
    t = ra._pa_tally(rows)
    assert t[0] == 2 and t[2] == 1 and t[None] == 1


# ---- #656 AC-R: inputs[] ids are chain terminators (fail-CLOSED) ---------------------


def test_inputs_id_terminates_chain():
    """A chain target present in inputs[] resolves — MEAS-alpha -> INST-f0 grounds when
    INST-f0 is a declared input."""
    anchors = _anchors(_anchor("MEAS-alpha", status="coherent"))
    unresolved, dangling, cycles = ra.walk_chain(
        "MEAS-alpha", ["INST-f0"], {}, {}, anchors, inputs_ids=frozenset({"INST-f0"})
    )
    assert unresolved == [] and cycles == []


def test_is_terminal_true_for_inputs_id():
    assert ra.is_terminal("INST-f0", {}, {}, frozenset({"INST-f0"})) is True


def test_fail_closed_id_not_in_inputs_stays_unresolved():
    """FAIL-OPEN MUTANT GUARD: an id that is NOT in inputs[] (and not a root / terminal
    anchor) must still be UNRESOLVED. If the resolver ever terminated on an arbitrary id
    rather than one literally in inputs_ids, this is the test that catches it."""
    anchors = _anchors(_anchor("MEAS-alpha", status="coherent"))
    # empty inputs_ids: the same chain target must NOT resolve
    unresolved, _dangling, _cycles = ra.walk_chain(
        "MEAS-alpha", ["INST-f0"], {}, {}, anchors, inputs_ids=frozenset()
    )
    assert [m for m, _p in unresolved] == ["INST-f0"]
    assert ra.is_terminal("INST-f0", {}, {}, frozenset()) is False
    # a DIFFERENT id, with INST-f0 in inputs, also does not resolve (only the exact id does)
    unresolved2, _d2, _c2 = ra.walk_chain(
        "MEAS-alpha", ["INST-other"], {}, {}, anchors, inputs_ids=frozenset({"INST-f0"})
    )
    assert [m for m, _p in unresolved2] == ["INST-other"]


def test_inputs_terminator_default_backward_compatible():
    """is_terminal/walk_chain default inputs_ids=frozenset() so existing callers are
    unchanged: with no inputs_ids, behaviour is the pre-#656 resolver."""
    assert (
        ra.is_terminal("INST-f0", {}, {}) is False
    )  # no inputs_ids arg -> not terminal


# ---- #656 AC-R: audit() wiring — inputs_ids built from the ledger (Gemini F2, PR #805) --


def _inputs_ledger(target, inputs):
    """Minimal ledger: one gated principle whose derived_from cites `target`."""
    return {
        "derived_principles": [{"id": "PRIN-x", "derived_from": [target]}],
        "anchors": [],
        "inputs": inputs,
    }


def test_audit_wires_inputs_ids_from_ledger():
    """End-to-end: audit() must build inputs_ids from ledger["inputs"] and pass it down, so
    a gated chain citing a declared input resolves with NO failure. Unit tests on
    is_terminal/walk_chain alone do not cover this wiring (an audit() that forgot to pass
    inputs_ids, or built it empty, would still pass them) — this test fails in that case.
    """
    res = ra.audit(_inputs_ledger("INST-f0", [{"id": "INST-f0"}]), {}, {}, [])
    assert res["failures"] == []
    assert "INST-f0" not in res["unresolved"]
    assert "PRIN-x" not in res["dangling"]


def test_audit_negative_control_id_in_neither_inputs_nor_anchors():
    """Negative control: same chain, but the target is in NEITHER inputs[] nor anchors —
    audit() must report it CHAIN UNRESOLVED (fail-closed at the top level)."""
    res = ra.audit(_inputs_ledger("INST-ghost", [{"id": "INST-f0"}]), {}, {}, [])
    assert "INST-ghost" in res["unresolved"]
    assert any(f.startswith("CHAIN UNRESOLVED INST-ghost") for f in res["failures"])


def test_audit_inputs_ignores_malformed_records():
    """Wiring is fail-closed on record shape: a bare string or a non-string id in inputs[]
    declares nothing, so the cited id stays unresolved."""
    res = ra.audit(_inputs_ledger("INST-f0", ["INST-f0", {"id": 5}, {}]), {}, {}, [])
    assert "INST-f0" in res["unresolved"]


def test_inputs_and_anchor_overlap_current_behaviour_pinned():
    """PINNED PENDING A RULING (Gemini F3, PR #805): an id present in BOTH inputs[] and
    anchors is terminal via the inputs[] branch of is_terminal, which runs BEFORE the
    anchor status check — so even a DEAD (killed) anchor terminates a chain that cites it,
    where without the inputs[] entry it would dangle. The real ledger has 0 such overlaps
    today. The overlapping id's OWN prediction_chain is still walked as an owner (only its
    role as a chain TARGET short-circuits). If the ruling is "anchor status wins", flip the
    first assertion and reorder is_terminal; do not delete this test."""
    dead = {"id": "MEAS-d", "status": "killed", "prediction_chain": []}
    both = {
        "derived_principles": [{"id": "PRIN-x", "derived_from": ["MEAS-d"]}],
        "anchors": [dead],
        "inputs": [{"id": "MEAS-d"}],
    }
    anchor_only = dict(both, inputs=[])
    assert (
        "PRIN-x" not in ra.audit(both, {}, {}, [])["dangling"]
    )  # inputs[] wins (current)
    assert (
        "PRIN-x" in ra.audit(anchor_only, {}, {}, [])["dangling"]
    )  # dead anchor dangles


if __name__ == "__main__":
    import sys

    import pytest

    sys.exit(pytest.main([__file__, "-v"]))


# ---- issue #857: per-kind grounding rules (fail closed) + the report-only grade ----------

import types  # noqa: E402

import pytest  # noqa: E402

ROOT_AUDIT_SRC = pathlib.Path(__file__).resolve().parent / "root_audit.py"


def _load_mutant(*replacements):
    """root_audit.py's own source with each (old, new) applied once, loaded as a module: a
    mutant of the real code, never a copy of its logic."""
    src = ROOT_AUDIT_SRC.read_text(encoding="utf-8")
    for old, new in replacements:
        assert src.count(old) == 1, f"mutation site not unique/found: {old!r}"
        src = src.replace(old, new)
    ns = {"__name__": "root_audit_mutant", "__file__": str(ROOT_AUDIT_SRC)}
    exec(compile(src, "root_audit_mutant.py", "exec"), ns)
    return types.SimpleNamespace(**ns)


PIN = "PDG 2024 (Phys. Rev. D 110, 030001)"


def _grounds(m):
    """{scenario: does the node ground a chain?} on module `m` (the real one or a mutant)."""

    def g(node, **rec):
        a = {"id": node, **rec}
        return bool(m.is_terminal(node, {}, {node: a}))

    return {
        "proof_verified": g("PROOF-a", proof_state="verified", status="coherent"),
        "proof_stub": g("PROOF-b", proof_state="stub", status="coherent"),
        "proof_no_field": g("PROOF-c", status="coherent"),
        "proof_verified_but_dead": g(
            "PROOF-d", proof_state="verified", status="killed"
        ),
        "meas_experiment": g("MEAS-a", provenance_kind="experiment", status="coherent"),
        "meas_theory_kind": g("MEAS-b", provenance_kind="theory", status="coherent"),
        "meas_theory_external": g(
            "MEAS-c", provenance_kind="theory-external", status="coherent"
        ),
        "meas_no_kind": g("MEAS-d", status="coherent"),
        "meas_experiment_untested": g(
            "MEAS-e", provenance_kind="experiment", status="untested"
        ),
        "meas_experiment_no_status": g("MEAS-f", provenance_kind="experiment"),
        "ref_pinned": g("REF-a", status="coherent", measured_source=PIN),
        "ref_marginal_pinned": g("REF-b", status="marginal", measured_source=PIN),
        "ref_untested": g("REF-c", status="untested", measured_source=PIN),
        "ref_no_status": g("REF-d", measured_source=PIN),
        "ref_empty_status": g("REF-j", status="", measured_source=PIN),
        "ref_blank_status": g("REF-k", status="  ", measured_source=PIN),
        "ref_non_string_status": g("REF-l", status=3, measured_source=PIN),
        "ref_no_source": g("REF-e", status="coherent"),
        "ref_empty_source": g("REF-f", status="coherent", measured_source="  "),
        "ref_unpinned": g(
            "REF-g", status="coherent", measured_source="unpinned (see citing text)"
        ),
        "ref_declares_derived": g(
            "REF-h",
            status="coherent",
            measured_source=PIN,
            provenance_kind="internal-compute",
        ),
        "ext_pinned": g("EXT-a", status="coherent", measured_source=PIN),
        "ext_untested": g("EXT-b", status="untested", measured_source=PIN),
        "inst_pinned": g("INST-a", measured_source=PIN),
        "inst_no_source": g("INST-b"),
        "inst_declares_derived": g(
            "INST-c", measured_source=PIN, provenance_kind="internal-compute"
        ),
        "defn_described": g("DEFN-a", description="the doubling map"),
        "defn_no_description": g("DEFN-b"),
        "defn_with_own_chain": g(
            "DEFN-c", description="the doubling map", prediction_chain=["PROOF-z"]
        ),
        "defn_self_chain_only": g(
            "DEFN-d", description="a bare definition", prediction_chain=["DEFN-d"]
        ),
        "defn_theory_kind": g(
            "DEFN-e", description="the doubling map", provenance_kind="theory"
        ),
        "defn_derivation_kind": g(
            "DEFN-f", description="the doubling map", provenance_kind="derivation"
        ),
        "defn_internal_compute_kind": g(
            "DEFN-g", description="the doubling map", provenance_kind="internal-compute"
        ),
        "conv_theory_kind": g(
            "CONV-d", description="a convention", provenance_kind="theory"
        ),
        "wisdom_theory_kind": g(
            "WISDOM-e", description="a claim", provenance_kind="theory"
        ),
        "wisdom_derivation_kind": g(
            "WISDOM-c", description="a claim", provenance_kind="derivation"
        ),
        "wisdom_internal_compute_kind": g(
            "WISDOM-d", description="a claim", provenance_kind="internal-compute"
        ),
        "conv_philosophy_bare": g(
            "CONV-b", description="a convention", provenance_kind="philosophy"
        ),
        "conv_theory_external_bare": g(
            "CONV-c", description="a convention", provenance_kind="theory-external"
        ),
        "conv_blank_description": g("CONV-a", description="   "),
        "wisdom_non_string": g("WISDOM-a", description=5),
        "wisdom_described": g("WISDOM-b", description="change is constant"),
        # "any other kind" = outside the gated claim kinds and the open-state kinds (#656 R1/R2)
        "other_provenance_E": g("FIT-a", provenance="E"),
        "other_no_provenance": g("FIT-b"),
        # issue #656 R1: a gated claim kind grounds only under the MEAS rule, never on bare E
        "claim_bare_E": g("OBS-a", provenance="E", status="coherent"),
        "claim_experiment_marginal": g(
            "OBS-b", provenance="E", provenance_kind="experiment", status="marginal"
        ),
        "claim_meas_rule": g(
            "OBS-c", provenance="E", provenance_kind="experiment", status="coherent"
        ),
        # RT2-F1: an `experiment` claim not tagged E is self-contradictory and grounds nothing
        "claim_untagged_experiment": g(
            "OBS-d", provenance="T", provenance_kind="experiment", status="coherent"
        ),
        # RT2-F2: a declared derived claim never grounds on bare E, whatever its prefix
        "other_derived_kind_E": g(
            "FIT-c", provenance="E", provenance_kind="derivation", status="coherent"
        ),
        "other_internal_compute_E": g(
            "FIT-d",
            provenance="E",
            provenance_kind="internal-compute",
            status="coherent",
        ),
        # issue #656 R2: an open-state record never grounds, E-tagged or not
        "open_state_E": g("CONJ-a", provenance="E", status="coherent"),
        "ref_dead_even_if_pinned": g("REF-i", status="killed", measured_source=PIN),
    }


EXPECTED_GROUNDS = {
    "proof_verified": True,
    "proof_stub": False,
    "proof_no_field": False,
    "proof_verified_but_dead": False,
    "meas_experiment": True,
    "meas_theory_kind": False,
    "meas_theory_external": False,
    "meas_no_kind": False,
    "meas_experiment_untested": False,
    "meas_experiment_no_status": False,
    "ref_pinned": True,
    "ref_marginal_pinned": True,
    "ref_untested": False,
    "ref_no_status": False,
    "ref_empty_status": False,
    "ref_blank_status": False,
    "ref_non_string_status": False,
    "ref_no_source": False,
    "ref_empty_source": False,
    "ref_unpinned": False,
    "ref_declares_derived": False,
    "ext_pinned": True,
    "ext_untested": False,
    "inst_pinned": True,
    "inst_no_source": False,
    "inst_declares_derived": False,
    "defn_described": True,
    "defn_no_description": False,
    "defn_with_own_chain": False,
    "defn_self_chain_only": False,  # a self-reference is a chain: walked, not bare
    "defn_theory_kind": True,  # vocabulary, not a claim (oppenheimer, seq 7648)
    "defn_derivation_kind": False,
    "defn_internal_compute_kind": False,
    "conv_theory_kind": True,
    "wisdom_theory_kind": False,  # WISDOM states claims
    "wisdom_derivation_kind": False,
    "wisdom_internal_compute_kind": False,
    "conv_philosophy_bare": True,
    "conv_theory_external_bare": True,
    "conv_blank_description": False,
    "wisdom_non_string": False,
    "wisdom_described": True,
    "other_provenance_E": True,
    "other_no_provenance": False,
    "claim_bare_E": False,
    "claim_experiment_marginal": False,
    "claim_meas_rule": True,
    "claim_untagged_experiment": False,
    "other_derived_kind_E": False,
    "other_internal_compute_E": False,
    "open_state_E": False,
    "ref_dead_even_if_pinned": False,
}


def test_per_kind_grounding_rules_fail_closed():
    got = _grounds(ra)
    assert got == EXPECTED_GROUNDS, {
        k: (got[k], EXPECTED_GROUNDS[k]) for k in got if got[k] != EXPECTED_GROUNDS[k]
    }


# Each mutant removes ONE check from the real source; the named scenarios must flip.
_MUT_DROP_E_REQUIREMENT = (
    'return a.get("provenance") == "E" and meets_meas_rule(a)',
    "return meets_meas_rule(a)",
)
_MUT_DERIVED_KIND_ON_E = ("    if _declares_derived_claim(a):\n", "    if False:\n")
_MUT_BARE_E_SITE = (
    "    if node.startswith(GATED_CHAIN_PREFIXES):\n",
    "    if False:\n",
)
GROUND_MUTANTS = [
    (
        "gated claim kinds ground without the E tag (#656 RT2-F1 undone)",
        [_MUT_DROP_E_REQUIREMENT],
        {"claim_untagged_experiment"},
    ),
    (
        "a declared derived claim grounds on bare E again (#656 RT2-F2 undone)",
        [_MUT_DERIVED_KIND_ON_E],
        {"other_derived_kind_E", "other_internal_compute_E"},
    ),
    (
        "gated claim kinds ground on bare E again (#656 R1 undone)",
        [_MUT_BARE_E_SITE],
        {"claim_bare_E"},
    ),
    (
        "open-state records ground on E again (#656 R2 undone in anchor_grounds)",
        [
            (
                "        return False  # issue #656 ruling R2: an open question grounds nothing",
                "        return a.get('provenance') == 'E'",
            )
        ],
        {"open_state_E"},
    ),
    (
        "PROOF without the proof_state check",
        [('return a.get("proof_state") == "verified"', "return True")],
        {"proof_stub", "proof_no_field"},
    ),
    (
        "MEAS without the measurement-provenance check",
        [('a.get("provenance_kind") in MEASUREMENT_PROVENANCE_KINDS', "True")],
        {"meas_theory_kind", "meas_theory_external", "meas_no_kind", "claim_bare_E"},
    ),
    (
        "MEAS without the forcing-status check",
        [
            (
                '        and a.get("status") in FORCING_STATUSES\n    )\n',
                "        and True\n    )\n",
            )
        ],
        {
            "meas_experiment_untested",
            "meas_experiment_no_status",
            "claim_experiment_marginal",
        },
    ),
    (
        "REF/EXT without the untested exclusion",
        [('or st.strip() == "untested":', "or False:")],
        {"ref_untested", "ext_untested"},
    ),
    (
        "REF/EXT missing status read as fine (fail-open on a missing field)",
        [
            (
                'if not isinstance(st, str) or not st.strip() or st.strip() == "untested":',
                'if st == "untested":',
            )
        ],
        {
            "ref_no_status",
            "ref_empty_status",
            "ref_blank_status",
            "ref_non_string_status",
        },
    ),
    (
        "REF/EXT/INST without the unpinned check",
        [('and not ms.strip().startswith("unpinned")', "and True")],
        {"ref_unpinned"},
    ),
    (
        "REF/EXT/INST without the measured_source presence check",
        [
            (
                "def _pinned_source(a):",
                "def _pinned_source(a):\n    return True\n\n\ndef _pinned_source_orig(a):",
            )
        ],
        {"ref_no_source", "ref_empty_source", "ref_unpinned", "inst_no_source"},
    ),
    (
        "REF/EXT able to ground while declaring a derived-claim kind",
        [('if a.get("provenance_kind") in GATED_PROVENANCE_KINDS:', "if False:")],
        {"ref_declares_derived", "inst_declares_derived"},
    ),
    (
        "DEFN/CONV/WISDOM without the description check",
        [("return isinstance(d, str) and bool(d.strip())", "return True")],
        {"defn_no_description", "conv_blank_description", "wisdom_non_string"},
    ),
    (
        "a DEFN/CONV/WISDOM with its own chain allowed to ground (F1 on PR #882)",
        [
            (
                '        if _as_list(a.get("prediction_chain")):\n            return False',
                "        if False:\n            return False",
            )
        ],
        {"defn_with_own_chain", "defn_self_chain_only"},
    ),
    (
        "a DEFN/CONV declaring derivation/internal-compute allowed to ground (F1)",
        [("            else DEFN_CONV_NOT_BARE_KINDS\n", "            else ()\n")],
        {"defn_derivation_kind", "defn_internal_compute_kind"},
    ),
    (
        "a theory-kind WISDOM allowed to ground (F1)",
        [
            (
                "            WISDOM_NOT_BARE_KINDS\n            if node.startswith",
                "            DEFN_CONV_NOT_BARE_KINDS\n            if node.startswith",
            )
        ],
        {"wisdom_theory_kind"},
    ),
    (
        "a theory-kind DEFN/CONV wrongly walked (over-blocking, the narrowing)",
        [
            (
                'DEFN_CONV_NOT_BARE_KINDS = ("derivation", "internal-compute")',
                'DEFN_CONV_NOT_BARE_KINDS = ("theory", "derivation", "internal-compute")',
            )
        ],
        {"defn_theory_kind", "conv_theory_kind"},
    ),
    (
        "a dead anchor allowed to ground",
        [
            (
                "return False  # a killed / incoherent / refuted anchor grounds nothing",
                "pass",
            )
        ],
        {"proof_verified_but_dead", "ref_dead_even_if_pinned"},
    ),
]


def test_every_grounding_check_has_a_killed_mutant():
    for name, reps, must_flip in GROUND_MUTANTS:
        mutant = _grounds(_load_mutant(*reps))
        flipped = {k for k in mutant if mutant[k] != EXPECTED_GROUNDS[k]}
        assert must_flip <= flipped, (
            name,
            sorted(must_flip - flipped),
            sorted(flipped),
        )


def _chain_ledger(owner, owner_chain, *targets):
    return {
        "derived_principles": [],
        "anchors": [dict(id=owner, prediction_chain=owner_chain)]
        + [dict(t) for t in targets],
        "inputs": [],
    }


def test_unverified_proof_stub_leaves_a_gated_chain_dangling():
    stub = dict(id="PROOF-stub", status="coherent", prediction_chain=[])
    ok = dict(stub, proof_state="verified")
    bad = ra.audit(_chain_ledger("PRED-p", ["PROOF-stub"], stub), {}, {}, [])
    assert "PRED-p" in bad["dangling"]
    assert any(f.startswith("CHAIN DANGLING PRED-p") for f in bad["failures"])
    good = ra.audit(_chain_ledger("PRED-p", ["PROOF-stub"], ok), {}, {}, [])
    assert "PRED-p" not in good["dangling"] and good["failures"] == []


def test_theory_kind_meas_leaves_a_gated_chain_dangling():
    meas = dict(
        id="MEAS-t", status="coherent", provenance_kind="theory", prediction_chain=[]
    )
    bad = ra.audit(_chain_ledger("PRED-q", ["MEAS-t"], meas), {}, {}, [])
    assert "PRED-q" in bad["dangling"]
    ok = dict(meas, provenance_kind="experiment")
    good = ra.audit(_chain_ledger("PRED-q", ["MEAS-t"], ok), {}, {}, [])
    assert "PRED-q" not in good["dangling"] and good["failures"] == []


def test_untested_or_unpinned_ref_leaves_a_gated_chain_dangling():
    ref = dict(id="REF-x", status="coherent", measured_source=PIN, prediction_chain=[])
    ok = ra.audit(_chain_ledger("PRED-r", ["REF-x"], ref), {}, {}, [])
    assert "PRED-r" not in ok["dangling"]
    for bad_ref in (
        dict(ref, status="untested"),
        dict(ref, measured_source="unpinned (interpretation only)"),
        {k: v for k, v in ref.items() if k != "measured_source"},
    ):
        res = ra.audit(_chain_ledger("PRED-r", ["REF-x"], bad_ref), {}, {}, [])
        assert "PRED-r" in res["dangling"], bad_ref


def test_a_stated_record_with_its_own_chain_is_walked_not_terminal():
    """F1 on PR #882: a WISDOM record chained to an unverified PROOF does not ground the
    PRED that cites it; the same record with a verified PROOF behind it does."""
    stub = dict(id="PROOF-stub", status="coherent", prediction_chain=[])
    ok = dict(stub, proof_state="verified")
    wis = dict(
        id="WISDOM-w",
        description="a claim",
        provenance_kind="theory",
        prediction_chain=["PROOF-stub"],
    )
    led = lambda proof: {
        "derived_principles": [],
        "inputs": [],
        "anchors": [dict(id="PRED-x", prediction_chain=["WISDOM-w"]), wis, proof],
    }
    bad = ra.audit(led(stub), {}, {}, [])
    assert "PRED-x" in bad["dangling"]
    assert any(f.startswith("CHAIN DANGLING PRED-x") for f in bad["failures"])
    good = ra.audit(led(ok), {}, {}, [])
    assert "PRED-x" not in good["dangling"] and good["failures"] == []


def test_terminator_pool_excludes_what_does_not_ground():
    anchors = _anchors(
        _anchor("PROOF-ok", proof_state="verified", status="coherent"),
        _anchor("PROOF-stub", proof_state="stub", status="coherent"),
        _anchor("MEAS-ok", provenance_kind="experiment", status="coherent"),
        _anchor("MEAS-theory", provenance_kind="theory", status="coherent"),
    )
    assert {r["id"] for r in ra.terminator_pa(anchors)} == {"PROOF-ok", "MEAS-ok"}
    mutant = _load_mutant(
        (
            "if not anchor_grounds(aid, a):\n            continue",
            "if False:\n            continue",
        )
    )
    assert {r["id"] for r in mutant.terminator_pa(anchors)} == {
        "PROOF-ok",
        "PROOF-stub",
        "MEAS-ok",
        "MEAS-theory",
    }


# ---- the report-only grade -------------------------------------------------------------


GRADE_REG = {"PRED-dangling": {"issue": "x"}, "PROOF-ghost": {"issue": "x"}}


def _grade_ledger():
    pv = dict(
        id="PROOF-v", status="coherent", proof_state="verified", prediction_chain=[]
    )
    stub = dict(id="PROOF-stub", status="coherent", prediction_chain=[])
    me = dict(
        id="MEAS-e",
        status="coherent",
        provenance_kind="experiment",
        prediction_chain=[],
    )
    return {
        "derived_principles": [],
        "inputs": [],
        "anchors": [
            pv,
            stub,
            me,
            dict(id="PRED-alg", prediction_chain=["PROOF-v"]),  # PROOF only: graded
            dict(id="PRED-mixed", prediction_chain=["PROOF-v", "MEAS-e"]),  # mixed
            dict(id="PRED-dangling", prediction_chain=["PROOF-v", "PROOF-stub"]),
            dict(id="PRED-unresolved", prediction_chain=["PROOF-v", "PROOF-ghost"]),
            dict(
                id="INSIGHT-alg",
                provenance_kind="derivation",
                prediction_chain=["PROOF-v"],
            ),  # gated by kind, graded
            dict(
                id="INSIGHT-ungated", status="killed", prediction_chain=["PROOF-v"]
            ),  # not a gated owner: INSIGHT is gated since issue #656 section C, so only a
            # dead INSIGHT is ungated now
            dict(
                id="DERIV-alg", prediction_chain=["PROOF-v"]
            ),  # not a physics-claim kind
        ],
    }


def test_algebra_grounded_grade_one_fixture_per_side():
    res = ra.audit(_grade_ledger(), {}, GRADE_REG, [])
    graded = {o: (t, half) for o, t, half in res["algebra_grounded"]}
    # fully grounded: unflagged. Half-grounded (a dangling path or a missing id): listed AND
    # flagged. Mixed terminators (PRED-mixed), an ungated INSIGHT and a DERIV are not listed.
    assert graded == {
        "PRED-alg": (["PROOF-v"], False),
        "INSIGHT-alg": (["PROOF-v"], False),
        "PRED-dangling": (["PROOF-v"], True),
        "PRED-unresolved": (["PROOF-v"], True),
    }, graded
    # the grade is report-only: it feeds no failure and no exit code
    assert not any("algebra" in f for f in res["failures"])


def test_an_owner_in_a_cycle_is_listed_and_flagged_half_grounded():
    """Gemini t2 minor: a cycle also makes an owner not fully grounded."""
    pv = dict(
        id="PROOF-v", status="coherent", proof_state="verified", prediction_chain=[]
    )
    led = {
        "derived_principles": [],
        "inputs": [],
        "anchors": [
            pv,
            dict(id="PRED-c", prediction_chain=["PROOF-v", "PRED-d"]),
            dict(id="PRED-d", prediction_chain=["PRED-c"]),
        ],
    }
    res = ra.audit(led, {}, {}, [])
    assert res["cycles"], "the fixture must contain a cycle"
    graded = {o: half for o, _, half in res["algebra_grounded"]}
    assert graded.get("PRED-c") is True, graded
    mutant = _load_mutant(("        | set(cycles_by_owner)\n", ""))
    mres = mutant.audit(led, {}, {}, [])
    assert {o: h for o, _, h in mres["algebra_grounded"]}.get("PRED-c") is False


def test_grade_mutants_are_killed():
    ledger = _grade_ledger()
    reg = GRADE_REG
    base = {o for o, _, _ in ra.audit(ledger, {}, reg, [])["algebra_grounded"]}
    drop = _load_mutant(
        ('if terms and all(t.startswith("PROOF-") for t in terms):', "if False:")
    )
    assert {
        o for o, _, _ in drop.audit(ledger, {}, reg, [])["algebra_grounded"]
    } != base
    anyp = _load_mutant(
        (
            'if terms and all(t.startswith("PROOF-") for t in terms):',
            'if terms and any(t.startswith("PROOF-") for t in terms):',
        )
    )
    assert "PRED-mixed" in {
        o for o, _, _ in anyp.audit(ledger, {}, reg, [])["algebra_grounded"]
    }
    assert "PRED-mixed" not in base


def test_grade_shows_in_the_summary_line_and_report(tmp_path, capsys):
    import json

    led, regf, rep = tmp_path / "l.json", tmp_path / "r.json", tmp_path / "rep.md"
    led.write_text(json.dumps(_grade_ledger()))
    regf.write_text(
        json.dumps(
            {
                "register_version": "1.0",
                "open_roots": [],
                "chain_debt": [
                    {
                        "id": rid,
                        "kind": "dangling-derived-chain",
                        "issue": "https://github.com/JamesPagetButler/QBP/issues/656",
                    }
                    for rid in GRADE_REG
                ],
            }
        )
    )
    import sys as _sys

    old = _sys.argv
    _sys.argv = [
        "root_audit.py",
        "--ledger",
        str(led),
        "--register",
        str(regf),
        "--report-md",
        str(rep),
    ]
    try:
        rc = ra.main()
    finally:
        _sys.argv = old
    out = capsys.readouterr().out
    assert f"{ra.ALGEBRA_GROUNDED_LABEL}=4, of which also ungrounded=2" in out, out
    text = rep.read_text()
    assert ra.ALGEBRA_GROUNDED_LABEL in text and "`PRED-alg`" in text
    assert "status` on a non-numeric REF/EXT record is informational" in text
    assert rc == 0, out  # every gated dangling owner in the fixture is registered


# ---- issue #656 section C: the gate half of the per-kind ruling ------------------------------
# qbp-oppenheimer's ruling (issuecomment-7317538844): INSIGHT, OBS, COMP, CONSTRAINT and QBP-POS
# are CLAIMS, so they are gated like DERIV-/PRED-. Open-state kinds (CONJ, FLAG, HYP, OPEN) and
# KILLED stay report-only. Spellings are the ledger's own id prefixes.

NEW_CLAIM_PREFIXES = ("INSIGHT-", "OBS-", "COMP-", "CONSTRAINT-", "QBP-POS-")
UNGATED_PREFIXES = ("CONJ-", "FLAG-", "HYP-", "OPEN-", "KILLED-")
_DANGLER = dict(id="FLAG-dangler", status="coherent", prediction_chain=[])


def _claim_cases(prefix):
    """(label, ledger) per chain shape: an empty chain, and a chain whose only step dangles."""
    owner = f"{prefix}x"
    return owner, [
        ("empty", _chain_ledger(owner, [])),
        ("dangling", _chain_ledger(owner, ["FLAG-dangler"], _DANGLER)),
    ]


def _reg(owner):
    return {
        owner: {
            "id": owner,
            "kind": "dangling-derived-chain",
            "issue": "https://github.com/JamesPagetButler/QBP/issues/656",
        }
    }


def test_gated_set_is_exactly_the_ruling():
    assert set(ra.GATED_CHAIN_PREFIXES) == {"DERIV-", "PRED-", *NEW_CLAIM_PREFIXES}
    assert not any(p.startswith(ra.GATED_CHAIN_PREFIXES) for p in UNGATED_PREFIXES)


def test_new_claim_kinds_fail_unregistered_and_pass_registered():
    for prefix in NEW_CLAIM_PREFIXES:
        owner, cases = _claim_cases(prefix)
        for label, led in cases:
            bad = ra.audit(led, {}, {}, [])
            assert bad["gated_owner"](owner), (prefix, label)
            assert any(
                f.startswith(f"CHAIN DANGLING {owner}:") for f in bad["failures"]
            ), (prefix, label, bad["failures"])
            assert prefix.rstrip("-") not in bad["ungated_dangling"], (prefix, label)
            assert prefix.split("-")[0] not in bad["ungated_dangling"], (prefix, label)
            good = ra.audit(led, {}, _reg(owner), [])
            assert good["failures"] == [], (prefix, label, good["failures"])


def test_new_claim_kind_that_grounds_needs_no_register():
    proof = dict(
        id="PROOF-ok", status="coherent", proof_state="verified", prediction_chain=[]
    )
    for prefix in NEW_CLAIM_PREFIXES:
        owner = f"{prefix}x"
        res = ra.audit(_chain_ledger(owner, ["PROOF-ok"], proof), {}, {}, [])
        assert owner not in res["dangling"] and res["failures"] == [], prefix
        # a register entry for a grounded owner is stale (shrink-only)
        stale = ra.audit(_chain_ledger(owner, ["PROOF-ok"], proof), {}, _reg(owner), [])
        assert any(
            f.startswith(f"STALE REGISTER chain_debt {owner}")
            for f in stale["failures"]
        )


def test_open_state_and_killed_kinds_stay_report_only():
    for prefix in UNGATED_PREFIXES:
        owner = f"{prefix}x"
        led = _chain_ledger(owner, [])
        if prefix == "KILLED-":
            led["anchors"][0]["status"] = "killed"
        res = ra.audit(led, {}, {}, [])
        assert not res["gated_owner"](owner), prefix
        assert res["failures"] == [], (prefix, res["failures"])
        if prefix != "KILLED-":  # a live open-state owner is enumerated as report-only
            assert owner in res["dangling"]
            assert res["ungated_dangling"] == {prefix.rstrip("-"): 1}, prefix


def test_dead_new_claim_kind_is_not_gated():
    """A killed INSIGHT/OBS/… has no live derivation obligation, the same as a dead PRED."""
    for prefix in NEW_CLAIM_PREFIXES:
        owner = f"{prefix}x"
        led = _chain_ledger(owner, [])
        led["anchors"][0]["status"] = "killed"
        res = ra.audit(led, {}, {}, [])
        assert not res["gated_owner"](owner) and res["failures"] == [], prefix


def test_dropping_each_new_claim_prefix_is_killed():
    """Mutant per prefix: remove it from GATED_CHAIN_PREFIXES in the real source. The
    unregistered empty-chain owner of that kind then passes silently: the mutant is KILLED
    because this assertion sees the failure disappear."""
    for prefix in NEW_CLAIM_PREFIXES:
        mutant = _load_mutant((f'    "{prefix}",\n', ""))
        assert prefix not in mutant.GATED_CHAIN_PREFIXES
        owner = f"{prefix}x"
        led = _chain_ledger(owner, [])
        real = ra.audit(led, {}, {}, [])
        mres = mutant.audit(led, {}, {}, [])
        assert any(f.startswith(f"CHAIN DANGLING {owner}") for f in real["failures"])
        assert mres["failures"] == [], (prefix, mres["failures"])  # gate lost: KILLED


def test_report_lists_new_claim_kinds_as_gated(tmp_path):
    led = _chain_ledger("INSIGHT-x", [])
    res = ra.audit(led, {}, _reg("INSIGHT-x"), [])
    res["kill_routes"] = None
    rep = tmp_path / "r.md"
    ra.write_report(res, str(rep), "l.json", "r.json")
    text = rep.read_text()
    gated_hdr = next(l for l in text.splitlines() if l.startswith("### Dangling gated"))
    for prefix in NEW_CLAIM_PREFIXES:
        assert f"{prefix}*" in gated_hdr, gated_hdr
    assert "- `INSIGHT-x`" in text.split("### Dangling gated")[1].split("### Cycles")[0]


# ---- issue #656 fix round: rulings R1 (no bare-E grounding for claims) and R2 (open-state) ----
# qbp-oppenheimer, issuecomment-7977608262. Each mutant below is the real source with one check
# undone; the named test case must flip, so each mutant is KILLED.

_MUT_BARE_E = _MUT_BARE_E_SITE
_MUT_OPEN_PASS_THROUGH = (
    "            if node.startswith(OPEN_STATE_PREFIXES):\n"
    "                # issue #656 ruling R2",
    "            if False:\n                # issue #656 ruling R2",
)
_MUT_GRADE_OPEN_PASS_THROUGH = (
    "            and not node.startswith(OPEN_STATE_PREFIXES)\n",
    "",
)
_MUT_MARGINAL_DEAD = ('    "falsified",\n', '    "falsified",\n    "marginal",\n')
_PROOF_OK = dict(
    id="PROOF-ok", status="coherent", proof_state="verified", prediction_chain=[]
)


def _marginal_claim_ledger():
    return _chain_ledger("INSIGHT-m", [])


def _e_obs(**kw):
    return dict(id="OBS-e", provenance="E", prediction_chain=[], **kw)


OPEN_STATE = ("CONJ-", "FLAG-", "HYP-", "OPEN-")


def _through_open_state_ledger(prefix):
    """PRED-q -> <open-state step> -> PROOF-ok (verified): the step beyond grounds."""
    step = dict(id=f"{prefix}c", status="coherent", prediction_chain=["PROOF-ok"])
    return _chain_ledger("PRED-q", [f"{prefix}c"], step, _PROOF_OK)


def _fails(res, owner):
    return any(f.startswith(f"CHAIN DANGLING {owner}") for f in res["failures"])


def test_live_marginal_claim_with_empty_chain_stays_gated():
    led = _marginal_claim_ledger()
    led["anchors"][0]["status"] = "marginal"
    res = ra.audit(led, {}, {}, [])
    assert res["gated_owner"]("INSIGHT-m") and _fails(res, "INSIGHT-m")


def test_e_tagged_obs_grounds_only_under_the_meas_rule():
    bare = _e_obs(status="coherent")  # E, but no measurement provenance_kind
    marginal = _e_obs(status="marginal", provenance_kind="experiment")
    theory = _e_obs(status="coherent", provenance_kind="theory")
    good = _e_obs(status="coherent", provenance_kind="experiment")
    for bad in (bare, marginal, theory):
        assert not ra.anchor_grounds("OBS-e", bad), bad
        # as an owner: its own empty chain is gated
        own = ra.audit(
            {"derived_principles": [], "inputs": [], "anchors": [dict(bad)]}, {}, {}, []
        )
        assert _fails(own, "OBS-e"), bad
        # as a cited ground: the citing claim dangles
        cited = ra.audit(_chain_ledger("PRED-c", ["OBS-e"], bad), {}, {}, [])
        assert _fails(cited, "PRED-c"), bad
    assert ra.anchor_grounds("OBS-e", good)
    own = ra.audit(
        {"derived_principles": [], "inputs": [], "anchors": [dict(good)]}, {}, {}, []
    )
    assert own["failures"] == [] and "OBS-e" not in own["dangling"]
    cited = ra.audit(_chain_ledger("PRED-c", ["OBS-e"], good), {}, {}, [])
    assert cited["failures"] == []


def test_legacy_e_rule_is_unchanged_for_ungated_kinds():
    """R1 is scoped to gated claim kinds: a non-gated, non-open-state kind (here FIT-) still
    grounds on provenance E."""
    fit = dict(id="FIT-e", provenance="E", status="coherent", prediction_chain=[])
    assert ra.anchor_grounds("FIT-e", fit)
    assert (
        ra.audit(_chain_ledger("PRED-c", ["FIT-e"], fit), {}, {}, [])["failures"] == []
    )


def test_open_state_fixture_matches_the_code():
    assert set(OPEN_STATE) == set(ra.OPEN_STATE_PREFIXES)


@pytest.mark.parametrize("prefix", OPEN_STATE)
def test_path_through_open_state_step_dangles_even_when_the_step_beyond_grounds(prefix):
    """Gemini t2 nit: each open-state prefix, end to end, as an intermediate step."""
    res = ra.audit(_through_open_state_ledger(prefix), {}, {}, [])
    assert _fails(res, "PRED-q")
    assert res["dangling"]["PRED-q"] == [
        f"PRED-q -> {prefix}c (open-state record: grounds nothing, not a pass-through)"
    ]
    # and it is not counted as grounded by the report-only grade either
    assert "PRED-q" not in {o for o, _, _ in res["algebra_grounded"]}
    # an E-tagged open-state record is never a terminal either
    rec = dict(id=f"{prefix}e", provenance="E", status="coherent", prediction_chain=[])
    assert not ra.anchor_grounds(f"{prefix}e", rec)
    res = ra.audit(_chain_ledger("PRED-c", [f"{prefix}e"], rec), {}, {}, [])
    assert _fails(res, "PRED-c")


def test_r1_r2_mutants_are_killed():
    # (a) bare E grounds a gated claim again: the E-tagged OBS without a measurement kind
    #     grounds, so the citing PRED passes silently
    m = _load_mutant(_MUT_BARE_E)
    bare = _e_obs(status="coherent")
    assert m.anchor_grounds("OBS-e", bare)
    assert (
        m.audit(_chain_ledger("PRED-c", ["OBS-e"], bare), {}, {}, [])["failures"] == []
    )
    # (b) the walker passes through an open-state step: the path reaches PROOF-ok
    m = _load_mutant(_MUT_OPEN_PASS_THROUGH)
    for prefix in OPEN_STATE:
        led = _through_open_state_ledger(prefix)
        assert m.audit(led, {}, {}, [])["failures"] == [], prefix
    # (d) Gemini t2 minor: the grade's visitor (chain_terminators) passes through an
    #     open-state step: PRED-q reaches PROOF-ok there and is graded algebra-grounded
    m = _load_mutant(_MUT_GRADE_OPEN_PASS_THROUGH)
    for prefix in OPEN_STATE:
        led = _through_open_state_ledger(prefix)
        assert "PRED-q" not in {
            o for o, _, _ in ra.audit(led, {}, {}, [])["algebra_grounded"]
        }
        graded = {
            o: half for o, _, half in m.audit(led, {}, {}, [])["algebra_grounded"]
        }
        assert graded.get("PRED-q") is True, (
            prefix,
            graded,
        )  # listed (and flagged half)
    # (c) `marginal` counted as dead: the live marginal claim escapes the gate
    m = _load_mutant(_MUT_MARGINAL_DEAD)
    led = _marginal_claim_ledger()
    led["anchors"][0]["status"] = "marginal"
    mres = m.audit(led, {}, {}, [])
    assert not mres["gated_owner"]("INSIGHT-m") and mres["failures"] == []


def test_derived_kind_with_e_tag_is_not_a_terminal_as_owner_or_cited_ground():
    """RT2-F2: a FIT- record whose provenance_kind is derivation, tagged E, is not a terminal.
    As an owner its empty chain is walked (and, FIT being ungated, reported); as a cited
    ground the citing claim dangles. The mutant that drops the check is KILLED."""
    fit = dict(
        id="FIT-der",
        provenance="E",
        provenance_kind="derivation",
        status="coherent",
        prediction_chain=[],
    )
    own = ra.audit(
        {"derived_principles": [], "inputs": [], "anchors": [dict(fit)]}, {}, {}, []
    )
    assert "FIT-der" in own["dangling"]
    cited = ra.audit(_chain_ledger("PRED-c", ["FIT-der"], fit), {}, {}, [])
    assert _fails(cited, "PRED-c")
    m = _load_mutant(_MUT_DERIVED_KIND_ON_E)
    mown = m.audit(
        {"derived_principles": [], "inputs": [], "anchors": [dict(fit)]}, {}, {}, []
    )
    assert "FIT-der" not in mown["dangling"]
    assert (
        m.audit(_chain_ledger("PRED-c", ["FIT-der"], fit), {}, {}, [])["failures"] == []
    )


def test_untagged_experiment_claim_does_not_ground_and_mutant_is_killed():
    """RT2-F1: provenance T + experiment + coherent on a gated claim kind grounds nothing."""
    obs = dict(
        id="OBS-t",
        provenance="T",
        provenance_kind="experiment",
        status="coherent",
        prediction_chain=[],
    )
    own = ra.audit(
        {"derived_principles": [], "inputs": [], "anchors": [dict(obs)]}, {}, {}, []
    )
    assert _fails(own, "OBS-t")
    cited = ra.audit(_chain_ledger("PRED-c", ["OBS-t"], obs), {}, {}, [])
    assert _fails(cited, "PRED-c")
    m = _load_mutant(_MUT_DROP_E_REQUIREMENT)
    assert (
        m.audit(_chain_ledger("PRED-c", ["OBS-t"], obs), {}, {}, [])["failures"] == []
    )
