---
name: Tier 2 - Code/Tests
about: Code changes, tests, config, housekeeping (dual AI review)
labels: tier-2-review
---

## Summary

<!-- What does this PR do? Why is it needed? -->

## Type of Change

<!-- PICK-ONE GROUP (#507 §5): tick the selected line and DELETE the unselected lines, or ⊘-strike them (`- [ ] ~~option~~ ⊘ reason`). An unticked box must always mean undone work, never "not selected". -->

- [ ] Bug fix
- [ ] New feature
- [ ] Test addition/update
- [ ] Configuration change
- [ ] Housekeeping/refactor

## Linked Issue(s)

<!-- Use "Closes #X" or "Fixes #X" -->

## Changes Made

<!-- List key changes -->

-

## Test Plan

<!-- How was this tested? -->

- [ ] Existing tests pass
- [ ] New tests added (if applicable)
- [ ] Manual testing performed

## Mechanical verification evidence (links, not assertions)

<!-- Body claims are not evidence. Every applicable box needs a pointer a
     reviewer can click; a claim without a link is treated as UNVERIFIED.
     If this PR makes a quantitative physical claim, use the Tier-3 template
     instead (theory-element headline required there). -->

- [ ] CI green at the head sha — evidence box: the notifier (`pr-check-status.yml`) ticks it once every technical check passes (TECH-GREEN) and un-ticks it at RED; do not hand-tick (#538)
- [ ] Clean-checkout build/tests: <!-- CI run link -->
- [ ] Gate scripts touched by this PR's paths: <!-- CI link -->
- [ ] Differential oracle (if oracle-relevant paths touched): PASS / FAIL+table / N-A: <!-- link -->

## Assumption ledger (per `inter/decision-boundary.md`, QBP#654 D4)

<!--
What does this PR add as a ROOT (an AXIOM-/POST-/META-/INTERP- id, per `scripts/root_audit.py`), and what forces it?
Answer each with one of the four-bucket exits (Conversation MO §10b):
  proved (cite a verified PROOF- anchor or the derivation chain),
  forced (cite a coherent/converged MEAS- anchor, or the SPECIFIC prior ruling or ledger rule as a
         JamesPagetButler/* issue or PR URL, verifiably),
  open (give the kill condition: one kill per question, a real falsifier, not the claim's own negation;
        never phrase it as a request), or withdrawn/retired.
A beekeeper ruling settles scope, priority or process, never a physical truth.
Not boxes: `scripts/root_audit.py` (runs as a CI check on every PR; not a required merge check) gates the structure, meaning a forcer
or a kill is present. The Red Team confirmer checks that the cited forcer really forces this root.
-->

- **Roots added:** <!-- root ids (AXIOM-/POST-/META-/INTERP-), or "none" -->
- **What forces each one:** <!-- proved: … / forced by: … / open, kill: … / withdrawn or retired / N/A if no roots -->
- **Beekeeper ruling requested:** <!-- none / scope, priority or process (say which). If it touches a physics claim: is it decidable from the axioms? If yes, or if the honest answer is "open", do not ask for a ruling. -->

## CTH anchor impact (per `docs/workflows/review_anchoring.md`)

<!--
If this PR touches paper/**, proofs/**, analysis/**, or archive/**,
declare the CTH inventory impact below. If none of those paths are
touched, write "N/A — no anchor-bearing paths modified" and skip
the routing-axis section.

Anchor types (per docs/workflows/review_anchoring.md PR #413):
AXIOM-* / DERIV-* / MEAS-* / OBS-* / PRED-* / FLAG-* / INST-*
/ CONJ-* / CONV-* / KILLED-* / WISDOM-* / FORK-* / CHAIN-*
/ INSIGHT-*

Tracked baseline: archive/cth-inventory/confluent-trust-inventory-v5_3.json
Routing rubric: docs/workflows/pr7_conflict_routing_rubric.md (v0.2)
-->

- **New anchors minted:** <!-- e.g., DERIV-spectral-triple-as-invariant; OBS-jwst-grb-counterpart -->
- **Anchors revised:** <!-- e.g., WISDOM-003 (statement narrowed per §9.7); PRED-foo (status: open → falsified) -->
- **Anchors retired:** <!-- e.g., KILLED-f4-info-theoretic-justification -->
- **Routing axis** (per `docs/workflows/pr7_conflict_routing_rubric.md` v0.2):
  <!-- PICK-ONE GROUP (#507 §5): tick the selected line and DELETE the unselected lines, or ⊘-strike them (`- [ ] ~~option~~ ⊘ reason`). An unticked box must always mean undone work, never "not selected". -->
  - [ ] theory-axis → co-sign by @qbp-oppenheimer needed
  - [ ] schema-axis → co-sign by @cth-implementor needed
  - [ ] two-axis → both co-signs needed (schema first, then theory)
  - [ ] not-conflict / auto-fold (no co-sign)
  - [ ] N/A — no anchor impact

## Checklist

- [ ] Code follows project style
- [ ] Self-review completed
- [ ] No secrets or credentials included
- [ ] CTH anchor impact declared above (or marked N/A)

<!-- Each box is ticked by the hand that owns it. HVR + Merge authorized: PURE HOUSEKEEPING ONLY
     (`housekeeping` label, no theory touched: tooling, CI, docs, process, incl. Lean/Agda proof
     *tooling* that changes no proof statement) ⊘-nils both — replace each line with
     `- [ ] ~~<box text>~~ ⊘ pure housekeeping`. Any PR touching theory (a `proofs/` statement,
     `docs/foundations/`, a result claim) keeps both, and so does every other non-housekeeping
     PR. When in doubt, treat it as theory. The `Merge-blocking boxes` check rejects a nil'd
     HVR/Merge-authorized box unless the PR is `housekeeping`-labelled and changes nothing under
     proofs/, docs/theory/, docs/foundations/, paper/, archive/cth-inventory/ and no merge-lane
     file (CONTRIBUTING.md, review_tiers.md, these templates, CODEOWNERS, the review/box/label/
     tier/merge/close-gate workflows and their scripts, or a workflow / composite-action edit
     that grants write, touches any secret but GITHUB_TOKEN or calls gh pr merge/edit/close /
     gh issue close/reopen/edit; ordinary CI and proof tooling
     stays housekeeping); otherwise both boxes must be present and ticked. Keep this region:
     a theory or merge-lane PR without it is red.
     Beekeeper ruling 2026-11-24, QBP#714 issuecomment-7147354671; CONTRIBUTING.md
     §Housekeeping vs theory. -->

## Sign-off required (merge-blocking):

- [ ] Red Team review (Claude)
- [ ] Gemini review (real API)
- [ ] Human Visual Review (beekeeper) — nil only if pure housekeeping (see comment above)
- [ ] Merge authorized (beekeeper; QBP lane) — nil only if pure housekeeping (see comment above)

---
*Tier 2: Dual AI review required (Red Team + Blue Team)*
