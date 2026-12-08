# Review Tiers Reference

*Comprehensive guide to the QBP tiered review system. Single source of truth for tier selection, checklists, tool configuration, and BLOCKING criteria.*

**Living document:** This will be refined after Sprint 3 completes with a full sprint's worth of interactions. See #346 for ongoing improvements.

---

## Tier Selection Decision Tree

```
Is this a design decision before implementation begins?
  YES → Tier 0 (Pre-Implementation Critique)

Does this change physics formalism, axioms, or formal proofs?
  YES → Tier 3 (Deep Review)

Does this change code behavior, tests, or results?
  YES → Tier 2 (Standard Review)

Is it docs, formatting, comments, or process only?
  YES → Tier 1 (Light Review)

Default → Tier 2
James can upgrade or downgrade any PR's tier.
```

---

## Activation Matrix (Pattern × Tier)

Cross-walks the 5 prescriptive [collaboration patterns](claude_gemini_communication.md#6-prescriptive-collaboration-patterns) against the 4 review tiers. Tells you "for tier X, which patterns activate, and when."

| Pattern | Tier 0 | Tier 1 | Tier 2 | Tier 3 | Trigger | Human in loop? |
|---|---|---|---|---|---|---|
| **1. Pre-Implementation Critique** | ✅ **default** | optional | recommended for non-trivial impl | recommended for non-trivial impl | Non-trivial design decision before code | No (routine) |
| **2. Structured Debate** | n/a | n/a | on contested BLOCKING finding | on contested BLOCKING finding | Reviewers disagree on whether a finding is BLOCKING | Tie-break only (after 3 unconvergent rounds) |
| **3. Session-Based Reviews** | n/a | optional | ✅ **required** if multi-round | ✅ **required** if multi-round | PR Round 2+ where Gemini previously reviewed | No (routine) |
| **4. Human Tie-Breaking** | rare | rare | escalation | escalation | (a) Pattern 2 doesn't converge, (b) finding affects sprint direction, (c) AC contested | **YES** (by definition) |
| **5. Interactive Questions** | as needed | as needed | as needed | as needed | Claude needs James's input on a decision | **YES** (by definition) |

### Tool configuration per Pattern × Tier intersection

| Pattern | Gemini tool | Thinking mode | Session ID | Notes |
|---|---|---|---|---|
| 1. Pre-Implementation Critique | `critique_my_approach` | `thinking=true` | new session | Advisory only — no PR comment unless flaw blocks impl |
| 2. Structured Debate | `debate_turn` | `thinking=true` | continue session across rounds | Max 3 rounds before Pattern 4 escalation |
| 3. Session-Based Reviews (Tier 2) | `review_document` | `thinking=true` | continue session across rounds | Persist session_id in PR comment for next round |
| 3. Session-Based Reviews (Tier 3) | `review_document` | `thinking=true`, `thinking_budget=16000` | continue session across rounds | Higher budget for theory-paper sections |
| 4. Human Tie-Breaking | `record_decision` (post-resolution) | n/a | n/a | Decision recorded for cross-session continuity |
| 5. Interactive Questions | `AskUserQuestion` (Claude-native) | n/a | n/a | James may reject framing → reformulate |

### Quick reference: "What do I need for this PR?"

| Situation | Tier | Patterns to invoke |
|---|---|---|
| Docs-only change | 1 | Pattern 1 optional + Pattern 5 if scope ambiguous |
| Bug fix or new test | 2 | Pattern 1 (if non-trivial), Pattern 3 (Round 2+) |
| Refactor with behavior change | 2 | Patterns 1 + 3, possibly Pattern 2 on contested findings |
| New experiment phase | 3 | Patterns 1 + 3, almost always Pattern 5 at scope decisions |
| Theory-paper section | 3 | Patterns 1 + 3, Pattern 2 on algebraic/physical disagreements |
| Plan or architecture decision | 0 → 2/3 | Pattern 1 (before impl), then per impl tier |
| Disputed BLOCKING finding | (carries from impl tier) | Pattern 2 → Pattern 4 if unconvergent |
| Routine sprint phase work | 2 | Patterns 1 + 3; Patterns 4 + 5 if scope or direction is contested |

### Escalation thresholds (Pattern 4 trigger detail)

Pattern 4 (Human Tie-Breaking) is the escape hatch from Pattern 2's debate loop, and it has strict triggers to avoid becoming a routine bottleneck:

| Trigger | Threshold | Example |
|---|---|---|
| Pattern 2 unconvergent | **3 debate rounds** with no agreement on BLOCKING status | "Furey says CCvS coefficient is X; Feynman says X' — neither persona budges after 3 rounds" |
| Finding affects sprint direction | Any finding that would change the next phase's scope or acceptance criteria | "Reviewer flags that Sprint 4 cannot start without solving Y" |
| AC contested | Reviewers disagree on whether an AC is satisfied | "Red Team says AC #3 PASS via evidence Z; Gemini says PARTIAL because Z doesn't address sub-condition Z'" |
| Anchor unavailable | Pattern 1-3 cannot resolve because the required anchor (per [`review_anchoring.md`](review_anchoring.md)) doesn't exist | "Both reviewers agree we need a Lean theorem for claim Y, but no theorem exists yet" |

**Anti-bottleneck principle:** if a finding doesn't match a trigger above, the reviewers must resolve via Pattern 2 (debate) or accept the finding as NON-BLOCKING. Pattern 4 is not a substitute for thinking.

---

## Tier 0: Pre-Implementation Critique

**When:** Before implementing any non-trivial design decision.

**Purpose:** Catch flaws, edge cases, and missed alternatives *before* code is written. Cheaper to fix a plan than refactor an implementation.

| Aspect | Detail |
|--------|--------|
| **Trigger** | Claude is about to implement something non-trivial |
| **Reviewer** | Gemini via `critique_my_approach` |
| **Tool config** | `thinking=true` |
| **Blocking?** | No — advisory only |
| **Output** | Critique informs implementation; not posted as formal review |

**Precedent:** PR #340 — Gemini's critique changed single-file to split nearfield/farfield results, improved grid assertion from `np.allclose` to `np.array_equal`.

**When to skip:** Single-line fixes, obvious bugs, tasks where James gave specific instructions.

**Weight:** Advisory means Tier 0 does not block PR creation. However, Tier 2/3 reviewers should reference any Tier 0 findings — if a critique flagged a flaw that wasn't addressed, that becomes a Tier 2/3 BLOCKING finding.

---

## Tier 1: Light Review

**When:** Changes that don't affect behavior — docs, typos, formatting, comments, process updates.

| Aspect | Detail |
|--------|--------|
| **Trigger** | PR opened with docs-only changes |
| **Reviewer** | Single AI review (Red Team OR Gemini, not both) |
| **Tool config** | `thinking=false` for Gemini |
| **Blocking?** | Only if factually wrong |
| **Label** | `tier-1-review` |
| **Human Visual Review** | Not required (no visual artifacts to inspect) |

### Tier 1 Checklist

- [ ] Content is factually accurate
- [ ] No broken links or rendering issues
- [ ] Consistent with existing documentation
- [ ] AC verification (if issue linked)

---

## Tier 2: Standard Review

**When:** Changes that affect behavior but not core theory — bug fixes, new tests, tooling, housekeeping code.

| Aspect | Detail |
|--------|--------|
| **Trigger** | PR with code, test, or config changes |
| **Reviewers** | Red Team (Sabine, Grothendieck, Knuth) + Gemini (Furey, Feynman) |
| **Sequence** | Red Team first, then Gemini (Gemini sees Red Team context) |
| **Tool config** | Gemini: `thinking=true`, `session_id` for multi-round PRs |
| **Blocking?** | Yes — FAIL items block merge |
| **Label** | `tier-2-review` |
| **Human Visual Review** | **Required** — see below. **Exception: pure housekeeping** (⊘-nil; see [Housekeeping vs theory](#housekeeping-vs-theory-hvr-and-merge-authorized)) |

### Tier 2 Checklist

- [ ] Logic is correct (no bugs introduced)
- [ ] Tests cover the change
- [ ] No security vulnerabilities (OWASP top 10)
- [ ] Code style consistent with codebase
- [ ] **Scale compatibility check** — datasets on shared axes must not differ by >10× in characteristic scale (see [Known AI Blind Spots](#known-ai-blind-spots))
- [ ] AC verification (if issue linked)
- [ ] **Human Visual Review completed** (James inspects outputs) — or ⊘-nil'd with reason `pure housekeeping`

### Human Visual Review (Tier 2+)

After AI reviews complete, AI prepares visual artifacts for James:

| Artifact | When to include |
|----------|----------------|
| Regenerated plots with PR's changes | Any PR touching physics or results |
| Side-by-side numerical comparison tables | Any PR changing computation outputs |
| Before/after screenshots | Any PR changing visualization |
| Traffic-light AC status table | All Tier 2+ PRs |

James inspects these visually. His pattern recognition catches anomalies that sequential text-based AI review misses (proven: unit issue, results format issue). Findings from Human Visual Review are BLOCKING.

### Housekeeping vs theory: HVR and `merge authorized`

Beekeeper ruling, approved 2026-11-24 ([QBP#714 issuecomment-7147354671](https://github.com/JamesPagetButler/QBP/issues/714#issuecomment-7147354671)): *"I work with the notary on permission and they should be able to merge housekeeping work, I still hold a hrv and accept to merge on theory work."*

| PR kind | Beekeeper HVR + `merge authorized` | Merger |
|---|---|---|
| **Pure housekeeping** — `housekeeping`-labelled and touches no theory: tooling, CI, docs and process, including Lean or Agda proof *tooling* that changes no proof statement | **Not required**, even at Tier 2. ⊘-nil both boxes: `- [ ] ~~Human Visual Review (beekeeper)~~ ⊘ pure housekeeping` | notary-implementor under the notary lane (author ≠ reviewer ≠ merger, notarisation record), once CI, Red Team, Gemini and every other box are green |
| **Touches theory in any way** — Tier 3, a proof statement in `proofs/`, anything in `docs/foundations/`, a result claim — whatever its label | **Required** | notary-implementor under the notary lane (author ≠ reviewer ≠ merger, notarisation record), only after both boxes are ticked |
| **Every other Tier 2+ PR** — not pure housekeeping (no `housekeeping` label, or it touches merge-lane / governance files) | **Required**, as before the ruling | merge-lane / governance PRs: **the beekeeper**; otherwise unchanged: the existing QBP lanes (incl. the QBP#714 cross-merge lane), only after both boxes are ticked |
| **Doubtful case** | **When in doubt, treat it as theory** (boxes required) | as for theory |

Mechanical guard (item 8 below): The `Merge-blocking boxes` check enforces this from the PR's changed paths and labels. (1) A ⊘-nil'd HVR / `merge authorized` / beekeeper box is accepted only on **pure housekeeping**: `housekeeping` label, no theory-bearing path (`proofs/`, `docs/theory/`, `docs/foundations/`, `paper/`, `archive/cth-inventory/` — the union of PR Process Lints §1 and the Tier-3 gate; a rename counts both its old and new path), no `tier-3-review` label, and no merge-lane / governance file: `CONTRIBUTING.md`, this file, the PR templates, the lane-power allowlist `docs/workflows/lane-power-allowlist.json`, any `CODEOWNERS`, the **lane workflows** (those that read or write review state, boxes, labels or tiers, or gate merges or issue closes: merge-blocking boxes, Tier-3 gate, notifier, PR Process Lints, closing-AC guard, reopen-falsely-closed, closed-AC sweep, pending upgrades) and the `scripts/` files they run or import (derived from the judging copy), plus any changed workflow or composite action (`.github/actions/**/action.y*ml`) that grants any `write` scope or `write-all` at workflow or job level (read structurally with a YAML parser, so anchors, block scalars and escapes resolve; a file that does not parse counts as power; only `security-events` is exempt, and only while the ruleset has no code-scanning rule; a job-level grant is also exempt when that exact workflow job is listed in `docs/workflows/lane-power-allowlist.json`, read from the judging base copy, with its scopes and a sha256 pin of the job (plus every other top-level key of the workflow) that still matches, and every step of the job is an inline `run:` or a remote action pinned to a 40-hex sha — no local `./` action, `docker://`, `actions/checkout`, `*download-artifact*`, `actions/cache`, `container` or `services`, and no `needs` in an expression except `needs.<id>.result` / `needs.*.result` (so no upstream job's outputs), and the job runs on a GitHub-hosted runner: `runs-on` is one plain or quoted string from the closed hosted-label set in `scripts/merge_blocking_check.py` (`ubuntu-latest`, `ubuntu-24.04`, `ubuntu-22.04`, …), so no `self-hosted`, no list, no `group:` / `labels:` form, no `${{ }}` expression, no missing `runs-on`, and no spelling the YAML parser reads differently (a self-hosted workspace persists between jobs) — workflow-level grants never are, and a missing or malformed allowlist exempts nothing; reviewer duty on every allowlist entry (the gate cannot always see these): (a) each pinned `uses:` sha is a commit of the named owner/repo, not a 40-hex-named tag or branch, and not an imposter commit reachable only from a fork; (b) no step is an action that clones or checks out repo content under another name (a renamed or forked checkout action); (c) no step fetches artifacts or repo content (`gh run download`, `actions/github-script` calls that download artifacts or read repo content, `curl …/raw/… | bash`, `git clone`) or other data an unpinned job produced; (d) `runs-on` labels are trusted to route to GitHub-hosted runners, so the reviewer confirms in the repo settings that no self-hosted runner is registered with a hosted-looking label), references `secrets` in any form or case other than exactly `secrets.GITHUB_TOKEN`, calls `gh pr merge|edit|close` / `gh issue close|reopen|edit` or any `gh api`, or is a symlink. A changed helper file in a composite action counts if it, or its enclosing `action.yml`, does. This backstop relies on the repo setting `default_workflow_permissions: read`, which only the beekeeper can change. Ordinary CI and proof tooling (e.g. Agda or Lean CI) stays housekeeping (beekeeper decision 2026-11-26, PR #838). Paths decide theory status; a label can only add it. (2) Every other PR with a merge-blocking region, except a plain `tier-1-review` PR, must carry a **ticked** Human Visual Review box and a **ticked** `merge authorized` box; a deleted or renamed box turns the check red. The nil-name match in (1) is a first line only: cross-script lookalikes and spaced letters evade it, and (2) is the backstop that catches them, because the canonical box is then missing. (3) A theory-bearing or merge-lane PR with **no** merge-blocking region is red; every other PR without a region keeps the #781 warn-only policy. Proof tooling under `proofs/` therefore keeps its boxes (fails closed: when in doubt, theory). A result claim outside those paths cannot be detected mechanically; the author and reviewers own that call. A PR that changes the review tiers, any merge lane, governance, the delegation or a constitutional document is merged by the beekeeper, never via the notary lane.

---

## Tier 3: Deep Review

**When:** Changes that affect physics formalism, axioms, formal proofs, or architecture. New experiment phases.

| Aspect | Detail |
|--------|--------|
| **Trigger** | PR with theory, proofs, or architectural changes |
| **Reviewers** | Red Team → Gemini (strictly sequential) |
| **Sequence** | Red Team first; Gemini reviews with Red Team findings as context |
| **Tool config** | Gemini: `thinking=true`, `session_id` always |
| **Blocking?** | Yes — strict. All findings require resolution. |
| **Label** | `tier-3-review` |
| **Human Visual Review** | **Required** — James inspects all visual outputs (never ⊘-nil'd: Tier 3 is theory) |

### Tier 3 Checklist

- [ ] Physics is correct (equations, derivations, predictions)
- [ ] Axiom consistency maintained
- [ ] Formal proofs compile without `sorry`
- [ ] Proofs correspond to ground truth claims
- [ ] No simulation-steered proving (axiom-first principle)
- [ ] Tests match ground truth within tolerance
- [ ] **Scale compatibility check** — datasets on shared axes must not differ by >10× in characteristic scale
- [ ] AC verification (if issue linked)
- [ ] **Human Visual Review completed**
- [ ] **Dimensional/unit consistency verified**

---

## Session-Based Reviews (Multi-Round PRs)

For PRs that go through multiple review rounds, Gemini reviews use `session_id` to maintain context across rounds.

**How it works:**
1. Round 1: Gemini reviews via `review_document`. Claude records the returned `session_id`.
2. Claude fixes findings, pushes new commits.
3. Round 2: Gemini re-reviews with the same `session_id`. Gemini can now say "you fixed X but introduced Y" or "my previous concern about Z is now resolved."
4. Continues until PASS.

**Why:** Without session continuity, Gemini reviews each round from scratch, losing context about what it previously flagged. This leads to repeated findings and missed regressions.

**Technical:** The Gemini MCP server persists sessions in `~/.claude/mcp-servers/gemini/state/`. No external infrastructure needed.

---

## BLOCKING Criteria (Formalized)

### BLOCKING (merge cannot proceed)

- Acceptance criteria FAIL or PARTIAL
- Physics error (wrong equation, incorrect prediction, dimensional inconsistency)
- Axiom violation (proof relies on unvalidated assumption)
- Formal proof gap (`sorry` in proof, theorem doesn't match claim)
- Security vulnerability
- Human Visual Review finding (James spots an anomaly)
- Test failure
- Any unforeseen critical error not listed above — when in doubt, it's BLOCKING

### Anchoring discipline (standing rule, effective 2026-05-13)

Every BLOCKING-class claim in a Tier 2+ review must terminate at a verifiable artifact: a Lean theorem at file:line, a simulation output with numerical value + source, a published experimental citation, a pre-registered ground-truth document, or a formally derived dimensional/algebraic identity. Reviews containing unanchored blocking claims are **returned to the reviewer** and not read on merits until re-anchored. Full rule + examples + return mechanic: see [`docs/workflows/review_anchoring.md`](review_anchoring.md). Precedent incident: PR #407 Round 1 (three reviewers each missed three one-line check failures).

### Evidence-first discipline (standing rule, effective 2026-06-04)

The anchoring rule's mirror image, applied to the PR **author's** claims:

1. **Body claims are not evidence.** Before content review, the reviewer checks
   each box in the PR's "Mechanical verification evidence" section against its
   link. A claim without a link (or with a link to a dirty-working-dir run
   rather than a clean-checkout CI run) is marked **UNVERIFIED** in the review
   and the corresponding AC cannot be assessed PASS on the author's word.
2. **The theory-element headline is a review object.** For Tier-3 theory PRs the
   three-way comparison table (Experimental evidence | QBP | PhysLean baseline)
   must be present, complete, and in **QBP canonical units with linked
   conversion provenance**. Missing pillar, silently-blank baseline, or
   mixed/hand-converted units = BLOCKING.
3. **Differential-test rows are review objects.** When the PhysLean↔QBP
   differential oracle reports FAIL or BOUNDARY rows, the review must reproduce
   the table and classify each row: *physics discrepancy* / *rounding artifact*
   / *fixture drift*. "The test ran" is not "the review consumed the test."
   Precedent: the #492 1-ULP finding (differential run caught what three
   reviewers reading content could not).
4. **AC items asserting numerical correctness cite the differential run**, not
   the author.
5. **External-comparator rule (beekeeper-ratified 2026-06-04):** external
   physics libraries (PhysLean/physlib or any successor) are **never premises,
   only comparators**. No QBP theorem may import them or cite their theorems as
   proof steps; they appear exclusively as the baseline pillar of the three-way
   headline and in the differential harness, touching QBP only at the JSON
   boundary. Mechanically backstopped: external libraries are absent from
   QBP's lake manifest, so a smuggled import fails the build. Reviewers treat
   any external-library citation inside a `proofs/` derivation as BLOCKING
   epistemic smuggling. (Mirror sentence lands in `layer-architecture.md` §2
   once PR #497 merges — tracked in the migration plan.)
6. **Truth-in-labelling extends to prose surfaces:** PR titles, commit
   messages, and review summaries are held to the same standard as Lean
   identifiers (layer-architecture §3.4) — they state what is established,
   not what is hoped. An overclaiming title ("proves X" when the kernel
   proves a weaker Y) is a reviewer-flagged BLOCKING finding: titles and
   commit messages enter the immutable git log, where they outlive their
   caveats.

7. **Mechanical backstops (#507, 2026-10-22) — advisory unless the beekeeper
   flips them:** `PR Process Lints` (`.github/workflows/pr-process-lints.yml`)
   runs `scripts/check_pr_prose_claims.py` on every PR open/edit/sync:
   (§1) a verdict word in the title of a theory-bearing PR (label
   `tier-3-review` or paths under `proofs/`, `docs/theory/`, `docs/foundations/`)
   with no verdict headline in the body; (§2) an "oracle" evidence line that
   names no in-repo fixture/config path with a pinned sha. Both surface as
   `::warning::` annotations and exit 0 — the reviewer stays the authority
   (rule 6). Passing `--strict` in the workflow makes them blocking; that flip
   is the beekeeper's choice and is recorded on #507. The same workflow holds
   the blocking `workflow_run` drift lint (`scripts/check_notifier_workflow_list.py`):
   every PR-triggered workflow must be in the notifier's list, or its completion
   can never finalise a verdict. The notifier itself now (a) refuses the
   merge-ready verdict when GitHub reports `mergeable: CONFLICTING` (resolve
   first — #507 §6) and (b) posts a 🟡 nudge, not merge-ready, while any
   merge-blocking sign-off box (github-best-practices §2.2 regions, parsed by
   `scripts/pr_merge_blocking_boxes.py`) is unticked — auto-nudge, never
   auto-tick (#507 §4) — and (c) fails closed (federation rule R3): a body
   with **no** §2.2 region at all (neither the label line nor the sentinel)
   gets 🟡 "sign-off state not assessable", never ✅, because reviewer boxes
   in any other shape are not read.

8. **Merge-blocking boxes are a REQUIRED STATUS CHECK (#507 §7, beekeeper
   ruling 2026-10-27: BLOCKING RATIFIED).** The check `Merge-blocking boxes`
   (`.github/workflows/merge-blocking-boxes.yml` →
   `scripts/merge_blocking_check.py`) goes **red** on every PR whose body has
   an unticked box inside a §2.2 merge-blocking region (label line
   `Sign-off required (merge-blocking):` / `Merge-blocking:` / `##` heading
   form, or the `<!-- merge-blocking -->` sentinel); it re-runs on
   `pull_request: edited`, so ticking the box clears it. Once the beekeeper
   adds that exact check name to the master ruleset's required status checks
   (repo-admin — #507 AC13), the merge button is disabled while a box is
   unticked, **for everyone including the beekeeper** (no `--admin`; the
   process forbids it — bma-systema#245 is the incident this closes).
   **Two consumers, one parser:** the notifier's 🟡 nudge (item 7b, human
   readable, names the boxes and — since #507 AC4, `scripts/pr_box_evidence.py`
   — cites any detected APPROVE-class post by/for a box's hand, with its
   reviewed-sha vs head; detection is nudge-only, the owner still ticks) and
   this red check (mechanical block) both read `scripts/pr_merge_blocking_boxes.py`;
   the contract parse is co-signed by qbp-architecture. **Auto-nudge, never
   auto-tick:** the hand that owns a box ticks it, or ⊘-nils it with a reason
   (`- [ ] ~~option~~ ⊘ reason`); a struck fragment inside a live ask stays
   unticked. **Scope guard on beekeeper boxes (#835):** a ⊘-nil'd box naming
   HVR / `merge authorized` / the beekeeper turns the check **red** unless the
   PR is pure housekeeping, every other Tier 2+ PR must carry both boxes
   ticked, and a theory / merge-lane PR without a region is red (see
   "Housekeeping vs theory" under Tier 2). The job reads the PR's
   labels and changed files (renames: both paths) and re-runs on
   `labeled`/`unlabeled`; a label added with `GITHUB_TOKEN` does not re-trigger
   it, so theory status comes from paths, never from a label it may not see. **No-region policy:** a body with no §2.2 region at all passes
   this check with a `::warning::` naming the fix (the notifier still withholds
   ✅ for it, item 7c) — not blocking until the PR templates carry the region
   everywhere; the beekeeper flips absence to blocking by adding
   `--absent-blocks` to the check step (one line; tracked as #781, AC: every
   PR template carries the region). **The judge is not the evidence:** the
   check runs from a checkout of the PR's *base* sha (`base/scripts/…`), so a
   PR that edits the check or the parser is still judged by the base copy.
   The PR's own self-tests run in a separate job (`Merge-blocking boxes (head
   self-test)`), never on the judge's runner, so head code cannot rewrite
   `base/` (PR #838 round 5); the head copy judges only when the base lacks a script (first landing,
   `::warning::` + `verdict-source=head(bootstrap)` in the log). An unticked box in a
   PR's *test plan* or *checklist* (outside the region) never blocks — only
   sign-off boxes do. Wiring step (beekeeper): Settings → Rules → master
   ruleset → *Require status checks to pass* → add `Merge-blocking boxes`.

   **Three-layer defense (#507 AC17).** Box truth on a PR is held by three
   layers that fail independently: a mechanical layer that owns the evidence
   boxes it can prove and makes every other unticked box visible, a scheduled
   sweep that backstops it, and the hand that owns each judgment box ticking
   it the moment its evidence lands — never as the tail of a merge or a
   watcher (FAULT-S4-002). No layer ticks a sign-off, Human-Visual-Review or
   merge-blocking box but its owner; the first two only surface an unticked
   box and cite what would justify ticking it (auto-nudge, never auto-tick).

   | Layer | What it does | Record |
   |---|---|---|
   | 1. Notifier (mechanical) | Self-ticks the `CI green` evidence box at TECH-GREEN (#815; was ALL-GREEN) and un-ticks it at RED (PR #534 `07accf8`); the §2.2 parser counts that box as `evidence`, never `unticked` (CI is enforced by the required checks — `CI Gate`, `lake build` — not by the box; the box is a visible record only); posts the 🟡 nudge naming each unticked §2.2 box (PR #731 `cae9386`) and cites a detected APPROVE-class post by/for the box's hand with its reviewed-sha vs head (#507 AC4, `scripts/pr_box_evidence.py`); the red `Merge-blocking boxes` required check disables the merge button while a box is unticked (PR #780 `369905e`) | `.github/workflows/pr-check-status.yml`, `.github/workflows/merge-blocking-boxes.yml` |
   | 2. Herschel sweep (backstop) | The box-keeper sweep ticks machine-verifiable EVIDENCE boxes only — CI green after `gh pr checks` shows 0 non-pass, axioms clean, gate exit-0 — once the evidence is in hand; it never ticks a sign-off, HVR or merge-blocking box (PR #536 `b38235c`) | `docs/workflows/herschel_box_keeper.md` §2 |
   | 3. In-the-moment (the hand) | The hand that owns a box ticks it when the evidence lands — a deliberate, decoupled step, never the tail of a watcher or a merge; the box line cites the evidence (FAULT-S4-002 fix 3) | `docs/process_violation_log.md` FAULT-S4-002 |

Precedent incidents (all 2026-06-04): PR #493 did not build from a clean
checkout (missing root aggregator; both Tier-3 reviews read content only);
`LieAlgebraIso.lean` never compiled since authoring (caught by aggregator
wiring, not review); #492 (caught by differential run, not review).

**Rationalization-prevention addition:** "The PR body says the build is green"
→ body claims are assertions; only a clean-checkout CI link is evidence.

### NON-BLOCKING (note but don't block)

- Style suggestions (naming, formatting preferences)
- Alternative approaches ("could also do X")
- Documentation wording improvements
- Performance optimization ideas
- Code cleanup suggestions

### CONTESTED (use Debate Lite)

When Claude and Gemini disagree on whether a finding is BLOCKING:

```markdown
## CONFLICT: [finding ID]
**Claude position:** [X]
**Gemini position:** [Y]
**Impact:** BLOCKING / NON-BLOCKING
**Recommendation:** [which position to adopt, or "escalate to James"]
```

**Rules:**
- Used only for genuine disagreements on BLOCKING items
- Not a multi-round debate — a structured presentation for James
- James resolves CONFLICTs; decision recorded via `record_decision` or issue comment
- If both agree it's non-blocking, no CONFLICT block needed

---

## Review Summary Format

All review summaries should be optimized for James's workflow (dyslexic, high pattern recognition, visual-spatial strength):

### Lead with visual/table format

| Format | Use for |
|--------|---------|
| Traffic-light table (PASS/FAIL/PARTIAL) | AC verification |
| Side-by-side comparison | Before/after numerical changes |
| Bullet points | Key findings (3-5 max) |
| CONFLICT block | Disagreements requiring James's input |

### Then provide detail

Prose explanation follows the visual summary, not the other way around. James scans the table first, reads prose only for items that need context.

---

## Known AI Blind Spots

Documented cases where AI reviewers (Red Team and/or Gemini) missed an issue that a human caught. Reviewers should actively check for these patterns.

| Category | Description | Caught by | Reference |
|----------|-------------|-----------|-----------|
| **Scale/unit incomparability** | Two datasets plotted on shared axes with >10× difference in characteristic scale (e.g. 47 µm vs 13 mm fringes). AI verified code correctness and captions but did not question whether the visual comparison was physically meaningful. | James (Human Visual Review) | FAULT-S3-003, PR #368 |

### Scale Compatibility Check

When reviewing plots that overlay or compare multiple datasets:

1. **Identify the characteristic scale** of each dataset (fringe spacing, peak width, envelope scale)
2. **Compare scales** — if they differ by more than 10×, the overlay is likely misleading
3. **Check ACs** — if an AC specifies "plot X vs Y on same axes", verify the outputs are scale-compatible before accepting the AC as satisfiable
4. **Flag incompatible overlays** as BLOCKING — the fix is usually separate panels at natural scales, with a quantitative metric (e.g. visibility curve) for comparison

---

## References

- [CONTRIBUTING.md — Review Process Details](../../CONTRIBUTING.md#review-process-details)
- [Tiered Review System](../../CONTRIBUTING.md#tiered-review-system)
- [Acceptance Criteria Verification Protocol](../../CONTRIBUTING.md#acceptance-criteria-verification-protocol)
- [Issue #346](https://github.com/JamesPagetButler/QBP/issues/346) — Living issue for workflow refinement
- [Process Violation Log](../process_violation_log.md) — All documented faults
