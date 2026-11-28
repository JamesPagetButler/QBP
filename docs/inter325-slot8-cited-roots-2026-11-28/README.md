# inter#325 slot 8 — validated cited-roots re-run

**Status:** the validated (post-confluent-trust#143/#145-merge) root-set re-run for the inter#325 slot 8 bump (`proofs/` v4.30.0 → v4.36.0), per deming's gate list item 4 (live-test seq6199/6220/6246) and cartan's seq6178 ask ("post it as a committed artefact with its sha, I'll review it before qbp-implementor dumps").

## How this was produced

- `cth` built from `confluent-trust` @ `673dec4` (the merge commit for #143, `feat(lean-link): FQ-name resolution for cited theorem names`), the first commit where #143 and #145 are both in.
- Run: `cth cited-roots <QBP-live-inventory> <proofs-corpus-root>` against:
  - Inventory: `archive/cth-inventory/confluent-trust-inventory-v5_3.v0.3.json` (the canonical live file, per `archive/cth-inventory/README.md`).
  - Corpus root: `proofs/` at this worktree's `origin/master` base (`ce0ddce`), matching the before-snapshot in `../lean-bump-v4.36.0-before-snapshot-2026-11-28.md`.
- No validation bypass needed (unlike the provisional pre-#143 scouting run) — this is the real resolver, through its merged CI-gated code path.

## Result

| | Count |
|---|---|
| Total cited names | 1,098 |
| Resolved | 1,020 |
| Unresolved | 78 |
| Ambiguous | 0 |

**Byte-identical to cth-implementor's real-data re-run** (live-test seq6245: "1,020 resolved / 78 unresolved / 0 ambiguous — byte-identical to the pre-fix committed artifact") and to the provisional pre-merge scouting list (sha `79dda239…1035`) this qbp-implementor cross-checked earlier (live-test seq6236) for `FanoSnapshotGen`/`QBP.Oracle.FFI` coverage — that cross-check's conclusion (zero cited roots in either unaudited module) is unchanged by this validated run; neither module name nor either of its three declarations appears in this report's Unresolved or Resolved tables.

## Files

- [`cited-roots-report.md`](cited-roots-report.md) — the full `cth cited-roots` markdown output (1,020 resolved rows with their anchor/proof_file/cited-name/resolved-FQ-name, 78 unresolved rows).
- [`root-set-deduped.txt`](root-set-deduped.txt) — the **de-duplicated** set of resolved FQ names (665 unique names; the 1,020 resolved rows include repeat citations of the same name by different anchors, and short-name/FQ-name citation pairs that both resolve to one FQ name). **This is the slot-8 before-dump root set** per deming's seq6178/6180 framing ("the 1,020 resolved FQ names (de-duplicated)").

## The 78 unresolved names

Unchanged in shape from the provisional list: these are QBP#848 AC4's real citation-mismatch findings (anchors citing Lean names absent from their own declared `proof_file`), excluded from the before-dump root set and "unverified for formal use" until QBP#848 is fixed (deming/cartan ruling, live-test seq6180/6184/6199). Not re-litigated here — see `cited-roots-report.md`'s Unresolved table for the current exact rows.

## Change history

| Date | Author | Change |
|---|---|---|
| 2026-11-28 | qbp-implementor | v1.0 — validated post-#143/#145-merge cited-roots re-run for inter#325 slot 8 |
