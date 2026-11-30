#!/usr/bin/env bash
# Selftest for Finding A (QBP#824 review, qbp-architecture seq6352/6356): run.sh's bx() must
# fail closed within its own deadline in batch mode (INNER=1), instead of running the step
# bare with no timeout at all (the gap that let a hung T12 step burn a 10h+ boxrun lease).
#
# Extracts the ACTUAL bx() function body from run.sh verbatim (no separate copy that could
# drift from the real code) and exercises it directly against a deliberately-hanging command.
# Does not touch the main suite file set (tests/, must-fail/, known-limits/), so it adds no
# per-run cost to a normal `run.sh` invocation.
#
#   tools/lean-toolcheck/selftest_bx_timeout.sh
#
# Exit 0 iff: (1) a step that sleeps far longer than TIMEOUT is killed and bx() returns
# non-zero (fail-closed); (2) it returns well before the full sleep duration, within
# TIMEOUT plus the `-k` grace — i.e. the deadline fired, the sleep didn't just finish on its own.
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
RUN_SH="$HERE/run.sh"

BX_SRC="$(sed -n '/^bx() {$/,/^}$/p' "$RUN_SH")"
if [[ -z "$BX_SRC" ]]; then
  echo "selftest_bx_timeout: could not find bx() in $RUN_SH" >&2
  exit 2
fi
if ! grep -q 'TIMEOUT_BIN' <<<"$BX_SRC"; then
  echo "selftest_bx_timeout: bx() does not call \$TIMEOUT_BIN under INNER=1 — Finding A fix missing or renamed" >&2
  exit 2
fi

TIMEOUT_BIN=/usr/bin/timeout
[[ -x "$TIMEOUT_BIN" ]] || { echo "selftest_bx_timeout: $TIMEOUT_BIN missing" >&2; exit 2; }

export INNER=1
export TIMEOUT=2                  # deliberately short: the hang below sleeps 60s
export TIMEOUT_BIN
export MEM_MB=100 RUN_ID=selftest BOXRUN=none   # unused on the INNER=1 path; set for completeness

eval "$BX_SRC"

t0="$(date +%s.%N)"
set +e
bx "selftest-hang" sleep 60
rc=$?
set -e
t1="$(date +%s.%N)"
elapsed="$(awk -v a="$t0" -v b="$t1" 'BEGIN{printf "%.1f", b-a}')"

ok=1
if ((rc == 0)); then
  echo "selftest_bx_timeout: FAIL — bx() returned 0 for a step that should have been killed" >&2
  ok=0
fi
# Must land well under the 60s sleep, and close to TIMEOUT(2s) + the -k grace(10s): 20s is a
# generous upper bound that still clearly distinguishes "the deadline fired" from "it ran to
# completion".
if ! awk -v e="$elapsed" 'BEGIN{exit !(e < 20)}'; then
  echo "selftest_bx_timeout: FAIL — took ${elapsed}s; the per-step deadline did not fire (ran closer to the full 60s sleep)" >&2
  ok=0
fi

if ((ok == 1)); then
  echo "selftest_bx_timeout: PASS — bx() under INNER=1 killed a 60s-hanging step and returned non-zero (rc=$rc) in ${elapsed}s"
  exit 0
fi
exit 1
