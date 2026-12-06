#!/usr/bin/env bash
# Selftest for Finding A and Finding C (QBP#824 review, qbp-architecture seq6352/6356 and
# issuecomment-7285708735): run.sh's bx() must fail closed within its own deadline in batch
# mode (INNER=1) — instead of running the step bare with no timeout at all (Finding A: the gap
# that let a hung T12 step burn a 10h+ boxrun lease) — AND must keep the step (grandchildren
# included) in the caller's process group (Finding C: plain `timeout` calls setpgid(0,0) and
# moves the step to a NEW group, invisible to boxrun's group-based RSS cap and thermal guard).
#
# Extracts the ACTUAL bx() function body from run.sh verbatim (no separate copy that could
# drift from the real code) and exercises it directly against deliberately-hanging commands.
# Does not touch the main suite file set (tests/, must-fail/, known-limits/), so it adds no
# per-run cost to a normal `run.sh` invocation.
#
#   tools/lean-toolcheck/selftest_bx_timeout.sh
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
if ! grep -q -- '--foreground' <<<"$BX_SRC"; then
  echo "selftest_bx_timeout: bx() does not pass --foreground — Finding C fix missing or renamed" >&2
  exit 2
fi

TIMEOUT_BIN=/usr/bin/timeout
[[ -x "$TIMEOUT_BIN" ]] || { echo "selftest_bx_timeout: $TIMEOUT_BIN missing" >&2; exit 2; }

export INNER=1
export TIMEOUT=2                  # deliberately short: the hangs below sleep 60s
export TIMEOUT_BIN
export MEM_MB=100 RUN_ID=selftest BOXRUN=none   # unused on the INNER=1 path; set for completeness

eval "$BX_SRC"

overall_ok=1

# ---- Finding A: fail-closed within the deadline --------------------------------------------
echo "=== Finding A: a hung step is killed within its deadline ==="
t0="$(date +%s.%N)"
set +e
bx "selftest-hang" sleep 60
rc=$?
set -e
t1="$(date +%s.%N)"
elapsed="$(awk -v a="$t0" -v b="$t1" 'BEGIN{printf "%.1f", b-a}')"

if ((rc == 0)); then
  echo "selftest_bx_timeout: FAIL (A) — bx() returned 0 for a step that should have been killed" >&2
  overall_ok=0
fi
# Must land well under the 60s sleep, and close to TIMEOUT(2s) + the -k grace(10s): 20s is a
# generous upper bound that still clearly distinguishes "the deadline fired" from "it ran to
# completion".
if ! awk -v e="$elapsed" 'BEGIN{exit !(e < 20)}'; then
  echo "selftest_bx_timeout: FAIL (A) — took ${elapsed}s; the per-step deadline did not fire (ran closer to the full 60s sleep)" >&2
  overall_ok=0
fi
((overall_ok == 1)) && echo "selftest_bx_timeout: PASS (A) — bx() killed a 60s-hanging step and returned non-zero (rc=$rc) in ${elapsed}s"

# ---- Finding C: the step's whole descendant tree stays in the caller's process group -------
# A dedicated setsid group stands in for boxrun's single batch lease (every real bx() step in
# production shares THAT lease's group; here, this setsid group plays the same role). Runs a
# bx() step through the SAME ISO prefix (`unshare --pid --kill-child`) every real step uses, so
# the "killed in time" check exercises the real kill mechanism, not a substitute. The grandchild
# (`sleep 60`, inside ISO's own fresh PID namespace) is identified by walking /proc from the
# HOST side, never by a PID it reports about itself — a namespaced process's own view of its PID
# is NOT the same number the host sees it by, so a self-reported PID checked from outside would
# silently name the wrong (or no) process.
echo "=== Finding C: a bx() step's descendants stay in the lease's process group, and are all killed in time ==="
WORK="$(mktemp -d)"
cleanup() { rm -rf "$WORK"; }
trap cleanup EXIT

PROCTREE_PY='
import sys, os


def ppid_pgrp(pid):
    with open(f"/proc/{pid}/stat") as f:
        raw = f.read()
    rest = raw.rsplit(")", 1)[1].split()
    return int(rest[1]), int(rest[2])


mode, root = sys.argv[1], int(sys.argv[2])
if mode == "pgid":
    try:
        print(ppid_pgrp(root)[1])
    except (OSError, ValueError, IndexError):
        pass
else:
    children = {}
    for p in os.listdir("/proc"):
        if not p.isdigit():
            continue
        try:
            ppid, _ = ppid_pgrp(int(p))
        except (OSError, ValueError, IndexError):
            continue
        children.setdefault(ppid, []).append(int(p))
    seen, frontier = set(), [root]
    while frontier:
        nxt = [c for pid in frontier for c in children.get(pid, []) if c not in seen]
        seen.update(nxt)
        frontier = nxt
    print("\n".join(map(str, sorted(seen))))
'

cat > "$WORK/harness.sh" <<HARNESS_EOF
set -u
$BX_SRC
INNER=1
TIMEOUT=2
TIMEOUT_BIN=$TIMEOUT_BIN
MEM_MB=100 RUN_ID=selftest-c BOXRUN=none
ps -o pgid= -p \$\$ | tr -d ' ' > "$WORK/lease_pgid"
bx "selftest-grandchild" /usr/bin/unshare --user --map-root-user --fork --pid --mount-proc --kill-child -- bash -c 'sleep 60 & wait'
echo \$? > "$WORK/bx_rc"
HARNESS_EOF

setsid bash "$WORK/harness.sh" &
harness_pid=$!

# Let the lease-pgid write + unshare's fork/exec + the backgrounded sleep all start, well inside
# the 2s deadline, then sample the descendant tree from the host side WHILE it's alive — this is
# the race-sensitive part the mutant (plain `timeout`) fails.
sleep 0.6
lease_pgid=""
[[ -s "$WORK/lease_pgid" ]] && lease_pgid="$(cat "$WORK/lease_pgid")"
descendants="$(python3 -I -c "$PROCTREE_PY" descendants "$harness_pid" 2>/dev/null || true)"

bad=""
for pid in $descendants; do
  pg="$(python3 -I -c "$PROCTREE_PY" pgid "$pid" 2>/dev/null || true)"
  if [[ -n "$pg" && "$pg" != "$lease_pgid" ]]; then bad="$pid:$pg"; break; fi
done

t0="$(date +%s.%N)"
wait "$harness_pid" 2>/dev/null || true
t1="$(date +%s.%N)"
elapsed_c="$(awk -v a="$t0" -v b="$t1" 'BEGIN{printf "%.1f", b-a}')"
sleep 1   # grace past the -k kill, before checking who's still alive

if [[ -z "$descendants" || -z "$lease_pgid" ]]; then
  echo "selftest_bx_timeout: FAIL (C) — harness setup problem: no descendants/lease pgid sampled (lease='${lease_pgid:-?}')" >&2
  overall_ok=0
elif [[ -n "$bad" ]]; then
  echo "selftest_bx_timeout: FAIL (C) — descendant pid:pgid ($bad) != lease pgid ($lease_pgid): the step escaped boxrun's process group" >&2
  overall_ok=0
else
  echo "selftest_bx_timeout: PASS (C, containment) — all $(wc -w <<<"$descendants") descendant(s) share the lease pgid ($lease_pgid)"
fi

still_alive=""
for pid in $descendants; do
  kill -0 "$pid" 2>/dev/null && still_alive="$still_alive $pid"
done
if [[ -n "$still_alive" ]]; then
  echo "selftest_bx_timeout: FAIL (C) — still alive after the deadline+grace:$still_alive (bx() took ${elapsed_c}s)" >&2
  overall_ok=0
else
  echo "selftest_bx_timeout: PASS (C, deadline) — every descendant is dead (bx() took ${elapsed_c}s)"
fi

exit $((overall_ok == 1 ? 0 : 1))
