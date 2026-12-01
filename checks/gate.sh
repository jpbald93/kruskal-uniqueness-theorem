#!/usr/bin/env bash
set -uo pipefail
cd "$(dirname "$0")/.."
lake build > /tmp/kruskal_build.log 2>&1 || { echo "BUILD FAIL"; tail -40 /tmp/kruskal_build.log; exit 1; }
tail -2 /tmp/kruskal_build.log
n=$(grep -rn "sorry" Kruskal --include="*.lean" | grep -v "^.*--" | wc -l); echo "sorry lines: $n"
lake env lean checks/Axioms.lean 2>&1 | tee /tmp/kruskal_ax.log | tail -10
if grep -q "sorryAx" /tmp/kruskal_ax.log; then echo "AXIOM FAIL: sorryAx"; exit 1; fi
echo DONE
