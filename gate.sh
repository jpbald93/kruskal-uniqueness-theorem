#!/bin/bash
# gate.sh — battery entry point (layer 1) for Paper K (Kruskal identifiability).
# Thin wrapper; the checks themselves live in checks/:
#   1. `lake build` of the default target must exit 0;
#   2. `lake env lean checks/Axioms.lean` must print, for each REQUIRED root, exactly
#        '<root>' depends on axioms: [propext, Classical.choice, Quot.sound]
#      and nothing else (no error, no other report);
#   3. `lake env lean checks/Walk.lean` (follows ConstantInfo.getUsedConstantsAsSet from each root)
#      must print `sorryAx reachable: false`, `constants using sorryAx directly: 0` and
#      `axiom declarations reachable: #[propext, Classical.choice, Quot.sound]` for each root, no
#      `on trust path: true` line (the superseded `sorry` drafts must all be off the trust path),
#      and `project axiom declarations: 0` (no `axiom` declared anywhere in the Kruskal modules
#      imported by Statements, used or not).
# Final line: `PASS (<n> declarations, standard axioms only)` and exit 0, or `FAIL: <reason>` and
# exit 1.
# Not checked here (by design): the tree still contains `sorry` in superseded drafts that are off
# the trust path, so there is no textual sorry filter; step 3 is the replacement for it.
# Trust boundary: assumes the pinned toolchain / Mathlib / lake config are unmodified, and that no
# project file redefines `#print axioms` (step 3 is an independent second reading of the same
# environment, not a sandbox).
export PATH="$HOME/.elan/bin:$PATH"
cd "$(dirname "$0")" || exit 1
REQUIRED="Kruskal.corollary2 Kruskal.kruskal_identifiability Kruskal.Bridge.triple_eq_sum_rankOne Kruskal.Bridge.triple_eq_sum_rankOne_col Kruskal.Bridge.triple_slice_eq_mul Kruskal.Bridge.triple_slice_eq_mul' Kruskal.Bridge.essentiallyEqual_triple_eq Kruskal.Bridge.essentiallyEqual_refl Kruskal.Bridge.krank_one_iff Kruskal.Bridge.isType_sum_iff Kruskal.Bridge.krank_mono Kruskal.Bridge.krank_mono_needs_le"
STD='[propext, Classical.choice, Quot.sound]'
fail() { echo "FAIL: $*"; exit 1; }

# 1. build
build=$(lake build 2>&1); bst=$?
printf '%s\n' "$build" | tail -1
[ "$bst" -eq 0 ] || { printf '%s\n' "$build" | grep -E 'error' | head -20; fail "build (lake build exit $bst)"; }

# 2. axiom report
ax=$(lake env lean checks/Axioms.lean 2>&1); ast=$?
printf '%s\n' "$ax"
[ "$ast" -eq 0 ] || fail "axiom report (lake env lean checks/Axioms.lean exit $ast)"
printf '%s\n' "$ax" | grep -qE '(^|:)[[:space:]]*error' && fail "Lean reported an error in checks/Axioms.lean"
# Lean wraps long axiom lists; flatten continuation lines before parsing
flat=$(printf '%s\n' "$ax" | awk '/^'"'"'/{if(buf!="")print buf; buf=$0; next} {buf=buf" "$0} END{if(buf!="")print buf}')
reports=$(printf '%s\n' "$flat" | grep -E "depends on axioms|does not depend on any axioms")
n=0
for t in $REQUIRED; do
  te=$(printf '%s' "$t" | sed 's/[.]/\\./g')
  c=$(printf '%s\n' "$reports" | grep -cE "^'$te' (depends on axioms|does not depend)")
  [ "$c" -eq 1 ] || fail "expected one axiom report for $t, found $c"
  line=$(printf '%s\n' "$reports" | grep -E "^'$te' ")
  [ "$line" = "'$t' depends on axioms: $STD" ] || fail "nonstandard axioms for $t: ${line#*: }"
  n=$((n+1))
done
[ "$(printf '%s\n' "$reports" | grep -c .)" -eq "$n" ] || fail "unexpected extra axiom reports"

# 3. sorryAx dependency walk
wk=$(lake env lean checks/Walk.lean 2>&1); wst=$?
printf '%s\n' "$wk" | grep -E '^(root|sorryAx reachable|constants using|axiom declarations|project axiom)'
[ "$wst" -eq 0 ] || fail "walk (lake env lean checks/Walk.lean exit $wst)"
printf '%s\n' "$wk" | grep -qE '(^|:)[[:space:]]*error' && fail "Lean reported an error in checks/Walk.lean"
for t in $REQUIRED; do
  blk=$(printf '%s\n' "$wk" | awk -v r="root: $t" '$0==r{on=1; print; next} /^root: /{on=0} /^sorryAx user:/{on=0} /^project axiom/{on=0} on')
  [ -n "$blk" ] || fail "walk produced no block for $t"
  printf '%s\n' "$blk" | grep -qx 'sorryAx reachable: false' || fail "walk: sorryAx reachable from $t"
  printf '%s\n' "$blk" | grep -qx 'constants using sorryAx directly: 0' || fail "walk: constants on the trust path of $t use sorryAx"
  printf '%s\n' "$blk" | grep -qx 'axiom declarations reachable: #\[propext, Classical.choice, Quot.sound\]' \
    || fail "walk: nonstandard axiom reachable from $t: $(printf '%s\n' "$blk" | grep '^axiom declarations')"
done
printf '%s\n' "$wk" | grep -q 'on trust path: true' && fail "walk: a sorryAx user is on the trust path: $(printf '%s\n' "$wk" | grep 'on trust path: true' | head -3)"
printf '%s\n' "$wk" | grep -qx 'project axiom declarations: 0' || fail "walk: project declares axioms: $(printf '%s\n' "$wk" | grep '^project axiom' | tr '\n' ' ')"
echo "sorryAx users off the trust path: $(printf '%s\n' "$wk" | grep -c 'on trust path: false')"
echo "PASS ($n declarations, standard axioms only)"
