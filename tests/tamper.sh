#!/bin/bash
# tests/tamper.sh — layer 2: six planted defects, each of which must be REJECTED.
#
# Every defect is planted in a fresh scratch copy of the repository under $TMPDIR (default /tmp):
# Kruskal/, Kruskal.lean, checks/, gate.sh and the lake files are copied, .lake/packages is
# symlinked and .lake/build is copied (lake re-checks the oleans by hash, so only the planted
# module and its dependents are re-elaborated). The real tree is never written; its sha256 is
# taken before and after and must be identical.
#
#  1 hsum      delete `hsum : a₁ + a₂ + a₃ ≤ r - 2` from `kruskal_identifiability` (and pass
#              `(by omega)` where the proof used it)       -> `lake env lean Kruskal/Statements.lean`
#              must report an error inside `kruskal_identifiability`.
#  2 krank     `(hK₂ : KRank M₂ 2)` -> `KRank M₂ 3` in `StageE8Pin.slice_eq_of_off_diagonal`
#                                                          -> `lake env lean Kruskal/StageE8Pin.lean`
#              must report an error inside the dependent lemma `last_column_proportional`.
#  3 sorry     in `StageE8Close`, replace `StageE8Seed.deleted_block_match_closed` (the call) by
#              `sorry` at the same type: the copy must still BUILD, and gate.sh must FAIL at the
#              axiom gate (`FAIL: nonstandard axioms for Kruskal.kruskal_identifiability`).
#  4 axiom     (a) a spurious `axiom` used to prove `kruskal_identifiability` -> gate.sh must FAIL
#              with `FAIL: nonstandard axioms for Kruskal.kruskal_identifiability`;
#              (b) a spurious `axiom` that nothing uses -> gate.sh must FAIL with
#              `FAIL: walk: project declares axioms`. Both (a) and (b) must be rejected.
#  5 weaken    conclusion `EssentiallyEqual M₁ M₂ M₃ N₁ N₂ N₃` -> `True` in both theorems of
#              Statements.lean, proofs unchanged          -> `lake env lean Kruskal/Statements.lean`
#              must report an error inside each of `corollary2` and `kruskal_identifiability`.
#  6 prod      `d₁ i * d₂ i * d₃ i = 1` -> `= 2` in `StageE8Pin.diag_eq_of_off_diagonal`
#                                                          -> `lake env lean Kruskal/StageE8Pin.lean`
#              must report an error inside the downstream lemma `slice_eq_of_off_diagonal`.
# A control runs first: an unmodified copy must pass gate.sh and both files must elaborate with no
# error; otherwise nothing below means anything and the script stops (exit 2).
#
# Output: one line per defect, `ok    <tag> rejected — REJECTED k/6 ...` or
# `NOT OK <tag> — SURVIVED k ...` (the `ok … rejected` prefix is what ~/leancheck/verdict.py
# counts), the tree sha256 before/after, and a final `TAMPER PASS — ALL TAMPERING TESTS REJECTED
# (6/6)` only if all six are rejected and the tree is unchanged. Exit 0 iff TAMPER PASS.
set -u
export PATH="$HOME/.elan/bin:$PATH"
SRC="$(cd "$(dirname "$0")/.." && pwd)"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/kruskal_tamper_XXXX")"
PK="$(cd "$SRC/.lake/packages" && pwd -P)"
TO=900

treesha() { (cd "$SRC" && find Kruskal checks tests Kruskal.lean gate.sh lakefile.toml lake-manifest.json lean-toolchain \
               -type f -print0 | LC_ALL=C sort -z | xargs -0 sha256sum | sha256sum | cut -c1-64); }
buildsha() { (cd "$SRC" && find .lake/build -type f -print0 | LC_ALL=C sort -z | xargs -0 sha256sum | sha256sum | cut -c1-64); }
T0="$(treesha)"; B0="$(buildsha)"
echo "tree sha256 before: $T0 (sources)  $B0 (.lake/build)"

mk() {  # fresh scratch copy
  local d="$WORK/$1"; mkdir -p "$d/.lake"
  cp -r "$SRC/Kruskal" "$SRC/Kruskal.lean" "$SRC/checks" "$SRC/gate.sh" \
        "$SRC/lakefile.toml" "$SRC/lake-manifest.json" "$SRC/lean-toolchain" "$d/"
  ln -s "$PK" "$d/.lake/packages"
  cp -a "$SRC/.lake/build" "$d/.lake/build"
}

# replace exactly COUNT occurrences of A by B in FILE; fail if the count differs
subst() {
  python3 - "$@" <<'PY'
import sys, pathlib
f, a, b, n = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4])
p = pathlib.Path(f); s = p.read_text()
if s.count(a) != n:
    print("plant: expected %d occurrence(s) of %r in %s, found %d" % (n, a, f, s.count(a))); sys.exit(1)
p.write_text(s.replace(a, b))
PY
}

# insert TEXT before the line equal to MARKER (must occur exactly once)
insert_before() {
  python3 - "$@" <<'PY'
import sys, pathlib
f, marker, text = sys.argv[1], sys.argv[2], sys.argv[3]
p = pathlib.Path(f); L = p.read_text().split('\n')
idx = [i for i, l in enumerate(L) if l == marker]
if len(idx) != 1:
    print("plant: marker %r found %d times in %s" % (marker, len(idx), f)); sys.exit(1)
L[idx[0]:idx[0]] = text.split('\n')
p.write_text('\n'.join(L))
PY
}

# 1-based line range [a,b] of the declaration `theorem NAME` in FILE (up to the next top-level command)
range_of() {
  python3 - "$@" <<'PY'
import sys, re
f, name = sys.argv[1], sys.argv[2]
L = open(f, encoding='utf-8').read().split('\n')
st = [i for i, l in enumerate(L) if re.match(r'^theorem\s+' + re.escape(name) + r'(\s|$)', l)]
if len(st) != 1: print("0 0"); sys.exit(0)
a = st[0]; b = len(L) - 1
for j in range(a + 1, len(L)):
    if re.match(r'^(theorem|lemma|def|noncomputable|end|/--|#|axiom|namespace|section)\b', L[j]):
        b = j - 1; break
print(a + 1, b + 1)
PY
}

# lean FILE in copy D; succeed iff there is an error whose line lies in the range of each NAME
lean_rejects_in() {
  local d="$1" f="$2"; shift 2
  local out rc ok=0
  out="$(cd "$d" && timeout "$TO" lake env lean "$f" 2>&1)"; rc=$?
  printf '%s\n' "$out" > "$d/lean_$(basename "$f").log"
  [ "$rc" -ne 0 ] || { WHY="lean exit 0 (no error)"; return 1; }
  [ "$rc" -ne 124 ] || { WHY="lean timed out"; return 1; }
  local lines; lines="$(printf '%s\n' "$out" | grep -oE "^${f//\//\\/}:[0-9]+:[0-9]+: error" | cut -d: -f2 | sort -n | uniq)"
  WHY=""
  for nm in "$@"; do
    read -r a b < <(range_of "$d/$f" "$nm")
    [ "$a" -gt 0 ] || { WHY="cannot locate $nm"; return 1; }
    local hit=""
    for l in $lines; do [ "$l" -ge "$a" ] && [ "$l" -le "$b" ] && { hit="$l"; break; }; done
    [ -n "$hit" ] || { WHY="no error inside $nm (lines $a-$b); error lines: $(echo $lines)"; ok=1; continue; }
    WHY="${WHY}${WHY:+; }error in $nm at $f:$hit"
  done
  return $ok
}

# run gate.sh in copy D; succeed iff exit != 0, no PASS line, and the last FAIL line starts with WANT
gate_rejects() {
  local d="$1" want="$2" st got
  (cd "$d" && timeout 3600 bash gate.sh > gate.log 2>&1); st=$?
  got="$(grep -E '^(PASS|FAIL)' "$d/gate.log" | tail -1)"
  WHY="gate exit $st: $got"
  [ "$st" -ne 0 ] && [[ "$got" == "$want"* ]] && ! grep -q '^PASS' "$d/gate.log"
}

# ---------------- control ----------------
mk control
cst=0
(cd "$WORK/control" && timeout 3600 bash gate.sh > gate.log 2>&1) || cst=1
grep -qE '^PASS \([0-9]+ declarations, standard axioms only\)$' "$WORK/control/gate.log" || cst=1
for f in Kruskal/Statements.lean Kruskal/StageE8Pin.lean; do
  o="$(cd "$WORK/control" && timeout "$TO" lake env lean "$f" 2>&1)" || cst=1
  printf '%s\n' "$o" | grep -qE ': error' && cst=1
done
if [ "$cst" -ne 0 ]; then
  echo "CONTROL FAILED: the unmodified copy does not pass (see $WORK/control/gate.log); no test is meaningful"
  exit 2
fi
echo "control: unmodified copy passes gate.sh; Statements.lean and StageE8Pin.lean elaborate cleanly"
rm -rf "$WORK/control"

# ---------------- the six defects ----------------
pass=0; k=0
report() {  # report RESULT TAG DESC
  k=$((k+1))
  if [ "$1" -eq 0 ]; then pass=$((pass+1)); printf 'ok    %-7s rejected — REJECTED %d/6 %s: %s\n' "$2" "$k" "$3" "$WHY"
  else printf 'NOT OK %-7s — SURVIVED %d %s: %s (scratch kept: %s)\n' "$2" "$k" "$3" "$WHY" "$WORK"; KEEP=1; fi
}
KEEP=0

# 1 — delete hsum from kruskal_identifiability
d="$WORK/t1"; mk t1; r=1; WHY="could not plant"
subst "$d/Kruskal/Statements.lean" \
  "(h : IsType M₁ M₂ M₃ a₁ a₂ a₃) (hsum : a₁ + a₂ + a₃ ≤ r - 2)" "(h : IsType M₁ M₂ M₃ a₁ a₂ a₃)" 1 >/dev/null \
&& subst "$d/Kruskal/Statements.lean" "N₁ N₂ N₃ h hsum heq" "N₁ N₂ N₃ h (by omega) heq" 1 >/dev/null \
&& { lean_rejects_in "$d" Kruskal/Statements.lean kruskal_identifiability; r=$?; }
report $r hsum "hsum deleted from kruskal_identifiability"
[ "$KEEP" -eq 1 ] || rm -rf "$d"

# 2 — KRank M₂ 2 -> 3 in StageE8Pin.slice_eq_of_off_diagonal; dependent lemma must break
d="$WORK/t2"; mk t2; r=1; WHY="could not plant"
python3 - "$d/Kruskal/StageE8Pin.lean" <<'PY' && { lean_rejects_in "$d" Kruskal/StageE8Pin.lean last_column_proportional; r=$?; }
import sys, re, pathlib
p = pathlib.Path(sys.argv[1]); L = p.read_text().split('\n')
st = [i for i, l in enumerate(L) if l.startswith('theorem slice_eq_of_off_diagonal')]
assert len(st) == 1
for j in range(st[0], len(L)):
    if '(hK₂ : KRank M₂ 2)' in L[j]:
        L[j] = L[j].replace('(hK₂ : KRank M₂ 2)', '(hK₂ : KRank M₂ 3)', 1); break
    if L[j].endswith(':= by'): sys.exit(1)
else: sys.exit(1)
p.write_text('\n'.join(L))
PY
report $r krank "KRank M₂ 2 -> 3 in StageE8Pin.slice_eq_of_off_diagonal"
[ "$KEEP" -eq 1 ] || rm -rf "$d"

# 3 — deleted_block_match_closed call -> sorry in StageE8Close; must compile, gate must fail
d="$WORK/t3"; mk t3; r=1; WHY="could not plant"
if subst "$d/Kruskal/StageE8Close.lean" \
     "    StageE8Seed.deleted_block_match_closed hs hT hsum heq ih" \
     "    (sorry : type_of% @StageE8Seed.deleted_block_match_closed) hs hT hsum heq ih" 1 >/dev/null; then
  gate_rejects "$d" "FAIL: nonstandard axioms for Kruskal.kruskal_identifiability"; r=$?
  if [ "$r" -eq 0 ] && ! grep -q '^Build completed successfully' "$d/gate.log"; then
    r=1; WHY="$WHY (but the planted copy did not build — expected it to compile)"
  else WHY="builds; $WHY"; fi
fi
report $r sorry "StageE8Close: deleted_block_match_closed call -> sorry"
[ "$KEEP" -eq 1 ] || rm -rf "$d"

# 4 — spurious axiom: (a) used on the trust path, (b) declared but unused
d="$WORK/t4a"; mk t4a; ra=1; WHY="could not plant (a)"
insert_before "$d/Kruskal/Statements.lean" "end Kruskal" "" >/dev/null \
&& subst "$d/Kruskal/Statements.lean" \
     "  StageE8Close.kruskal_general hr M₁ M₂ M₃ N₁ N₂ N₃ h hsum heq" \
     "  tamper_spurious.elim" 1 >/dev/null \
&& insert_before "$d/Kruskal/Statements.lean" "/-- **Kruskal's theorem** (Rhodes, Theorem 3). \`(M₁,M₂,M₃)\` of type" \
     "axiom tamper_spurious : False" >/dev/null \
&& { gate_rejects "$d" "FAIL: nonstandard axioms for Kruskal.kruskal_identifiability"; ra=$?; }
WA="$WHY"
d2="$WORK/t4b"; mk t4b; rb=1; WHY="could not plant (b)"
insert_before "$d2/Kruskal/Statements.lean" "end Kruskal" "axiom tamper_unused_spurious : (1 : ℕ) = 2" >/dev/null \
&& { gate_rejects "$d2" "FAIL: walk: project declares axioms"; rb=$?; }
WHY="(a) used: $WA | (b) unused: $WHY"; r=$(( ra || rb ))
report $r axiom "spurious axiom, (a) used and (b) unused"
[ "$KEEP" -eq 1 ] || rm -rf "$d" "$d2"

# 5 — weaken the conclusion of both headline theorems to True
d="$WORK/t5"; mk t5; r=1; WHY="could not plant"
subst "$d/Kruskal/Statements.lean" "    EssentiallyEqual M₁ M₂ M₃ N₁ N₂ N₃ :=" "    True :=" 2 >/dev/null \
&& { lean_rejects_in "$d" Kruskal/Statements.lean corollary2 kruskal_identifiability; r=$?; }
report $r weaken "Statements.lean conclusions EssentiallyEqual -> True"
[ "$KEEP" -eq 1 ] || rm -rf "$d"

# 6 — d₁ d₂ d₃ = 1 -> = 2 in StageE8Pin.diag_eq_of_off_diagonal; downstream lemma must break
d="$WORK/t6"; mk t6; r=1; WHY="could not plant"
python3 - "$d/Kruskal/StageE8Pin.lean" <<'PY' && { lean_rejects_in "$d" Kruskal/StageE8Pin.lean slice_eq_of_off_diagonal; r=$?; }
import sys, pathlib
p = pathlib.Path(sys.argv[1]); L = p.read_text().split('\n')
st = [i for i, l in enumerate(L) if l.startswith('theorem diag_eq_of_off_diagonal')]
assert len(st) == 1
a = '(hprod : ∀ i, i ≠ j → d₁ i * d₂ i * d₃ i = 1)'
for j in range(st[0], len(L)):
    if a in L[j]:
        L[j] = L[j].replace(a, a[:-2] + '2)', 1); break
    if L[j].endswith(':= by'): sys.exit(1)
else: sys.exit(1)
p.write_text('\n'.join(L))
PY
report $r prod "d₁ d₂ d₃ = 1 -> = 2 in StageE8Pin.diag_eq_of_off_diagonal"
[ "$KEEP" -eq 1 ] || rm -rf "$d"

# ---------------- verdict ----------------
T1="$(treesha)"; B1="$(buildsha)"
echo "tree sha256 after:  $T1 (sources)  $B1 (.lake/build)"
same=1; [ "$T0" = "$T1" ] && [ "$B0" = "$B1" ] || same=0
[ "$same" -eq 1 ] && echo "tree byte-identical before/after: yes" || echo "tree byte-identical before/after: NO — the real tree was modified"
[ "$KEEP" -eq 1 ] || rm -rf "$WORK"
if [ "$pass" -eq 6 ] && [ "$same" -eq 1 ]; then
  echo "TAMPER PASS — ALL TAMPERING TESTS REJECTED (6/6)"; exit 0
fi
echo "TAMPER FAIL — $pass/6 rejected"; exit 1
