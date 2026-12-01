import Kruskal.Statements
import Kruskal.Bridge
/-!
# `sorryAx` dependency walk (Stage O walker, kept in the tree for `gate.sh`)

From each root, follow `ConstantInfo.getUsedConstantsAsSet` (types and values) to the full set of
reachable constants. For each root it prints
* `sorryAx reachable: <bool>`, and the number of reachable constants that use `sorryAx` directly;
* every reachable `axiom` declaration;
then it lists every `Kruskal.*` constant in the environment that uses `sorryAx` directly (superseded
drafts) and whether it is on the trust path of either root.

`gate.sh` requires `sorryAx reachable: false` and
`axiom declarations reachable: #[propext, Classical.choice, Quot.sound]` for both roots, and no
`on trust path: true` line.
-/
open Lean Elab Command

namespace KruskalWalk

partial def reach (env : Environment) (root : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack := [root]
  while !stack.isEmpty do
    let n := stack.head!
    stack := stack.tail!
    if seen.contains n then continue
    seen := seen.insert n
    if let some ci := env.find? n then
      for m in ci.getUsedConstantsAsSet.toList do
        if !seen.contains m then stack := m :: stack
  return seen

def walk (root : Name) : CommandElabM Unit := do
  let env ← getEnv
  if (env.find? root).isNone then
    IO.println s!"root: {root} NOT FOUND"
    return
  let s := reach env root
  IO.println s!"root: {root}"
  IO.println s!"reachable constants: {s.size}"
  let mut nDirect := 0
  for n in s.toList do
    if let some ci := env.find? n then
      if n != ``sorryAx && ci.getUsedConstantsAsSet.contains ``sorryAx then
        IO.println s!"DIRECT sorryAx: {n}"
        nDirect := nDirect + 1
  IO.println s!"constants using sorryAx directly: {nDirect}"
  IO.println s!"sorryAx reachable: {s.contains ``sorryAx}"
  let mut axs : Array Name := #[]
  for n in s.toList do
    if let some (.axiomInfo _) := env.find? n then axs := axs.push n
  IO.println s!"axiom declarations reachable: {axs.qsort Name.lt}"
  IO.println s!"StageE8LiftAssemble.deleted_block_match reachable: {s.contains `Kruskal.StageE8LiftAssemble.deleted_block_match}"
  IO.println s!"StageE8LiftAssemble.lift_trimmed_assembled reachable: {s.contains `Kruskal.StageE8LiftAssemble.lift_trimmed_assembled}"
  IO.println s!"StageE7.lift_trimmed reachable: {s.contains `Kruskal.StageE7.lift_trimmed}"
  IO.println s!"StageE8Final.kruskal_general reachable: {s.contains `Kruskal.StageE8Final.kruskal_general}"
  IO.println s!"StageE8Close.kruskal_general reachable: {s.contains `Kruskal.StageE8Close.kruskal_general}"
  IO.println s!"StageE8Seed.deleted_block_match_closed reachable: {s.contains `Kruskal.StageE8Seed.deleted_block_match_closed}"

elab "#kruskalWalk" : command => do
  walk ``Kruskal.kruskal_identifiability
  walk ``Kruskal.corollary2
  walk ``Kruskal.Bridge.triple_eq_sum_rankOne
  walk ``Kruskal.Bridge.triple_eq_sum_rankOne_col
  walk ``Kruskal.Bridge.triple_slice_eq_mul
  walk ``Kruskal.Bridge.triple_slice_eq_mul'
  walk ``Kruskal.Bridge.essentiallyEqual_triple_eq
  walk ``Kruskal.Bridge.essentiallyEqual_refl
  walk ``Kruskal.Bridge.krank_one_iff
  walk ``Kruskal.Bridge.isType_sum_iff
  walk ``Kruskal.Bridge.krank_mono
  walk ``Kruskal.Bridge.krank_mono_needs_le

elab "#kruskalSorryInventory" : command => do
  let env ← getEnv
  let s₁ := reach env ``Kruskal.kruskal_identifiability
  let s₂ := reach env ``Kruskal.corollary2
  let mut out : Array String := #[]
  for (n, ci) in env.constants.toList do
    if n != ``sorryAx && (`Kruskal).isPrefixOf n && ci.getUsedConstantsAsSet.contains ``sorryAx then
      out := out.push s!"{n}  on trust path: {s₁.contains n || s₂.contains n}"
  for l in out.qsort (· < ·) do IO.println s!"sorryAx user: {l}"

/-- Every `axiom` declared by the project itself (any module under `Kruskal`, or this file),
whether or not it is reachable from a root. -/
elab "#kruskalProjectAxioms" : command => do
  let env ← getEnv
  let mut out : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if let .axiomInfo _ := ci then
      match env.getModuleIdxFor? n with
      | some idx =>
        let m := env.header.moduleNames[idx]!
        if (`Kruskal).isPrefixOf m then out := out.push n
      | none => out := out.push n
  IO.println s!"project axiom declarations: {out.size}"
  for n in out.qsort Name.lt do IO.println s!"project axiom: {n}"

end KruskalWalk

#kruskalWalk
#kruskalSorryInventory
#kruskalProjectAxioms
