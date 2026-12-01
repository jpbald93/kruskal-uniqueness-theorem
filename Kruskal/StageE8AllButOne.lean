import Kruskal.StageE8Singleton
import Kruskal.StageE7Induction
import Kruskal.StageE8LiftData

/-!
# Stage EL8 — "all but one column matched"

The singleton step (`StageE8Singleton.singleton_mode2_reduction`) fed through the induction
hypothesis `StageE7.Gen (r - 1)` and unfolded by `StageE8LiftData.tail_match`.

Correction to the brief (see `REPORT_STAGE_EL8_JOHN.md`): the brief's statement is ill-typed —
it applies `mulRow P₂` (`P₂ : Matrix (Fin κ₂) (Fin κ₂)`) to `compCols ρ N₁ : Matrix (Fin κ₁) _`.
In the mode-2 singleton step the projection acts on factor 2, so `mulRow P₂` sits on the
mode-2 clause and the mode-1 / mode-3 clauses are the plain relabelled matrices. The trimmed
type fed to `ih` is `(a₁ - 1, a₂, a₃ - 1)`.

`tail_match` is stated with the projection on factor 1; it is applied to the 1↔2 swapped
`EssentiallyEqual` (a definitional repackaging).

Not imported by `Kruskal.lean`.
-/

noncomputable section

open Matrix BigOperators

namespace Kruskal.StageE8AllButOne

open Kruskal

/-- Swap factors 1 and 2 in `EssentiallyEqual`. -/
theorem essentiallyEqual_swap12 {κ₁ κ₂ κ₃ r : ℕ}
    {M₁ : Matrix (Fin κ₁) (Fin r) ℂ} {M₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {N₂ : Matrix (Fin κ₂) (Fin r) ℂ} {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (h : EssentiallyEqual M₁ M₂ M₃ N₁ N₂ N₃) : EssentiallyEqual M₂ M₁ M₃ N₂ N₁ N₃ := by
  obtain ⟨σ, D₁, D₂, D₃, h1, h2, h3, hp, hN₁, hN₂, hN₃⟩ := h
  exact ⟨σ, D₂, D₁, D₃, h2, h1, h3, fun i => by rw [← hp i]; ring, hN₂, hN₁, hN₃⟩

/-- The singleton step, carried through the induction hypothesis: with the projection that kills
column `j` of `M₂` (acting on factor 2), the two triples match on every column of the
`(r-1)`-instance — i.e. on all columns but that one. (Corrected: `mulRow P₂` on the mode-2
clause.) -/
theorem all_but_one_match {κ₁ κ₂ κ₃ r a₁ a₂ a₃ : ℕ}
    {M₁ : Matrix (Fin κ₁) (Fin r) ℂ} {M₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {N₂ : Matrix (Fin κ₂) (Fin r) ℂ} {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (ih : ∀ r' < r, StageE7.Gen r')
    (hT : IsType M₁ M₂ M₃ a₁ a₂ a₃) (hsum : a₁ + a₂ + a₃ = r - 2) (_h1 : 1 ≤ a₂)
    (heq : Kruskal.triple M₁ M₂ M₃ = Kruskal.triple N₁ N₂ N₃)
    (j : Fin r) (σ : Equiv.Perm (Fin r)) (ha : 1 ≤ r - a₂ - 2)
    (hspan : Submodule.span ℂ ({M₂.col j} : Set (Fin κ₂ → ℂ))
      = Submodule.span ℂ ({N₂.col (σ j)} : Set (Fin κ₂ → ℂ))) :
    ∃ (ρ : Equiv.Perm (Fin r)) (P₂ : Matrix (Fin κ₂) (Fin κ₂) ℂ) (e' : Fin (r - 1) → Fin r)
      («σ̂» : Equiv.Perm (Fin (r - 1))) (D₁ D₂ D₃ : Fin (r - 1) → ℂ),
      Function.Injective e' ∧
      (∀ v : Fin κ₂ → ℂ, P₂ *ᵥ v = 0 ↔ v ∈ Submodule.span ℂ
        ((Kruskal.compCols ρ M₂).col '' (StageE2.firstBlock 1 r : Set (Fin r)))) ∧
      (∀ i, D₁ i ≠ 0) ∧ (∀ i, D₂ i ≠ 0) ∧ (∀ i, D₃ i ≠ 0) ∧
      (∀ i, D₁ i * D₂ i * D₃ i = 1) ∧
      (∀ (jj : Fin κ₁) (i : Fin (r - 1)),
        (Kruskal.compCols ρ N₁) jj (e' («σ̂» i))
          = (Kruskal.compCols ρ M₁) jj (shiftEmb 1 r (by omega) i) * D₁ i) ∧
      (∀ (k : Fin κ₂) (i : Fin (r - 1)),
        (Kruskal.mulRow P₂ (Kruskal.compCols ρ N₂)) k (e' («σ̂» i))
          = (Kruskal.mulRow P₂ (Kruskal.compCols ρ M₂)) k (shiftEmb 1 r (by omega) i) * D₂ i) ∧
      (∀ (l : Fin κ₃) (i : Fin (r - 1)),
        (Kruskal.compCols ρ N₃) l (e' («σ̂» i))
          = (Kruskal.compCols ρ M₃) l (shiftEmb 1 r (by omega) i) * D₃ i) := by
  obtain ⟨hs, ρ, P₂, e', he', hker, _hNY, hT', heq', hB⟩ :=
    StageE8Singleton.singleton_mode2_reduction hT hsum.le heq j σ ha hspan
  have hE := ih (r - 1) (by omega) κ₁ κ₂ κ₃ (a₁ - 1) a₂ (a₃ - 1) _ _ _ _ _ _
    (by omega) hB hT' heq'
  obtain ⟨σh, D₂, D₁, D₃, h2, h1, h3, hp, hN₂, hN₁, hN₃⟩ :=
    StageE8LiftData.tail_match (s := 1) hs e' (essentiallyEqual_swap12 hE)
  exact ⟨ρ, P₂, e', σh, D₁, D₂, D₃, he', hker, h1, h2, h3, fun i => by rw [← hp i]; ring,
    hN₁, hN₂, hN₃⟩

end Kruskal.StageE8AllButOne
