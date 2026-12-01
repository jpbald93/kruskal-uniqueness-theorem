import Kruskal.StageE8LiftData
import Kruskal.Defs

/-!
# Stage EL6 — the block permutation

Permutation bookkeeping for `StageE7.lift_trimmed`: a column correspondence on the tail
(`shiftEmb s r hs`, matched through `e' ∘ «σ̂»`) together with one on the deleted first block
(matched through `τ`, disjoint from `e'`) yields `EssentiallyEqual`.

* `lt_or_mem_range` — Deliverable 0.
* `exists_perm_of_blocks` — Deliverable 1.
* `essentiallyEqual_of_block_columns` — Deliverable 2.

Not imported by `Kruskal.lean`.
-/

noncomputable section

open Matrix BigOperators

namespace Kruskal.StageE8LiftBlocks

open Kruskal

/-! ## Deliverable 0 -/

theorem lt_or_mem_range {r s : ℕ} (hs : s ≤ r) (i : Fin r) :
    (i : ℕ) < s ∨ ∃ j : Fin (r - s), shiftEmb s r hs j = i := by
  by_cases h : (i : ℕ) < s
  · exact Or.inl h
  · right
    have hi : i ∈ ((StageE2.firstBlock s r : Set (Fin r))ᶜ) := by
      simp only [Set.mem_compl_iff, Finset.mem_coe, StageE2.mem_firstBlock]
      exact h
    rw [StageE2.firstBlock_eq_range hs] at hi
    exact hi

/-! ## Deliverable 1 -/

theorem exists_perm_of_blocks {r s : ℕ} (hs : s ≤ r) {e' : Fin (r - s) → Fin r}
    (he' : Function.Injective e') {τ : Fin s → Fin r} (hτ : Function.Injective τ)
    (hdisj : ∀ (i : Fin s) (j : Fin (r - s)), τ i ≠ e' j) :
    ∃ π : Equiv.Perm (Fin r),
      (∀ j : Fin (r - s), π (shiftEmb s r hs j) = e' j) ∧ (∀ i : Fin s, π ⟨i, by omega⟩ = τ i) := by
  let f : Fin r → Fin r := fun i =>
    if h : (i : ℕ) < s then τ ⟨i, h⟩ else e' ⟨(i : ℕ) - s, by omega⟩
  have hf : Function.Injective f := by
    intro a b hab
    simp only [f] at hab
    by_cases ha : (a : ℕ) < s <;> by_cases hb : (b : ℕ) < s
    · rw [dif_pos ha, dif_pos hb] at hab
      have := congrArg Fin.val (hτ hab)
      exact Fin.ext (by simpa using this)
    · rw [dif_pos ha, dif_neg hb] at hab
      exact absurd hab (hdisj _ _)
    · rw [dif_neg ha, dif_pos hb] at hab
      exact absurd hab.symm (hdisj _ _)
    · rw [dif_neg ha, dif_neg hb] at hab
      have := congrArg Fin.val (he' hab)
      simp only at this
      exact Fin.ext (by omega)
  have hbij : Function.Bijective f := Finite.injective_iff_bijective.mp hf
  refine ⟨Equiv.ofBijective f hbij, ?_, ?_⟩
  · intro j
    have hn : ¬ ((shiftEmb s r hs j : Fin r) : ℕ) < s := by
      simp only [shiftEmb]; omega
    simp only [Equiv.ofBijective_apply, f, dif_neg hn]
    congr 1
    apply Fin.ext
    simp only [shiftEmb]
    omega
  · intro i
    have hp : (((⟨i, by omega⟩ : Fin r)) : ℕ) < s := i.isLt
    simp only [Equiv.ofBijective_apply, f, dif_pos hp]

/-! ## Deliverable 2 -/

theorem essentiallyEqual_of_block_columns {κ₁ κ₂ κ₃ r s : ℕ} (hs : s ≤ r)
    {M₁ : Matrix (Fin κ₁) (Fin r) ℂ} {M₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {N₂ : Matrix (Fin κ₂) (Fin r) ℂ} {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {e' : Fin (r - s) → Fin r} (he' : Function.Injective e')
    {τ : Fin s → Fin r} (hτ : Function.Injective τ)
    (hdisj : ∀ (i : Fin s) (j : Fin (r - s)), τ i ≠ e' j)
    («σ̂» : Equiv.Perm (Fin (r - s)))
    (D₁ D₂ D₃ : Fin r → ℂ) (hD₁ : ∀ i, D₁ i ≠ 0) (hD₂ : ∀ i, D₂ i ≠ 0) (hD₃ : ∀ i, D₃ i ≠ 0)
    (hprod : ∀ i, D₁ i * D₂ i * D₃ i = 1)
    (htail₁ : ∀ (j : Fin κ₁) (i : Fin (r - s)),
      N₁ j (e' («σ̂» i)) = M₁ j (shiftEmb s r hs i) * D₁ (shiftEmb s r hs i))
    (htail₂ : ∀ (k : Fin κ₂) (i : Fin (r - s)),
      N₂ k (e' («σ̂» i)) = M₂ k (shiftEmb s r hs i) * D₂ (shiftEmb s r hs i))
    (htail₃ : ∀ (l : Fin κ₃) (i : Fin (r - s)),
      N₃ l (e' («σ̂» i)) = M₃ l (shiftEmb s r hs i) * D₃ (shiftEmb s r hs i))
    (hdel₁ : ∀ (j : Fin κ₁) (i : Fin s), N₁ j (τ i) = M₁ j ⟨i, by omega⟩ * D₁ ⟨i, by omega⟩)
    (hdel₂ : ∀ (k : Fin κ₂) (i : Fin s), N₂ k (τ i) = M₂ k ⟨i, by omega⟩ * D₂ ⟨i, by omega⟩)
    (hdel₃ : ∀ (l : Fin κ₃) (i : Fin s), N₃ l (τ i) = M₃ l ⟨i, by omega⟩ * D₃ ⟨i, by omega⟩) :
    EssentiallyEqual M₁ M₂ M₃ N₁ N₂ N₃ := by
  have he'' : Function.Injective (fun j => e' («σ̂» j)) := he'.comp «σ̂».injective
  have hdisj' : ∀ (i : Fin s) (j : Fin (r - s)), τ i ≠ (fun j => e' («σ̂» j)) j :=
    fun i j => hdisj i («σ̂» j)
  obtain ⟨π, hπt, hπb⟩ := exists_perm_of_blocks hs he'' hτ hdisj'
  -- generic column equation from the two block equations
  have key : ∀ {κ : ℕ} (M N : Matrix (Fin κ) (Fin r) ℂ) (D : Fin r → ℂ),
      (∀ (j : Fin κ) (i : Fin (r - s)),
        N j (e' («σ̂» i)) = M j (shiftEmb s r hs i) * D (shiftEmb s r hs i)) →
      (∀ (j : Fin κ) (i : Fin s), N j (τ i) = M j ⟨i, by omega⟩ * D ⟨i, by omega⟩) →
      ∀ (j : Fin κ) (i : Fin r), N j (π i) = M j i * D i := by
    intro κ M N D ht hb j i
    rcases lt_or_mem_range hs i with h | ⟨i₀, rfl⟩
    · have := hb j ⟨i, h⟩
      have hπ := hπb ⟨i, h⟩
      simp only at hπ this
      rw [hπ]
      exact this
    · rw [hπt i₀]
      exact ht j i₀
  exact ⟨π, D₁, D₂, D₃, hD₁, hD₂, hD₃, hprod, key M₁ N₁ D₁ htail₁ hdel₁,
    key M₂ N₂ D₂ htail₂ hdel₂, key M₃ N₃ D₃ htail₃ hdel₃⟩

end Kruskal.StageE8LiftBlocks
