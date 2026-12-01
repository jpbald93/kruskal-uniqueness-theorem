import Kruskal.TripleMul
import Kruskal.Reduction

/-!
# Stage E2 — relabel so that the index set `J` is the first block

Rhodes: "the columns of `Mᵢ, Nᵢ` have been reordered so that `σ = id` and `J = [s]`".
We supply the column permutation and the invariance facts that come with it.

Deviations from the brief (both brief statements are false as written; counterexamples
are proved below as `not_firstBlock_eq_range_general` / `not_span_compCols_image_general`):

* `firstBlock_eq_range`: `Set.range (shiftEmb s r hs) = {i | s ≤ i}` is the *complement* of the
  first block. Landed form: `(firstBlock s r : Set (Fin r))ᶜ = Set.range (shiftEmb s r hs)`.
* `span_compCols_image`: `(compCols ρ M).col i = M.col (ρ i)`, so the image of `J.image ρ` is
  `M.col '' ρ (ρ J)`, not `M.col '' J`. The relabelled matrix in which `J` becomes `J.image ρ`
  is `compCols ρ.symm M` (column `ρ j` of it is column `j` of `M`). Landed form uses
  `compCols ρ.symm M`; the companion `span_compCols_image_symm` has `compCols ρ M` with
  `J.image ρ.symm`.
-/

noncomputable section

open Matrix BigOperators

namespace Kruskal.StageE2

open Kruskal

/-! ## Deliverable 1 — the first block `{0, …, s-1}` -/

def firstBlock (s r : ℕ) : Finset (Fin r) := Finset.univ.filter fun i => (i : ℕ) < s

theorem mem_firstBlock {s r : ℕ} {i : Fin r} : i ∈ firstBlock s r ↔ (i : ℕ) < s := by
  simp [firstBlock]

theorem card_firstBlock {s r : ℕ} (hs : s ≤ r) : (firstBlock s r).card = s := by
  have h := @Fin.card_filter_val_lt r s
  unfold firstBlock
  rw [h]; omega

/-- The shifted embedding `i ↦ s + i` enumerates the complement of the first block. -/
theorem firstBlock_eq_range {s r : ℕ} (hs : s ≤ r) :
    (firstBlock s r : Set (Fin r))ᶜ = Set.range (shiftEmb s r hs) := by
  ext i
  simp only [firstBlock, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_compl_iff,
    Set.mem_ofPred_eq, Set.mem_range, shiftEmb, not_lt]
  constructor
  · intro h
    exact ⟨⟨i - s, by omega⟩, Fin.ext (by simp; omega)⟩
  · rintro ⟨x, rfl⟩
    simp

/-- The brief's literal statement of `firstBlock_eq_range` is false (`s = 0`, `r = 1`). -/
theorem not_firstBlock_eq_range_general :
    ¬ ((firstBlock 0 1 : Set (Fin 1)) = Set.range (shiftEmb 0 1 (by omega))) := by
  intro h
  have : (0 : Fin 1) ∈ Set.range (shiftEmb 0 1 (by omega)) := ⟨0, rfl⟩
  rw [← h] at this
  simp [firstBlock] at this

/-! ## Deliverable 2 — the permutation -/

theorem exists_perm_image_eq_firstBlock {r : ℕ} (J : Finset (Fin r)) (s : ℕ) (hc : J.card = s) :
    ∃ ρ : Equiv.Perm (Fin r), J.image ρ = firstBlock s r ∧ ∀ j : Fin r, (j ∈ J ↔ (ρ j : ℕ) < s) := by
  classical
  have hcomp : (Finset.univ \ J).card = r - s := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hc]
  have hsr : s ≤ r := by
    rw [← hc]; simpa using Finset.card_le_univ J
  let f : Fin r → Fin r := fun i =>
    if h : i ∈ J then ⟨(J.equivFin ⟨i, h⟩ : ℕ), by have := (J.equivFin ⟨i, h⟩).2; omega⟩
    else ⟨s + ((Finset.univ \ J).equivFin ⟨i, by simp [h]⟩ : ℕ),
      by have := ((Finset.univ \ J).equivFin ⟨i, by simp [h]⟩).2; omega⟩
  have hf : ∀ j, (j ∈ J ↔ (f j : ℕ) < s) := by
    intro j
    by_cases hj : j ∈ J
    · simp only [f, hj, dif_pos, true_iff]
      have := (J.equivFin ⟨j, hj⟩).2; omega
    · simp only [f, hj, dif_neg, not_false_eq_true, false_iff]
      omega
  have hinj : Function.Injective f := by
    intro a b hab
    have hab' := congrArg Fin.val hab
    by_cases ha : a ∈ J <;> by_cases hb : b ∈ J
    · simp only [f, ha, hb, dif_pos] at hab'
      have := J.equivFin.injective (Fin.ext hab')
      exact congrArg Subtype.val this
    · have h1 := (hf a).1 ha
      have h2 := mt (hf b).2 hb
      omega
    · have h1 := (hf b).1 hb
      have h2 := mt (hf a).2 ha
      omega
    · simp only [f, ha, hb, dif_neg, not_false_eq_true] at hab'
      have := (Finset.univ \ J).equivFin.injective
        (a₁ := ⟨a, by simp [ha]⟩) (a₂ := ⟨b, by simp [hb]⟩) (Fin.ext (by omega))
      exact congrArg Subtype.val this
  let ρ : Equiv.Perm (Fin r) :=
    Equiv.ofBijective f ⟨hinj, Finite.injective_iff_surjective.1 hinj⟩
  have hρ : ∀ j, (j ∈ J ↔ (ρ j : ℕ) < s) := hf
  refine ⟨ρ, ?_, hρ⟩
  apply Finset.eq_of_subset_of_card_le
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hi
    simpa [firstBlock] using (hρ j).1 hj
  · rw [Finset.card_image_of_injective _ ρ.injective, hc, card_firstBlock hsr]

/-! ## Deliverable 3 — invariance under a column permutation -/

theorem triple_compCols_perm {κ₁ κ₂ κ₃ r : ℕ} (ρ : Equiv.Perm (Fin r))
    {M₁ N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {M₂ N₂ : Matrix (Fin κ₂) (Fin r) ℂ}
    {M₃ N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (heq : Kruskal.triple M₁ M₂ M₃ = Kruskal.triple N₁ N₂ N₃) :
    Kruskal.triple (compCols ρ M₁) (compCols ρ M₂) (compCols ρ M₃)
      = Kruskal.triple (compCols ρ N₁) (compCols ρ N₂) (compCols ρ N₃) := by
  funext j k l
  have h := congrFun (congrFun (congrFun heq j) k) l
  simp only [Kruskal.triple] at h
  show ∑ i, M₁ j (ρ i) * M₂ k (ρ i) * M₃ l (ρ i) = ∑ i, N₁ j (ρ i) * N₂ k (ρ i) * N₃ l (ρ i)
  rw [Equiv.sum_comp ρ (fun i => M₁ j i * M₂ k i * M₃ l i),
    Equiv.sum_comp ρ (fun i => N₁ j i * N₂ k i * N₃ l i), h]

/-- Relabelling by `compCols ρ.symm` sends the column set `J` to `J.image ρ`. -/
theorem span_compCols_image {κ r : ℕ} (ρ : Equiv.Perm (Fin r)) (M : Matrix (Fin κ) (Fin r) ℂ)
    (J : Finset (Fin r)) :
    Submodule.span ℂ ((compCols ρ.symm M).col '' ((J.image ρ : Finset (Fin r)) : Set (Fin r)))
      = Submodule.span ℂ (M.col '' (J : Set (Fin r))) := by
  classical
  congr 1
  rw [Finset.coe_image, Set.image_image]
  refine Set.image_congr ?_
  intro j _
  simp

/-- Companion form: `compCols ρ` sends the column set `J` to `J.image ρ.symm`. -/
theorem span_compCols_image_symm {κ r : ℕ} (ρ : Equiv.Perm (Fin r))
    (M : Matrix (Fin κ) (Fin r) ℂ) (J : Finset (Fin r)) :
    Submodule.span ℂ ((compCols ρ M).col '' ((J.image ρ.symm : Finset (Fin r)) : Set (Fin r)))
      = Submodule.span ℂ (M.col '' (J : Set (Fin r))) := by
  simpa using span_compCols_image ρ.symm M J

/-- The brief's literal statement of `span_compCols_image` (with `compCols ρ`) is false:
`ρ = finRotate 3`, `M = 1`, `J = {0}`. -/
theorem not_span_compCols_image_general :
    ¬ (∀ (ρ : Equiv.Perm (Fin 3)) (M : Matrix (Fin 3) (Fin 3) ℂ) (J : Finset (Fin 3)),
      Submodule.span ℂ ((compCols ρ M).col '' ((J.image ρ : Finset (Fin 3)) : Set (Fin 3)))
        = Submodule.span ℂ (M.col '' (J : Set (Fin 3)))) := by
  intro h
  have h1 := h (finRotate 3) (1 : Matrix (Fin 3) (Fin 3) ℂ) {0}
  have e : finRotate 3 (finRotate 3 0) = 2 := by decide
  simp only [Finset.image_singleton, Finset.coe_singleton, Set.image_singleton, compCols_col,
    e] at h1
  have hmem : (1 : Matrix (Fin 3) (Fin 3) ℂ).col 0 ∈
      Submodule.span ℂ {(1 : Matrix (Fin 3) (Fin 3) ℂ).col 2} := by
    rw [h1]; exact Submodule.subset_span rfl
  rw [Submodule.mem_span_singleton] at hmem
  obtain ⟨a, ha⟩ := hmem
  have := congrFun ha 0
  simp at this

end Kruskal.StageE2
