import Kruskal.ActRank
import Kruskal.Action

/-!
# Stage C1 — type bookkeeping for the reduction

Deviations from the brief:
* `mulRow P M` requires `P : Matrix (Fin κ) (Fin κ) ℂ` when `M : Matrix (Fin κ) (Fin r) ℂ`,
  so `Pᵢ` are taken to be `κᵢ × κᵢ` (the brief's `r × r` does not typecheck).
* `EssentiallyEqual.deleteFirstCols_mulRow` is false without a hypothesis that the common
  column permutation keeps the last `r - s` columns in place as a block (counterexample:
  `r = 2`, `s = 1`, `Mᵢ = [[1,0]]`, `Nᵢ = [[0,1]]`, `σ = swap`, `Dᵢ = 1`).
  We prove the version with the witnesses exposed and the hypothesis
  `∀ i, s ≤ i → s ≤ σ i`.
-/

open Matrix

namespace Kruskal

theorem IsType.deleteFirstCols_mulRow {κ₁ κ₂ κ₃ r s a₁ a₂ a₃ : ℕ}
    {P₁ : Matrix (Fin κ₁) (Fin κ₁) ℂ} {P₂ : Matrix (Fin κ₂) (Fin κ₂) ℂ}
    {P₃ : Matrix (Fin κ₃) (Fin κ₃) ℂ}
    {M₁ : Matrix (Fin κ₁) (Fin r) ℂ} {M₂ : Matrix (Fin κ₂) (Fin r) ℂ}
    {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (hP₁ : P₁.det ≠ 0) (hP₂ : P₂.det ≠ 0) (hP₃ : P₃.det ≠ 0)
    (hs : s ≤ r) (h₁ : s ≤ a₁) (h₂ : s ≤ a₂) (h₃ : s ≤ a₃)
    (hT : IsType M₁ M₂ M₃ a₁ a₂ a₃) :
    IsType (Kruskal.deleteFirstCols s hs (Kruskal.mulRow P₁ M₁)) (Kruskal.deleteFirstCols s hs (Kruskal.mulRow P₂ M₂))
      (Kruskal.deleteFirstCols s hs (Kruskal.mulRow P₃ M₃)) (a₁ - s) (a₂ - s) (a₃ - s) := by
  obtain ⟨k₁, k₂, k₃⟩ := hT.mulRow hP₁ hP₂ hP₃
  have e₁ : r - s - (a₁ - s) = r - a₁ := by omega
  have e₂ : r - s - (a₂ - s) = r - a₂ := by omega
  have e₃ : r - s - (a₃ - s) = r - a₃ := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [e₁]; exact KRank.deleteFirstCols s hs k₁
  · rw [e₂]; exact KRank.deleteFirstCols s hs k₂
  · rw [e₃]; exact KRank.deleteFirstCols s hs k₃

/-- A column permutation of `Fin r` that preserves the tail block `{i | s ≤ i}` restricts to a
permutation of `Fin (r - s)`. -/
def tailPerm {r s : ℕ} (hs : s ≤ r) (σ : Equiv.Perm (Fin r))
    (hσ : ∀ i : Fin r, s ≤ (σ i).val ↔ s ≤ i.val) : Equiv.Perm (Fin (r - s)) where
  toFun i := ⟨(σ ⟨s + i, by omega⟩).val - s, by
    have := (σ ⟨s + i, by omega⟩).isLt; have := i.isLt; omega⟩
  invFun i := ⟨(σ.symm ⟨s + i, by omega⟩).val - s, by
    have := (σ.symm ⟨s + i, by omega⟩).isLt; have := i.isLt; omega⟩
  left_inv i := by
    have h1 : s ≤ (σ ⟨s + i, by omega⟩).val := (hσ _).2 (by simp)
    apply Fin.ext
    simp only
    have : (⟨s + ((σ ⟨s + i, by omega⟩).val - s), by omega⟩ : Fin r) = σ ⟨s + i, by omega⟩ :=
      Fin.ext (by simp; omega)
    rw [this, Equiv.symm_apply_apply]
    simp
  right_inv i := by
    have h1 : s ≤ (σ.symm ⟨s + i, by omega⟩).val := by
      rw [← hσ]; simp
    apply Fin.ext
    simp only
    have : (⟨s + ((σ.symm ⟨s + i, by omega⟩).val - s), by omega⟩ : Fin r)
        = σ.symm ⟨s + i, by omega⟩ := Fin.ext (by simp; omega)
    rw [this, Equiv.apply_symm_apply]
    simp

theorem shift_tailPerm {r s : ℕ} (hs : s ≤ r) (σ : Equiv.Perm (Fin r))
    (hσ : ∀ i : Fin r, s ≤ (σ i).val ↔ s ≤ i.val) (i : Fin (r - s)) :
    (⟨s + (tailPerm hs σ hσ i).val, by omega⟩ : Fin r) = σ ⟨s + i, by omega⟩ := by
  have h1 : s ≤ (σ ⟨s + i, by omega⟩).val := (hσ _).2 (by simp)
  apply Fin.ext
  simp [tailPerm]
  omega

/-- Corrected form of the brief's `EssentiallyEqual.deleteFirstCols_mulRow`: the brief's version
is false in general (see module docstring); here the essential-equality witnesses are exposed and
the common permutation `σ` is required to preserve the tail block `{i | s ≤ i}`. -/
theorem EssentiallyEqual.deleteFirstCols_mulRow {κ₁ κ₂ κ₃ r s : ℕ}
    {P₁ : Matrix (Fin κ₁) (Fin κ₁) ℂ} {P₂ : Matrix (Fin κ₂) (Fin κ₂) ℂ}
    {P₃ : Matrix (Fin κ₃) (Fin κ₃) ℂ}
    {M₁ N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {M₂ N₂ : Matrix (Fin κ₂) (Fin r) ℂ}
    {M₃ N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (_hP₁ : P₁.det ≠ 0) (_hP₂ : P₂.det ≠ 0) (_hP₃ : P₃.det ≠ 0) (hs : s ≤ r)
    (σ : Equiv.Perm (Fin r)) (D₁ D₂ D₃ : Fin r → ℂ)
    (hσ : ∀ i : Fin r, s ≤ (σ i).val ↔ s ≤ i.val)
    (n₁ : ∀ i, D₁ i ≠ 0) (n₂ : ∀ i, D₂ i ≠ 0) (n₃ : ∀ i, D₃ i ≠ 0)
    (hD : ∀ i, D₁ i * D₂ i * D₃ i = 1)
    (e₁ : ∀ (j : Fin κ₁) (i : Fin r), N₁ j (σ i) = M₁ j i * D₁ i)
    (e₂ : ∀ (k : Fin κ₂) (i : Fin r), N₂ k (σ i) = M₂ k i * D₂ i)
    (e₃ : ∀ (l : Fin κ₃) (i : Fin r), N₃ l (σ i) = M₃ l i * D₃ i) :
    EssentiallyEqual (Kruskal.deleteFirstCols s hs (Kruskal.mulRow P₁ M₁))
      (Kruskal.deleteFirstCols s hs (Kruskal.mulRow P₂ M₂))
      (Kruskal.deleteFirstCols s hs (Kruskal.mulRow P₃ M₃))
      (Kruskal.deleteFirstCols s hs (Kruskal.mulRow P₁ N₁))
      (Kruskal.deleteFirstCols s hs (Kruskal.mulRow P₂ N₂))
      (Kruskal.deleteFirstCols s hs (Kruskal.mulRow P₃ N₃)) := by
  refine ⟨tailPerm hs σ hσ, fun i => D₁ ⟨s + i, by omega⟩, fun i => D₂ ⟨s + i, by omega⟩,
    fun i => D₃ ⟨s + i, by omega⟩, fun i => n₁ _, fun i => n₂ _, fun i => n₃ _,
    fun i => hD _, ?_, ?_, ?_⟩ <;> intro j i <;>
    simp only [Kruskal.deleteFirstCols, compCols, shiftEmb] <;>
    rw [shift_tailPerm hs σ hσ i]
  · exact mulRow_apply_scale e₁ j _
  · exact mulRow_apply_scale e₂ j _
  · exact mulRow_apply_scale e₃ j _

/-- Packaged variant: `EssentiallyEqual` strengthened by the tail-block condition on `σ`. -/
theorem EssentiallyEqual.deleteFirstCols_mulRow' {κ₁ κ₂ κ₃ r s : ℕ}
    {P₁ : Matrix (Fin κ₁) (Fin κ₁) ℂ} {P₂ : Matrix (Fin κ₂) (Fin κ₂) ℂ}
    {P₃ : Matrix (Fin κ₃) (Fin κ₃) ℂ}
    {M₁ N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {M₂ N₂ : Matrix (Fin κ₂) (Fin r) ℂ}
    {M₃ N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (hP₁ : P₁.det ≠ 0) (hP₂ : P₂.det ≠ 0) (hP₃ : P₃.det ≠ 0) (hs : s ≤ r)
    (h : ∃ (σ : Equiv.Perm (Fin r)) (D₁ D₂ D₃ : Fin r → ℂ),
      (∀ i : Fin r, s ≤ (σ i).val ↔ s ≤ i.val) ∧
      (∀ i, D₁ i ≠ 0) ∧ (∀ i, D₂ i ≠ 0) ∧ (∀ i, D₃ i ≠ 0) ∧
      (∀ i, D₁ i * D₂ i * D₃ i = 1) ∧
      (∀ (j : Fin κ₁) (i : Fin r), N₁ j (σ i) = M₁ j i * D₁ i) ∧
      (∀ (k : Fin κ₂) (i : Fin r), N₂ k (σ i) = M₂ k i * D₂ i) ∧
      (∀ (l : Fin κ₃) (i : Fin r), N₃ l (σ i) = M₃ l i * D₃ i)) :
    EssentiallyEqual (Kruskal.deleteFirstCols s hs (Kruskal.mulRow P₁ M₁))
      (Kruskal.deleteFirstCols s hs (Kruskal.mulRow P₂ M₂))
      (Kruskal.deleteFirstCols s hs (Kruskal.mulRow P₃ M₃))
      (Kruskal.deleteFirstCols s hs (Kruskal.mulRow P₁ N₁))
      (Kruskal.deleteFirstCols s hs (Kruskal.mulRow P₂ N₂))
      (Kruskal.deleteFirstCols s hs (Kruskal.mulRow P₃ N₃)) := by
  obtain ⟨σ, D₁, D₂, D₃, hσ, n₁, n₂, n₃, hD, e₁, e₂, e₃⟩ := h
  exact EssentiallyEqual.deleteFirstCols_mulRow hP₁ hP₂ hP₃ hs σ D₁ D₂ D₃ hσ n₁ n₂ n₃ hD e₁ e₂ e₃

/-- The brief's statement is false: counterexample with `r = 2`, `s = 1`, `κᵢ = 1`. -/
theorem not_essentiallyEqual_deleteFirstCols :
    ¬ ∀ (M N : Matrix (Fin 1) (Fin 2) ℂ),
      EssentiallyEqual M M M N N N →
      EssentiallyEqual (Kruskal.deleteFirstCols 1 (by norm_num) M)
        (Kruskal.deleteFirstCols 1 (by norm_num) M) (Kruskal.deleteFirstCols 1 (by norm_num) M)
        (Kruskal.deleteFirstCols 1 (by norm_num) N) (Kruskal.deleteFirstCols 1 (by norm_num) N)
        (Kruskal.deleteFirstCols 1 (by norm_num) N) := by
  intro H
  have hE : EssentiallyEqual (!![1, 0] : Matrix (Fin 1) (Fin 2) ℂ) !![1, 0] !![1, 0]
      !![0, 1] !![0, 1] !![0, 1] := by
    refine ⟨Equiv.swap 0 1, fun _ => 1, fun _ => 1, fun _ => 1, fun _ => one_ne_zero,
      fun _ => one_ne_zero, fun _ => one_ne_zero, fun _ => by simp, ?_, ?_, ?_⟩ <;>
      intro j i <;> fin_cases j <;> fin_cases i <;> simp
  obtain ⟨σ, D₁, _, _, n₁, _, _, _, e₁, _, _⟩ := H _ _ hE
  have := e₁ 0 0
  have h0 : σ 0 = 0 := Fin.ext (by have h := (σ 0).isLt; simp only [Nat.reduceSub] at h; simp only [Fin.val_zero]; omega)
  rw [h0] at this
  simp [Kruskal.deleteFirstCols, compCols, shiftEmb] at this

end Kruskal
