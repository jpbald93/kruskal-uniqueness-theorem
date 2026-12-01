import Kruskal.Defs
import Kruskal.Action

/-!
# Stage EL2 — `EssentiallyEqual` extended by one matched column

Pure permutation / scalar bookkeeping supporting the closing move of the paper's final singleton
paragraph (rhodes.txt 218–232): "all but the jth columns of M3 and N3 are identical. As m3j = n3j,
this shows M3 = N3."

* `permSucc` — `σ` on `Fin n` extended to `Fin (n+1)` by fixing `0`.
* `essentiallyEqual_extend_one` — Deliverable 1.
* Deliverable 2 as stated in the brief is **false**: the permutation witnessing essential equality
  need not fix column `0`, and then deleting column `0` on both sides deletes *different* rank-one
  terms. Counterexample: `not_essentiallyEqual_delete_first_col`. True version (witness fixes `0`):
  `essentiallyEqual_delete_first_col_of_fix`.

Not imported by `Kruskal.lean`.
-/

noncomputable section

open Matrix BigOperators

namespace Kruskal.StageE8Perm

open Kruskal

/-! ## Deliverable 0 — `permSucc` -/

/-- `σ` on `Fin n` extended to `Fin (n+1)` by fixing `0`. -/
def permSucc {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun i := Fin.cases 0 (fun j => (σ j).succ) i
  invFun i := Fin.cases 0 (fun j => (σ.symm j).succ) i
  left_inv i := by cases i using Fin.cases <;> simp
  right_inv i := by cases i using Fin.cases <;> simp

@[simp] theorem permSucc_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) : permSucc σ 0 = 0 := rfl

@[simp] theorem permSucc_succ {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    permSucc σ i.succ = (σ i).succ := rfl

theorem permSucc_injective {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Function.Injective (permSucc σ) := (permSucc σ).injective

/-! ## Column deletion at `s = 1` -/

theorem deleteFirstCols_one_apply {κ n : ℕ} (M : Matrix (Fin κ) (Fin (n + 1)) ℂ)
    (h : 1 ≤ n + 1) (j : Fin κ) (i : Fin n) :
    deleteFirstCols 1 h M j i = M j i.succ := by
  simp only [deleteFirstCols, compCols, shiftEmb]
  congr 1
  ext
  simp only [Fin.val_succ]
  omega

/-! ## Deliverable 1 -/

/-- If two triples agree, up to one common permutation and nonzero scalars with product `1`, after
deleting the first column, and the deleted first columns agree with nonzero scalars `c₁ c₂ c₃` whose
product is `1`, then the full triples are essentially equal. -/
theorem essentiallyEqual_extend_one {n : ℕ}
    {κ₁ κ₂ κ₃ : ℕ}
    {M₁ : Matrix (Fin κ₁) (Fin (n + 1)) ℂ} {M₂ : Matrix (Fin κ₂) (Fin (n + 1)) ℂ}
    {M₃ : Matrix (Fin κ₃) (Fin (n + 1)) ℂ} {N₁ : Matrix (Fin κ₁) (Fin (n + 1)) ℂ}
    {N₂ : Matrix (Fin κ₂) (Fin (n + 1)) ℂ} {N₃ : Matrix (Fin κ₃) (Fin (n + 1)) ℂ}
    (h : EssentiallyEqual (deleteFirstCols 1 (by omega) M₁) (deleteFirstCols 1 (by omega) M₂)
        (deleteFirstCols 1 (by omega) M₃) (deleteFirstCols 1 (by omega) N₁)
        (deleteFirstCols 1 (by omega) N₂) (deleteFirstCols 1 (by omega) N₃))
    (c₁ c₂ c₃ : ℂ) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hc₃ : c₃ ≠ 0) (hcp : c₁ * c₂ * c₃ = 1)
    (hm₁ : ∀ j, N₁ j 0 = M₁ j 0 * c₁) (hm₂ : ∀ k, N₂ k 0 = M₂ k 0 * c₂)
    (hm₃ : ∀ l, N₃ l 0 = M₃ l 0 * c₃) :
    EssentiallyEqual M₁ M₂ M₃ N₁ N₂ N₃ := by
  obtain ⟨σ, D₁, D₂, D₃, hD₁, hD₂, hD₃, hprod, hN₁, hN₂, hN₃⟩ := h
  let σn : Equiv.Perm (Fin n) := σ
  let E₁ : Fin (n + 1) → ℂ := fun i => Fin.cases c₁ (fun j : Fin n => D₁ j) i
  let E₂ : Fin (n + 1) → ℂ := fun i => Fin.cases c₂ (fun j : Fin n => D₂ j) i
  let E₃ : Fin (n + 1) → ℂ := fun i => Fin.cases c₃ (fun j : Fin n => D₃ j) i
  refine ⟨permSucc σn, E₁, E₂, E₃, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; cases i using Fin.cases
    · exact hc₁
    · exact hD₁ _
  · intro i; cases i using Fin.cases
    · exact hc₂
    · exact hD₂ _
  · intro i; cases i using Fin.cases
    · exact hc₃
    · exact hD₃ _
  · intro i; cases i using Fin.cases
    · exact hcp
    · exact hprod _
  · intro j i; cases i using Fin.cases with
    | zero => exact hm₁ j
    | succ i =>
      have := hN₁ j i
      rw [deleteFirstCols_one_apply, deleteFirstCols_one_apply] at this
      exact this
  · intro j i; cases i using Fin.cases with
    | zero => exact hm₂ j
    | succ i =>
      have := hN₂ j i
      rw [deleteFirstCols_one_apply, deleteFirstCols_one_apply] at this
      exact this
  · intro j i; cases i using Fin.cases with
    | zero => exact hm₃ j
    | succ i =>
      have := hN₃ j i
      rw [deleteFirstCols_one_apply, deleteFirstCols_one_apply] at this
      exact this

/-! ## Deliverable 2 — correction

The brief's `essentiallyEqual_delete_first_col` (no hypothesis on the witness) is false: with
`M = [1 0]`, `N = [0 1]` (in all three factors) the swap `σ = (0 1)` with `D = 1` witnesses
`EssentiallyEqual M M M N N N`, but after deleting column `0` the tails are `[0]` vs `[1]`, and
`1 = 0 * D` is impossible. -/

/-- Counterexample matrix `[1 0]`. -/
def cexM : Matrix (Fin 1) (Fin 2) ℂ := fun _ i => if i = 0 then 1 else 0

/-- Counterexample matrix `[0 1]`. -/
def cexN : Matrix (Fin 1) (Fin 2) ℂ := fun _ i => if i = 0 then 0 else 1

theorem cex_essentiallyEqual : EssentiallyEqual cexM cexM cexM cexN cexN cexN := by
  refine ⟨Equiv.swap 0 1, fun _ => 1, fun _ => 1, fun _ => 1, fun _ => one_ne_zero,
    fun _ => one_ne_zero, fun _ => one_ne_zero, fun _ => by norm_num, ?_, ?_, ?_⟩ <;>
    (intro j i; fin_cases i <;> simp [cexM, cexN])

theorem not_essentiallyEqual_delete_first_col :
    ¬ (∀ {n κ₁ κ₂ κ₃ : ℕ}
      {M₁ : Matrix (Fin κ₁) (Fin (n + 1)) ℂ} {M₂ : Matrix (Fin κ₂) (Fin (n + 1)) ℂ}
      {M₃ : Matrix (Fin κ₃) (Fin (n + 1)) ℂ} {N₁ : Matrix (Fin κ₁) (Fin (n + 1)) ℂ}
      {N₂ : Matrix (Fin κ₂) (Fin (n + 1)) ℂ} {N₃ : Matrix (Fin κ₃) (Fin (n + 1)) ℂ},
      EssentiallyEqual M₁ M₂ M₃ N₁ N₂ N₃ →
      EssentiallyEqual (deleteFirstCols 1 (by omega) M₁) (deleteFirstCols 1 (by omega) M₂)
        (deleteFirstCols 1 (by omega) M₃) (deleteFirstCols 1 (by omega) N₁)
        (deleteFirstCols 1 (by omega) N₂) (deleteFirstCols 1 (by omega) N₃)) := by
  intro H
  obtain ⟨σ, D₁, _, _, _, _, _, _, hN₁, _, _⟩ :=
    H (n := 1) (M₁ := cexM) (M₂ := cexM) (M₃ := cexM) (N₁ := cexN) (N₂ := cexN) (N₃ := cexN)
      cex_essentiallyEqual
  have hσ : σ (0 : Fin (1 + 1 - 1)) = 0 := Fin.ext (by have := (σ 0).isLt; simp at this ⊢)
  have := hN₁ 0 0
  rw [hσ, deleteFirstCols_one_apply (n := 1), deleteFirstCols_one_apply (n := 1)] at this
  simp [cexM, cexN] at this

/-- The restriction of a permutation fixing `0` to the tail. -/
def permPred {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (h0 : σ 0 = 0) : Equiv.Perm (Fin n) where
  toFun i := (σ i.succ).pred (by
    intro h; rw [← h0] at h; exact Fin.succ_ne_zero i (σ.injective h))
  invFun i := (σ.symm i.succ).pred (by
    intro h
    have h0' : σ.symm 0 = 0 := by rw [Equiv.symm_apply_eq]; exact h0.symm
    rw [← h0'] at h; exact Fin.succ_ne_zero i (σ.symm.injective h))
  left_inv i := by simp
  right_inv i := by simp

@[simp] theorem permPred_succ {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (h0 : σ 0 = 0)
    (i : Fin n) : (permPred σ h0 i).succ = σ i.succ := by
  simp [permPred]

/-- True version of Deliverable 2: if the witnessing permutation fixes column `0`, deleting the
first column keeps the triples essentially equal. -/
theorem essentiallyEqual_delete_first_col_of_fix {n : ℕ} {κ₁ κ₂ κ₃ : ℕ}
    {M₁ : Matrix (Fin κ₁) (Fin (n + 1)) ℂ} {M₂ : Matrix (Fin κ₂) (Fin (n + 1)) ℂ}
    {M₃ : Matrix (Fin κ₃) (Fin (n + 1)) ℂ} {N₁ : Matrix (Fin κ₁) (Fin (n + 1)) ℂ}
    {N₂ : Matrix (Fin κ₂) (Fin (n + 1)) ℂ} {N₃ : Matrix (Fin κ₃) (Fin (n + 1)) ℂ}
    (σ : Equiv.Perm (Fin (n + 1))) (h0 : σ 0 = 0) (D₁ D₂ D₃ : Fin (n + 1) → ℂ)
    (hD₁ : ∀ i, D₁ i ≠ 0) (hD₂ : ∀ i, D₂ i ≠ 0) (hD₃ : ∀ i, D₃ i ≠ 0)
    (hprod : ∀ i, D₁ i * D₂ i * D₃ i = 1)
    (hN₁ : ∀ j i, N₁ j (σ i) = M₁ j i * D₁ i) (hN₂ : ∀ k i, N₂ k (σ i) = M₂ k i * D₂ i)
    (hN₃ : ∀ l i, N₃ l (σ i) = M₃ l i * D₃ i) :
    EssentiallyEqual (deleteFirstCols 1 (by omega) M₁) (deleteFirstCols 1 (by omega) M₂)
      (deleteFirstCols 1 (by omega) M₃) (deleteFirstCols 1 (by omega) N₁)
      (deleteFirstCols 1 (by omega) N₂) (deleteFirstCols 1 (by omega) N₃) := by
  refine ⟨(permPred σ h0 : Equiv.Perm (Fin n)), fun i : Fin n => D₁ i.succ,
    fun i : Fin n => D₂ i.succ, fun i : Fin n => D₃ i.succ,
    fun i => hD₁ _, fun i => hD₂ _, fun i => hD₃ _, fun i => hprod _, ?_, ?_, ?_⟩
  · intro j i
    show deleteFirstCols 1 _ N₁ j (permPred σ h0 i) = deleteFirstCols 1 _ M₁ j i * D₁ i.succ
    rw [deleteFirstCols_one_apply, deleteFirstCols_one_apply, permPred_succ]
    exact hN₁ j i.succ
  · intro j i
    show deleteFirstCols 1 _ N₂ j (permPred σ h0 i) = deleteFirstCols 1 _ M₂ j i * D₂ i.succ
    rw [deleteFirstCols_one_apply, deleteFirstCols_one_apply, permPred_succ]
    exact hN₂ j i.succ
  · intro j i
    show deleteFirstCols 1 _ N₃ j (permPred σ h0 i) = deleteFirstCols 1 _ M₃ j i * D₃ i.succ
    rw [deleteFirstCols_one_apply, deleteFirstCols_one_apply, permPred_succ]
    exact hN₃ j i.succ

end Kruskal.StageE8Perm
