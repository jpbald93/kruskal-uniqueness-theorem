import Kruskal.IndexSetSwapMod
import Kruskal.SpanSplit

/-!
# Stage D10J: eq. (4) — `n₁ ∈ span M₁(J) ⊔ span M₁(S)`

Not imported by `Kruskal.lean`.
-/

open Matrix BigOperators

namespace Kruskal.StageD10J

open StageD6

theorem ker_eq_of_hker {κ r : ℕ} (P : Matrix (Fin κ) (Fin κ) ℂ) (M : Matrix (Fin κ) (Fin r) ℂ)
    (S : Finset (Fin r))
    (hker : ∀ v : Fin κ → ℂ, P *ᵥ v = 0 ↔ v ∈ Submodule.span ℂ (M.col '' (S : Set (Fin r)))) :
    LinearMap.ker P.mulVecLin = Submodule.span ℂ (M.col '' (S : Set (Fin r))) := by
  ext v
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  exact hker v

theorem mem_sup_ker_of_mem_map {κ : ℕ} {W : Submodule ℂ (Fin κ → ℂ)}
    (P : Matrix (Fin κ) (Fin κ) ℂ) {n : Fin κ → ℂ}
    (h : P *ᵥ n ∈ Submodule.map P.mulVecLin W) :
    n ∈ W ⊔ LinearMap.ker P.mulVecLin := by
  obtain ⟨w, hw, hwn⟩ := h
  have hk : n - w ∈ LinearMap.ker P.mulVecLin := by
    rw [LinearMap.mem_ker, map_sub, hwn, Matrix.mulVecLin_apply, sub_self]
  have : n = w + (n - w) := by abel
  rw [this]
  exact Submodule.add_mem_sup hw hk

theorem n1_mem_sup {κ₁ r : ℕ} {M₁ N₁ : Matrix (Fin κ₁) (Fin r) ℂ}
    (P : Matrix (Fin κ₁) (Fin κ₁) ℂ) {S : Finset (Fin r)} {T U : Finset (Fin r)}
    {σ : Fin T.card ≃ Fin U.card} {I : Set (Fin T.card)}
    (hker : ∀ v : Fin κ₁ → ℂ,
      P *ᵥ v = 0 ↔ v ∈ Submodule.span ℂ (M₁.col '' (S : Set (Fin r))))
    (h : Submodule.span ℂ ((subCols (mulRow P M₁) T).col '' I)
          = Submodule.span ℂ ((subCols (mulRow P N₁) U).col '' (σ '' I)))
    {i : Fin T.card} (hi : i ∈ I) :
    N₁.col ((U.equivFin.symm (σ i) : Fin r)) ∈
      Submodule.span ℂ (M₁.col '' ((fun a : Fin T.card => (T.equivFin.symm a : Fin r)) '' I))
        ⊔ Submodule.span ℂ (M₁.col '' (S : Set (Fin r))) := by
  set Jr : Set (Fin r) := (fun a : Fin T.card => (T.equivFin.symm a : Fin r)) '' I with hJr
  have h1 : (subCols (mulRow P N₁) U).col (σ i)
      ∈ Submodule.span ℂ ((subCols (mulRow P M₁) T).col '' I) := by
    rw [h]
    exact Submodule.subset_span ⟨σ i, ⟨i, hi, rfl⟩, rfl⟩
  have hspan : Submodule.span ℂ ((subCols (mulRow P M₁) T).col '' I)
      = Submodule.span ℂ ((mulRow P M₁).col '' Jr) := by
    rw [hJr, Set.image_image]
    rfl
  rw [hspan, StageD7.span_mulRow_image, StageD7.subCols_col] at h1
  have h2 : P *ᵥ N₁.col ((U.equivFin.symm (σ i) : Fin r))
      ∈ (Submodule.span ℂ (M₁.col '' Jr)).map P.mulVecLin := by
    convert h1 using 1
    ext j
    simp [mulRow, Matrix.mulVec, Matrix.mul_apply, dotProduct, Matrix.col]
  have h3 := mem_sup_ker_of_mem_map P h2
  rwa [ker_eq_of_hker P M₁ S hker] at h3

/-- Coarser form: the `J`-part lies in the span of *all* columns of `M₁` indexed by `T`. -/
theorem n1_mem_sup_T {κ₁ r : ℕ} {M₁ N₁ : Matrix (Fin κ₁) (Fin r) ℂ}
    (P : Matrix (Fin κ₁) (Fin κ₁) ℂ) {S : Finset (Fin r)} {T U : Finset (Fin r)}
    {σ : Fin T.card ≃ Fin U.card} {I : Set (Fin T.card)}
    (hker : ∀ v : Fin κ₁ → ℂ,
      P *ᵥ v = 0 ↔ v ∈ Submodule.span ℂ (M₁.col '' (S : Set (Fin r))))
    (h : Submodule.span ℂ ((subCols (mulRow P M₁) T).col '' I)
          = Submodule.span ℂ ((subCols (mulRow P N₁) U).col '' (σ '' I)))
    {i : Fin T.card} (hi : i ∈ I) :
    N₁.col ((U.equivFin.symm (σ i) : Fin r)) ∈
      Submodule.span ℂ (M₁.col '' (T : Set (Fin r)))
        ⊔ Submodule.span ℂ (M₁.col '' (S : Set (Fin r))) := by
  have hle : (fun a : Fin T.card => (T.equivFin.symm a : Fin r)) '' I ⊆ (T : Set (Fin r)) := by
    rintro _ ⟨a, -, rfl⟩
    exact (T.equivFin.symm a).2
  have hmono : Submodule.span ℂ (M₁.col '' ((fun a : Fin T.card => (T.equivFin.symm a : Fin r)) '' I))
        ⊔ Submodule.span ℂ (M₁.col '' (S : Set (Fin r)))
      ≤ Submodule.span ℂ (M₁.col '' (T : Set (Fin r)))
        ⊔ Submodule.span ℂ (M₁.col '' (S : Set (Fin r))) :=
    sup_le_sup_right (Submodule.span_mono (Set.image_mono hle)) _
  exact hmono (n1_mem_sup P hker h hi)

end Kruskal.StageD10J
