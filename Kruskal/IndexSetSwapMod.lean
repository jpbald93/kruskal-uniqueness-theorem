import Kruskal.IndexSetSameSigma
import Kruskal.IndexSetCasePosData

/-!
# Stage D10H: from eq. (3) on the restricted triple to the raw mod-`ker Π₁` equality

Pure transport: spans of `subCols` columns are rewritten as spans of raw columns.
-/

namespace Kruskal
namespace StageD10H

open Matrix BigOperators
open StageD6

theorem range_subCols_col {κ r : ℕ} (M : Matrix (Fin κ) (Fin r) ℂ) (T : Finset (Fin r)) :
    Set.range (subCols M T).col = M.col '' (T : Set (Fin r)) := by
  classical
  ext v
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨T.equivFin.symm a, Finset.coe_mem _, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨T.equivFin ⟨i, hi⟩, by simp [StageD7.subCols_col]⟩

theorem mem_some_maximal_line {κ m : ℕ} (A : Matrix (Fin κ) (Fin m) ℂ) (hm : 1 ≤ m)
    (hA : ∀ i, A.col i ≠ 0) (j : Fin m) :
    ∃ I : Set (Fin m), Maximal (StageD.IsLine A.col) I ∧ j ∈ I := by
  classical
  obtain ⟨c, hc⟩ := Hyperplane.exists_contract_ne_zero A hA
  have hc' : ∀ i, matVec c A i ≠ 0 := hc
  exact ⟨{i | StageD.label c A j = StageD.label c A i},
    (StageD.maximal_isLine_iff hc' _).2 ⟨j, rfl⟩, rfl⟩

theorem span_range_eq {κ r : ℕ} (P : Matrix (Fin κ) (Fin κ) ℂ)
    (A B : Matrix (Fin κ) (Fin r) ℂ) (T U : Finset (Fin r)) (σ : Fin T.card ≃ Fin U.card)
    (hnz : ∀ a, (subCols (mulRow P A) T).col a ≠ 0)
    (h : ∀ I : Set (Fin T.card), Maximal (StageD.IsLine (subCols (mulRow P A) T).col) I →
      Submodule.span ℂ ((subCols (mulRow P A) T).col '' I)
        = Submodule.span ℂ ((subCols (mulRow P B) U).col '' (σ '' I))) :
    Submodule.span ℂ (Set.range (subCols (mulRow P A) T).col)
      = Submodule.span ℂ (Set.range (subCols (mulRow P B) U).col) := by
  classical
  set A' := subCols (mulRow P A) T
  set B' := subCols (mulRow P B) U
  apply le_antisymm
  · rw [Submodule.span_le, Set.range_subset_iff]
    intro a
    obtain ⟨I, hI, haI⟩ := mem_some_maximal_line A' (Fin.pos a) hnz a
    have h1 : A'.col a ∈ Submodule.span ℂ (A'.col '' I) :=
      Submodule.subset_span ⟨a, haI, rfl⟩
    rw [h I hI] at h1
    exact Submodule.span_mono (Set.image_subset_range _ _) h1
  · rw [Submodule.span_le, Set.range_subset_iff]
    intro b
    set a := σ.symm b
    obtain ⟨I, hI, haI⟩ := mem_some_maximal_line A' (Fin.pos a) hnz a
    have h1 : B'.col b ∈ Submodule.span ℂ (B'.col '' (σ '' I)) :=
      Submodule.subset_span ⟨b, ⟨a, haI, by simp [a]⟩, rfl⟩
    rw [← h I hI] at h1
    exact Submodule.span_mono (Set.image_subset_range _ _) h1

theorem span_sup_ker_T {κ r : ℕ} (P : Matrix (Fin κ) (Fin κ) ℂ)
    (A B : Matrix (Fin κ) (Fin r) ℂ) (T U : Finset (Fin r)) (σ : Fin T.card ≃ Fin U.card)
    (hnz : ∀ a, (subCols (mulRow P A) T).col a ≠ 0)
    (h : ∀ I : Set (Fin T.card), Maximal (StageD.IsLine (subCols (mulRow P A) T).col) I →
      Submodule.span ℂ ((subCols (mulRow P A) T).col '' I)
        = Submodule.span ℂ ((subCols (mulRow P B) U).col '' (σ '' I))) :
    Submodule.span ℂ (A.col '' (T : Set (Fin r))) ⊔ LinearMap.ker P.mulVecLin
      = Submodule.span ℂ (B.col '' (U : Set (Fin r))) ⊔ LinearMap.ker P.mulVecLin := by
  have h' := span_range_eq P A B T U σ hnz h
  rw [range_subCols_col, range_subCols_col] at h'
  exact StageD7.span_sup_ker_of_span_mulRow P A B (T : Set (Fin r)) (U : Set (Fin r)) h'

end StageD10H
end Kruskal
