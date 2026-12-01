import Kruskal.Reduction

/-!
# Stage E1 — the triple product under a left multiplication

`[ΠM₁, M₂, M₃] = Π ∗₁ [M₁, M₂, M₃]`, its congruence form, and the zero-column consequence
of a nullspace hypothesis.

Note: `Kruskal.mulRow P M` is defined (in `Kruskal/Act.lean`) as the matrix product `P * M`.
-/

noncomputable section

open Matrix BigOperators

namespace Kruskal.StageE1

theorem col_mulRow_eq {κ r : ℕ} (P : Matrix (Fin κ) (Fin κ) ℂ) (M : Matrix (Fin κ) (Fin r) ℂ)
    (i : Fin r) : (Kruskal.mulRow P M).col i = P *ᵥ M.col i := by
  funext a
  simp only [Kruskal.mulRow, Matrix.col_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]

theorem triple_mulRow_left {κ₁ κ₂ κ₃ r : ℕ} (P : Matrix (Fin κ₁) (Fin κ₁) ℂ)
    (M₁ : Matrix (Fin κ₁) (Fin r) ℂ) (M₂ : Matrix (Fin κ₂) (Fin r) ℂ)
    (M₃ : Matrix (Fin κ₃) (Fin r) ℂ) :
    Kruskal.triple (Kruskal.mulRow P M₁) M₂ M₃
      = fun j k l => ∑ a, P j a * Kruskal.triple M₁ M₂ M₃ a k l := by
  funext j k l
  simp only [Kruskal.triple, Kruskal.mulRow, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem triple_mulRow_congr {κ₁ κ₂ κ₃ r : ℕ} {P : Matrix (Fin κ₁) (Fin κ₁) ℂ}
    {M₁ N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {M₂ N₂ : Matrix (Fin κ₂) (Fin r) ℂ}
    {M₃ N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (heq : Kruskal.triple M₁ M₂ M₃ = Kruskal.triple N₁ N₂ N₃) :
    Kruskal.triple (Kruskal.mulRow P M₁) M₂ M₃ = Kruskal.triple (Kruskal.mulRow P N₁) N₂ N₃ := by
  rw [triple_mulRow_left, triple_mulRow_left, heq]

theorem col_eq_zero_of_mem_span_ker {κ r : ℕ} (P : Matrix (Fin κ) (Fin κ) ℂ)
    (M : Matrix (Fin κ) (Fin r) ℂ) (J : Finset (Fin r))
    (hker : ∀ v : Fin κ → ℂ, P *ᵥ v = 0 ↔ v ∈ Submodule.span ℂ (M.col '' (J : Set (Fin r))))
    {j : Fin r} (hj : j ∈ J) :
    (Kruskal.mulRow P M).col j = 0 := by
  have hmem : M.col j ∈ Submodule.span ℂ (M.col '' (J : Set (Fin r))) :=
    Submodule.subset_span ⟨j, hj, rfl⟩
  rw [col_mulRow_eq]
  exact (hker _).2 hmem

end Kruskal.StageE1
