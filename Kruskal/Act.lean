import Kruskal.Defs

noncomputable section
open Matrix BigOperators
namespace Kruskal

/-- `P *₁ M` : apply `P` (a `κ × κ` matrix) on the left of `M`, i.e. to each column of `M`. -/
def mulRow {κ r : ℕ} (P : Matrix (Fin κ) (Fin κ) ℂ) (M : Matrix (Fin κ) (Fin r) ℂ) :
    Matrix (Fin κ) (Fin r) ℂ := P * M

theorem triple_mulRow₁ {κ₁ κ₂ κ₃ r : ℕ} (P : Matrix (Fin κ₁) (Fin κ₁) ℂ)
    (M₁ : Matrix (Fin κ₁) (Fin r) ℂ) (M₂ : Matrix (Fin κ₂) (Fin r) ℂ)
    (M₃ : Matrix (Fin κ₃) (Fin r) ℂ) (j : Fin κ₁) (k : Fin κ₂) (l : Fin κ₃) :
    triple (mulRow P M₁) M₂ M₃ j k l = ∑ m, P j m * triple M₁ M₂ M₃ m k l := by
  simp only [triple, mulRow, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem triple_mulRow₂ {κ₁ κ₂ κ₃ r : ℕ} (P : Matrix (Fin κ₂) (Fin κ₂) ℂ)
    (M₁ : Matrix (Fin κ₁) (Fin r) ℂ) (M₂ : Matrix (Fin κ₂) (Fin r) ℂ)
    (M₃ : Matrix (Fin κ₃) (Fin r) ℂ) (j : Fin κ₁) (k : Fin κ₂) (l : Fin κ₃) :
    triple M₁ (mulRow P M₂) M₃ j k l = ∑ m, P k m * triple M₁ M₂ M₃ j m l := by
  simp only [triple, mulRow, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem triple_mulRow₃ {κ₁ κ₂ κ₃ r : ℕ} (P : Matrix (Fin κ₃) (Fin κ₃) ℂ)
    (M₁ : Matrix (Fin κ₁) (Fin r) ℂ) (M₂ : Matrix (Fin κ₂) (Fin r) ℂ)
    (M₃ : Matrix (Fin κ₃) (Fin r) ℂ) (j : Fin κ₁) (k : Fin κ₂) (l : Fin κ₃) :
    triple M₁ M₂ (mulRow P M₃) j k l = ∑ m, P l m * triple M₁ M₂ M₃ j k m := by
  simp only [triple, mulRow, Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem triple_mulRow₁_congr {κ₁ κ₂ κ₃ r : ℕ} (P : Matrix (Fin κ₁) (Fin κ₁) ℂ)
    {M₁ N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {M₂ N₂ : Matrix (Fin κ₂) (Fin r) ℂ}
    {M₃ N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (h : triple M₁ M₂ M₃ = triple N₁ N₂ N₃) :
    triple (mulRow P M₁) M₂ M₃ = triple (mulRow P N₁) N₂ N₃ := by
  funext j k l
  rw [triple_mulRow₁, triple_mulRow₁, h]

end Kruskal
