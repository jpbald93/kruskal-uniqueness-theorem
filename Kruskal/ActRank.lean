import Kruskal.Act
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin

noncomputable section
open Matrix BigOperators
namespace Kruskal

variable {κ₁ κ₂ κ₃ κ r : ℕ}

theorem mulRow_col (P : Matrix (Fin κ) (Fin κ) ℂ) (M : Matrix (Fin κ) (Fin r) ℂ) (i : Fin r) :
    (mulRow P M).col i = P.mulVec (M.col i) := by
  ext j
  simp [mulRow, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.col]

theorem mulVec_injective_of_det {P : Matrix (Fin κ) (Fin κ) ℂ} (hP : P.det ≠ 0) :
    Function.Injective P.mulVec := by
  intro v w h
  have hu : IsUnit P.det := isUnit_iff_ne_zero.mpr hP
  have := congrArg (P⁻¹).mulVec h
  simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu] using this

theorem KRank.mulRow {P : Matrix (Fin κ) (Fin κ) ℂ} (hP : P.det ≠ 0)
    {M : Matrix (Fin κ) (Fin r) ℂ} {k : ℕ} (hM : KRank M k) : KRank (Kruskal.mulRow P M) k := by
  intro S hS
  have hli := hM S hS
  have hker : LinearMap.ker (Matrix.mulVecLin P) = ⊥ :=
    LinearMap.ker_eq_bot.mpr (mulVec_injective_of_det hP)
  have := hli.map' (Matrix.mulVecLin P) hker
  have heq : (fun i : S => (Kruskal.mulRow P M).col (i : Fin r)) =
      (Matrix.mulVecLin P) ∘ (fun i : S => M.col (i : Fin r)) := by
    funext i
    simp [mulRow_col]
  rw [heq]
  exact this

theorem IsType.mulRow {P₁ : Matrix (Fin κ₁) (Fin κ₁) ℂ} {P₂ : Matrix (Fin κ₂) (Fin κ₂) ℂ}
    {P₃ : Matrix (Fin κ₃) (Fin κ₃) ℂ} (h₁ : P₁.det ≠ 0) (h₂ : P₂.det ≠ 0) (h₃ : P₃.det ≠ 0)
    {M₁ : Matrix (Fin κ₁) (Fin r) ℂ} {M₂ : Matrix (Fin κ₂) (Fin r) ℂ}
    {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {a₁ a₂ a₃ : ℕ} (h : IsType M₁ M₂ M₃ a₁ a₂ a₃) :
    IsType (Kruskal.mulRow P₁ M₁) (Kruskal.mulRow P₂ M₂) (Kruskal.mulRow P₃ M₃) a₁ a₂ a₃ :=
  ⟨KRank.mulRow h₁ h.1, KRank.mulRow h₂ h.2.1, KRank.mulRow h₃ h.2.2⟩

theorem mulRow_apply_scale {P : Matrix (Fin κ) (Fin κ) ℂ} {M N : Matrix (Fin κ) (Fin r) ℂ}
    {σ : Equiv.Perm (Fin r)} {D : Fin r → ℂ} (h : ∀ (j : Fin κ) (i : Fin r), N j (σ i) = M j i * D i)
    (j : Fin κ) (i : Fin r) :
    Kruskal.mulRow P N j (σ i) = Kruskal.mulRow P M j i * D i := by
  simp only [Kruskal.mulRow, Matrix.mul_apply, h, Finset.sum_mul, mul_assoc]

/-- The hypotheses `Pᵢ.det ≠ 0` are not needed, but are kept to match the brief. -/
theorem EssentiallyEqual.mulRow {P₁ : Matrix (Fin κ₁) (Fin κ₁) ℂ}
    {P₂ : Matrix (Fin κ₂) (Fin κ₂) ℂ} {P₃ : Matrix (Fin κ₃) (Fin κ₃) ℂ}
    (_h₁ : P₁.det ≠ 0) (_h₂ : P₂.det ≠ 0) (_h₃ : P₃.det ≠ 0)
    {M₁ N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {M₂ N₂ : Matrix (Fin κ₂) (Fin r) ℂ}
    {M₃ N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (h : EssentiallyEqual M₁ M₂ M₃ N₁ N₂ N₃) :
    EssentiallyEqual (Kruskal.mulRow P₁ M₁) (Kruskal.mulRow P₂ M₂) (Kruskal.mulRow P₃ M₃)
      (Kruskal.mulRow P₁ N₁) (Kruskal.mulRow P₂ N₂) (Kruskal.mulRow P₃ N₃) := by
  obtain ⟨σ, D₁, D₂, D₃, n₁, n₂, n₃, hD, e₁, e₂, e₃⟩ := h
  exact ⟨σ, D₁, D₂, D₃, n₁, n₂, n₃, hD, mulRow_apply_scale e₁, mulRow_apply_scale e₂,
    mulRow_apply_scale e₃⟩

end Kruskal
