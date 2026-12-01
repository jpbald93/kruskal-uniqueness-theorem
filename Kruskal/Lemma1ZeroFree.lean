import Kruskal.Lemma1Cap

/-!
# Stage D3c: `cᵀN₃` is zero-free

Discharges the hypothesis `hcN` of `StageD3B.lemma1_mode1`. Not imported by `Kruskal.lean`.
-/

open Matrix BigOperators

namespace Kruskal.StageD3C

open StageD3

noncomputable def Amat {κ₁ κ₂ κ₃ r : ℕ} (M₁ : Matrix (Fin κ₁) (Fin r) ℂ)
    (M₂ : Matrix (Fin κ₂) (Fin r) ℂ) (M₃ : Matrix (Fin κ₃) (Fin r) ℂ) (c : Fin κ₃ → ℂ) :
    Matrix (Fin κ₁) (Fin κ₂) ℂ :=
  Matrix.of fun j k => ∑ i, M₁ j i * matVec c M₃ i * M₂ k i

theorem Amat_eq {κ₁ κ₂ κ₃ r : ℕ} (M₁ : Matrix (Fin κ₁) (Fin r) ℂ)
    (M₂ : Matrix (Fin κ₂) (Fin r) ℂ) (M₃ : Matrix (Fin κ₃) (Fin r) ℂ) (c : Fin κ₃ → ℂ) :
    Amat M₁ M₂ M₃ c = M₁ * Matrix.diagonal (matVec c M₃) * M₂ᵀ := by
  ext j k
  rw [Matrix.mul_apply]
  simp only [Amat, Matrix.of_apply, Matrix.mul_diagonal, Matrix.transpose_apply]

theorem Amat_eq_N {κ₁ κ₂ κ₃ r : ℕ} {M₁ N₁ : Matrix (Fin κ₁) (Fin r) ℂ}
    {M₂ N₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (heq : triple M₁ M₂ M₃ = triple N₁ N₂ N₃) (c : Fin κ₃ → ℂ) :
    Amat M₁ M₂ M₃ c = Amat N₁ N₂ N₃ c := by
  have key : ∀ (A : Matrix (Fin κ₁) (Fin r) ℂ) (B : Matrix (Fin κ₂) (Fin r) ℂ)
      (C : Matrix (Fin κ₃) (Fin r) ℂ) j k,
      Amat A B C c j k = ∑ l, c l * triple A B C j k l := by
    intro A B C j k
    simp only [Amat, Matrix.of_apply, matVec, triple, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
  ext j k
  rw [key, key, heq]

/-- `Amat` applied to a vector, in factored form. -/
theorem Amat_mulVec {κ₁ κ₂ κ₃ r : ℕ} (M₁ : Matrix (Fin κ₁) (Fin r) ℂ)
    (M₂ : Matrix (Fin κ₂) (Fin r) ℂ) (M₃ : Matrix (Fin κ₃) (Fin r) ℂ) (c : Fin κ₃ → ℂ)
    (v : Fin κ₂ → ℂ) :
    Amat M₁ M₂ M₃ c *ᵥ v = M₁ *ᵥ (fun i => matVec c M₃ i * matVec v M₂ i) := by
  funext j
  simp only [Amat, Matrix.mulVec, dotProduct, Matrix.of_apply, matVec, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  exact Finset.sum_congr rfl fun _ _ => by ring

/-! ## Linear-algebra facts -/

theorem mulVec_diagonal_ne_zero {n : ℕ} {D : Fin n → ℂ} (hD : ∀ i, D i ≠ 0) {u : Fin n → ℂ}
    (hu : u ≠ 0) : (Matrix.diagonal D) *ᵥ u ≠ 0 := by
  intro h
  apply hu
  funext i
  have := congrFun h i
  rw [Matrix.mulVec_diagonal] at this
  exact (mul_eq_zero.mp this).resolve_left (hD i)

theorem mulVec_ne_zero_of_linearIndependent {κ r : ℕ} {M : Matrix (Fin κ) (Fin r) ℂ}
    (hM : LinearIndependent ℂ M.col) {u : Fin r → ℂ} (hu : u ≠ 0) : M *ᵥ u ≠ 0 := by
  intro h
  apply hu
  have key : ∑ i, u i • M.col i = 0 := by
    funext j
    simpa [Finset.sum_apply, Matrix.mulVec, dotProduct, mul_comm] using congrFun h j
  funext i
  exact Fintype.linearIndependent_iff.mp hM u key i

/-- Corrected form of the brief's `transpose_mulVec_eq_zero_iff`: it needs linearly
independent **rows** of `M` (columns of `Mᵀ`). With independent columns it is false
(`M = (1,0)ᵀ`, `v = (0,1)`). -/
theorem transpose_mulVec_eq_zero_iff {κ r : ℕ} {M : Matrix (Fin κ) (Fin r) ℂ}
    (hM : LinearIndependent ℂ M.row) {v : Fin κ → ℂ} :
    Mᵀ *ᵥ v = 0 ↔ v = 0 := by
  have : Mᵀ *ᵥ v = matVec v M := by
    funext i
    simp [Matrix.mulVec, dotProduct, matVec, mul_comm]
  rw [this]
  exact matVec_eq_zero_iff_of_linearIndependent v M hM

/-- If `vᵀ` kills every column of `M` and the column spans of `M`, `N` agree, it kills `N`. -/
theorem matVec_eq_zero_of_span_eq {κ r : ℕ} {M N : Matrix (Fin κ) (Fin r) ℂ}
    (hspan : Submodule.span ℂ (Set.range M.col) = Submodule.span ℂ (Set.range N.col))
    {v : Fin κ → ℂ} (hv : matVec v M = 0) : matVec v N = 0 := by
  let f : (Fin κ → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun x => ∑ k, v k * x k
      map_add' := fun x y => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun a x => by
        simp [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring }
  have hle : Submodule.span ℂ (Set.range M.col) ≤ LinearMap.ker f := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact congrFun hv i
  funext i
  have : N.col i ∈ LinearMap.ker f := hle (hspan ▸ Submodule.subset_span ⟨i, rfl⟩)
  exact this

/-! ## The theorem -/

theorem matVec_c_N₃_ne_zero {κ₁ κ₂ κ₃ r : ℕ} {M₁ : Matrix (Fin κ₁) (Fin r) ℂ}
    {M₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {N₂ : Matrix (Fin κ₂) (Fin r) ℂ}
    {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (hM₁ : LinearIndependent ℂ M₁.col) (hM₂ : LinearIndependent ℂ M₂.col)
    (heq : triple M₁ M₂ M₃ = triple N₁ N₂ N₃) (c : Fin κ₃ → ℂ)
    (hc : ∀ i, matVec c M₃ i ≠ 0) :
    ∀ i, matVec c N₃ i ≠ 0 := by
  classical
  obtain ⟨hN₂, hspan⟩ := StageD3B.linearIndependent_second hM₁ hM₂ heq c hc
  intro i₀ h0
  obtain ⟨v, hv⟩ := exists_dual_vec hN₂ i₀
  -- N side: `A v = 0`
  have hN : Amat N₁ N₂ N₃ c *ᵥ v = 0 := by
    rw [Amat_mulVec]
    have : (fun i => matVec c N₃ i * matVec v N₂ i) = 0 := by
      funext i
      rw [hv]
      by_cases hi : i = i₀
      · subst hi; simp [h0]
      · simp [hi]
    rw [this, Matrix.mulVec_zero]
  -- M side: `M₂ᵀ v ≠ 0` via the span equality
  have hvM : matVec v M₂ ≠ 0 := by
    intro h
    have := congrFun (matVec_eq_zero_of_span_eq hspan h) i₀
    rw [hv] at this
    simp at this
  have hu : (fun i => matVec c M₃ i * matVec v M₂ i) ≠ 0 := by
    intro h
    apply hvM
    funext i
    exact (mul_eq_zero.mp (congrFun h i)).resolve_left (hc i)
  apply mulVec_ne_zero_of_linearIndependent hM₁ hu
  rw [← Amat_mulVec, Amat_eq_N heq, hN]

/-- Lemma 1, mode 1, fibre form, without the extra hypothesis `hcN`. -/
theorem lemma1_mode1' {κ₁ κ₂ κ₃ r : ℕ} {M₁ : Matrix (Fin κ₁) (Fin r) ℂ}
    {M₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {N₂ : Matrix (Fin κ₂) (Fin r) ℂ}
    {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (hM₁ : LinearIndependent ℂ M₁.col) (hM₂ : LinearIndependent ℂ M₂.col)
    (heq : triple M₁ M₂ M₃ = triple N₁ N₂ N₃) (c : Fin κ₃ → ℂ)
    (hc : ∀ i, matVec c M₃ i ≠ 0) :
    ∃ σ : Equiv.Perm (Fin r), ∀ I : Set (Fin r), Maximal (StageD.IsLine M₃.col) I →
      Submodule.span ℂ (M₁.col '' I) = Submodule.span ℂ (N₁.col '' (σ '' I)) :=
  StageD3B.lemma1_mode1 hM₁ hM₂ heq c hc (matVec_c_N₃_ne_zero hM₁ hM₂ heq c hc)

end Kruskal.StageD3C
