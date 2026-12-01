import Kruskal.Lemma1
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Stage D3b: Lemma 1 assembly

Column spans transfer (`linearIndependent_first`, `linearIndependent_second`) and
Lemma 1, mode 1, in fibre form (`lemma1_mode1`, with the extra hypothesis `hcN`).
Not imported by `Kruskal.lean`.
-/

open Matrix BigOperators

namespace Kruskal.StageD3B

open StageD3

theorem triple_swap {κ₁ κ₂ κ₃ r : ℕ} (M₁ : Matrix (Fin κ₁) (Fin r) ℂ)
    (M₂ : Matrix (Fin κ₂) (Fin r) ℂ) (M₃ : Matrix (Fin κ₃) (Fin r) ℂ) :
    triple M₁ M₂ M₃ = fun j k l => triple M₂ M₁ M₃ k j l := by
  funext j k l
  simp only [triple]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem linearIndependent_first {κ₁ κ₂ κ₃ r : ℕ} {M₁ : Matrix (Fin κ₁) (Fin r) ℂ}
    {M₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {N₂ : Matrix (Fin κ₂) (Fin r) ℂ}
    {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (hM₁ : LinearIndependent ℂ M₁.col) (hM₂ : LinearIndependent ℂ M₂.col)
    (heq : triple M₁ M₂ M₃ = triple N₁ N₂ N₃) (c : Fin κ₃ → ℂ)
    (hc : ∀ i, matVec c M₃ i ≠ 0) :
    LinearIndependent ℂ N₁.col ∧
      Submodule.span ℂ (Set.range M₁.col) = Submodule.span ℂ (Set.range N₁.col) := by
  have hle : Submodule.span ℂ (Set.range M₁.col) ≤ Submodule.span ℂ (Set.range N₁.col) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    obtain ⟨v, hv⟩ := exists_dual_vec hM₂ j
    have hM : act₂₃ (triple M₁ M₂ M₃) c v = matVec c M₃ j • M₁.col j := by
      rw [act₂₃_triple]
      simp only [hv, mul_ite, mul_one, mul_zero, ite_smul, zero_smul]
      simp
    have hcol : M₁.col j = (matVec c M₃ j)⁻¹ • act₂₃ (triple N₁ N₂ N₃) c v := by
      rw [← heq, hM, smul_smul, inv_mul_cancel₀ (hc j), one_smul]
    rw [SetLike.mem_coe, hcol, act₂₃_triple]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => ?_)
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hMr : Module.finrank ℂ (Submodule.span ℂ (Set.range M₁.col)) = r := by
    rw [finrank_span_eq_card hM₁, Fintype.card_fin]
  have hNle : Module.finrank ℂ (Submodule.span ℂ (Set.range N₁.col)) ≤ r := by
    have := finrank_range_le_card (R := ℂ) (b := N₁.col)
    simpa [Set.finrank] using this
  have hNr : Module.finrank ℂ (Submodule.span ℂ (Set.range N₁.col)) = r :=
    le_antisymm hNle (hMr.symm.le.trans (Submodule.finrank_mono hle))
  refine ⟨?_, Submodule.eq_of_le_of_finrank_eq hle (hMr.trans hNr.symm)⟩
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
  exact hNr.symm

theorem linearIndependent_second {κ₁ κ₂ κ₃ r : ℕ} {M₁ : Matrix (Fin κ₁) (Fin r) ℂ}
    {M₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {N₂ : Matrix (Fin κ₂) (Fin r) ℂ}
    {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (hM₁ : LinearIndependent ℂ M₁.col) (hM₂ : LinearIndependent ℂ M₂.col)
    (heq : triple M₁ M₂ M₃ = triple N₁ N₂ N₃) (c : Fin κ₃ → ℂ)
    (hc : ∀ i, matVec c M₃ i ≠ 0) :
    LinearIndependent ℂ N₂.col ∧
      Submodule.span ℂ (Set.range M₂.col) = Submodule.span ℂ (Set.range N₂.col) := by
  have heq' : triple M₂ M₁ M₃ = triple N₂ N₁ N₃ := by
    funext k j l
    have h := congrFun (congrFun (congrFun heq j) k) l
    rw [triple_swap M₁, triple_swap N₁] at h
    exact h
  exact linearIndependent_first hM₂ hM₁ heq' c hc

/-- Lemma 1, mode 1, fibre form. `hcN` (zero-freeness of `cᵀN₃`) is an explicit extra
hypothesis: in the paper it follows from a rank argument not yet formalised. -/
theorem lemma1_mode1 {κ₁ κ₂ κ₃ r : ℕ} {M₁ : Matrix (Fin κ₁) (Fin r) ℂ}
    {M₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {N₂ : Matrix (Fin κ₂) (Fin r) ℂ}
    {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (hM₁ : LinearIndependent ℂ M₁.col) (hM₂ : LinearIndependent ℂ M₂.col)
    (heq : triple M₁ M₂ M₃ = triple N₁ N₂ N₃) (c : Fin κ₃ → ℂ)
    (hc : ∀ i, matVec c M₃ i ≠ 0) (hcN : ∀ i, matVec c N₃ i ≠ 0) :
    ∃ σ : Equiv.Perm (Fin r), ∀ I : Set (Fin r), Maximal (StageD.IsLine M₃.col) I →
      Submodule.span ℂ (M₁.col '' I) = Submodule.span ℂ (N₁.col '' (σ '' I)) := by
  classical
  have hN₁ := (linearIndependent_first hM₁ hM₂ heq c hc).1
  have hN₂ := (linearIndependent_second hM₁ hM₂ heq c hc).1
  have hle : ∀ x, Submodule.span ℂ (M₁.col '' {i | StageD.label c M₃ i = x}) ≤
      Submodule.span ℂ (N₁.col '' {i | StageD.label c N₃ i = x}) :=
    fun x => span_fiber_le heq hM₂ hN₁ c hc x
  have hge : ∀ x, Submodule.span ℂ (N₁.col '' {i | StageD.label c N₃ i = x}) ≤
      Submodule.span ℂ (M₁.col '' {i | StageD.label c M₃ i = x}) :=
    fun x => span_fiber_le heq.symm hN₂ hM₁ c hcN x
  obtain ⟨-, hcard⟩ := StageD.fiber_span_eq hM₁ hN₁ hle
  obtain ⟨σ, hσ⟩ := StageD.exists_perm_of_fiber_card hcard
  refine ⟨σ, fun I hI => ?_⟩
  obtain ⟨j, rfl⟩ := (StageD.maximal_isLine_iff hc I).1 hI
  have h1 : {i | StageD.label c M₃ j = StageD.label c M₃ i} =
      {i | StageD.label c M₃ i = StageD.label c M₃ j} := by
    ext i; exact eq_comm
  have h2 : σ '' {i | StageD.label c M₃ i = StageD.label c M₃ j} =
      {k | StageD.label c N₃ k = StageD.label c M₃ j} := by
    ext k
    constructor
    · rintro ⟨i, hi, rfl⟩
      show StageD.label c N₃ (σ i) = _
      rw [hσ]; exact hi
    · intro hk
      refine ⟨σ.symm k, ?_, σ.apply_symm_apply k⟩
      show StageD.label c M₃ (σ.symm k) = _
      rw [← hσ, σ.apply_symm_apply]; exact hk
  rw [h1, h2]
  exact le_antisymm (hle _) (hge _)

end Kruskal.StageD3B
