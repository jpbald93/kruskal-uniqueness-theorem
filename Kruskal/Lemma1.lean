import Kruskal.IndexSet
import Kruskal.Hyperplane

/-!
# Stage D3a: Lemma 1, the algebraic core

The contraction `act₂₃`, dual vectors, and the two eigen-label lemmas.
Not imported by `Kruskal.lean`.
-/

open Matrix BigOperators

namespace Kruskal.StageD3

/-! ## D3a.1 the contraction -/

/-- Contract the second and third slots of a 3-tensor against `v` and `w`. -/
def act₂₃ {κ₁ κ₂ κ₃ : ℕ} (T : Fin κ₁ → Fin κ₂ → Fin κ₃ → ℂ) (w : Fin κ₃ → ℂ)
    (v : Fin κ₂ → ℂ) : Fin κ₁ → ℂ :=
  fun j => ∑ k, ∑ l, T j k l * v k * w l

theorem act₂₃_triple {κ₁ κ₂ κ₃ r : ℕ} (M₁ : Matrix (Fin κ₁) (Fin r) ℂ)
    (M₂ : Matrix (Fin κ₂) (Fin r) ℂ) (M₃ : Matrix (Fin κ₃) (Fin r) ℂ)
    (w : Fin κ₃ → ℂ) (v : Fin κ₂ → ℂ) :
    act₂₃ (triple M₁ M₂ M₃) w v = ∑ i, (matVec w M₃ i * matVec v M₂ i) • M₁.col i := by
  funext j
  simp only [act₂₃, triple, matVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.col_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_lhs => enter [2, y]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_rhs => enter [2, c]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem act₂₃_congr {κ₁ κ₂ κ₃ : ℕ} {T S : Fin κ₁ → Fin κ₂ → Fin κ₃ → ℂ} (h : T = S)
    (w : Fin κ₃ → ℂ) (v : Fin κ₂ → ℂ) : act₂₃ T w v = act₂₃ S w v := by
  rw [h]

theorem act₂₃_single {κ₁ κ₂ κ₃ : ℕ} (T : Fin κ₁ → Fin κ₂ → Fin κ₃ → ℂ) (l : Fin κ₃)
    (v : Fin κ₂ → ℂ) :
    act₂₃ T (Pi.single l 1) v = fun j => ∑ k, T j k l * v k := by
  funext j
  simp [act₂₃, Pi.single_apply]

theorem matVec_single {κ r : ℕ} (M : Matrix (Fin κ) (Fin r) ℂ) (l : Fin κ) (i : Fin r) :
    matVec (Pi.single l 1) M i = M l i := by
  simp [matVec, Pi.single_apply]

/-! ## D3a.2 dual vectors -/

/-- Copy of the private `column_dual` from `Kruskal/Corollary2.lean`. -/
theorem column_dual' {ι V : Type*} [DecidableEq ι] [AddCommGroup V] [Module ℂ V]
    {v : ι → V} (h : LinearIndependent ℂ v) (i : ι) :
    ∃ f : V →ₗ[ℂ] ℂ, ∀ j, f (v j) = if j = i then 1 else 0 := by
  let p := Submodule.span ℂ (Set.range v)
  obtain ⟨f, hf⟩ := ((Finsupp.lapply i).comp h.repr).exists_extend
  refine ⟨f, fun j => ?_⟩
  let x : p := ⟨v j, Submodule.subset_span ⟨j, rfl⟩⟩
  have he := LinearMap.congr_fun hf x
  change f (v j) = h.repr x i at he
  rw [he, h.repr_eq_single j x rfl, Finsupp.single_apply]

theorem exists_dual_vec {κ r : ℕ} {M : Matrix (Fin κ) (Fin r) ℂ}
    (hM : LinearIndependent ℂ M.col) (j : Fin r) :
    ∃ v : Fin κ → ℂ, ∀ i, matVec v M i = if i = j then 1 else 0 := by
  obtain ⟨f, hf⟩ := column_dual' hM j
  refine ⟨fun k => f (Pi.single k 1), fun i => ?_⟩
  rw [← hf i]
  have hcol : M.col i = ∑ k, M k i • (Pi.single k 1 : Fin κ → ℂ) := by
    funext m
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hcol, map_sum]
  simp only [matVec, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-! ## D3a.3 the eigen-label lemmas -/

theorem eig_of_label {κ₁ κ₂ κ₃ r : ℕ} {M₁ : Matrix (Fin κ₁) (Fin r) ℂ}
    {M₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (hM₂ : LinearIndependent ℂ M₂.col) (c : Fin κ₃ → ℂ) (hc : ∀ i, matVec c M₃ i ≠ 0)
    (j : Fin r) :
    ∃ v : Fin κ₂ → ℂ,
      (∀ l, act₂₃ (triple M₁ M₂ M₃) (Pi.single l 1) v
             = StageD.label c M₃ j l • act₂₃ (triple M₁ M₂ M₃) c v) ∧
      act₂₃ (triple M₁ M₂ M₃) c v = matVec c M₃ j • M₁.col j := by
  obtain ⟨v, hv⟩ := exists_dual_vec hM₂ j
  have key : ∀ w, act₂₃ (triple M₁ M₂ M₃) w v = matVec w M₃ j • M₁.col j := by
    intro w
    rw [act₂₃_triple]
    simp only [hv, mul_ite, mul_one, mul_zero, ite_smul, zero_smul]
    simp
  refine ⟨v, fun l => ?_, key c⟩
  rw [key, key, matVec_single, smul_smul]
  congr 1
  simp only [StageD.label, Pi.smul_apply, Matrix.col_apply, smul_eq_mul]
  rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ (hc j), one_mul]

theorem mem_span_fiber_of_eig {κ₁ κ₂ κ₃ r : ℕ} {N₁ : Matrix (Fin κ₁) (Fin r) ℂ}
    {N₂ : Matrix (Fin κ₂) (Fin r) ℂ} {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (hN₁ : LinearIndependent ℂ N₁.col) (c lam : Fin κ₃ → ℂ) {v : Fin κ₂ → ℂ}
    (hv : ∀ l, act₂₃ (triple N₁ N₂ N₃) (Pi.single l 1) v
                = lam l • act₂₃ (triple N₁ N₂ N₃) c v) :
    act₂₃ (triple N₁ N₂ N₃) c v ∈
      Submodule.span ℂ (N₁.col '' {i | StageD.label c N₃ i = lam}) := by
  set d' := matVec c N₃
  set b := matVec v N₂
  have hzero : ∀ l i, (N₃ l i - lam l * d' i) * b i = 0 := by
    intro l
    have h := hv l
    rw [act₂₃_triple, act₂₃_triple, Finset.smul_sum] at h
    have h0 : ∑ i, ((N₃ l i - lam l * d' i) * b i) • N₁.col i = 0 := by
      have : ∑ i, ((N₃ l i - lam l * d' i) * b i) • N₁.col i =
          ∑ i, (matVec (Pi.single l 1) N₃ i * b i) • N₁.col i -
            ∑ i, lam l • ((d' i * b i) • N₁.col i) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [matVec_single, smul_smul, ← sub_smul]
        congr 1
        ring
      rw [this, h, sub_self]
    exact Fintype.linearIndependent_iff.mp hN₁ _ h0
  rw [act₂₃_triple]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hdb : d' i * b i = 0
  · rw [hdb, zero_smul]; exact Submodule.zero_mem _
  · obtain ⟨hd, hb⟩ := mul_ne_zero_iff.mp hdb
    apply Submodule.smul_mem
    apply Submodule.subset_span
    refine ⟨i, ?_, rfl⟩
    have hl : ∀ l, N₃ l i = lam l * d' i := fun l =>
      sub_eq_zero.mp ((mul_eq_zero.mp (hzero l i)).resolve_right hb)
    show StageD.label c N₃ i = lam
    funext l
    simp only [StageD.label, Pi.smul_apply, Matrix.col_apply, smul_eq_mul]
    change (d' i)⁻¹ * N₃ l i = lam l
    rw [hl l, mul_comm (lam l), ← mul_assoc, inv_mul_cancel₀ hd, one_mul]

/-! ## D3a.4 fibre-span inclusion -/

theorem span_fiber_le {κ₁ κ₂ κ₃ r : ℕ} {M₁ N₁ : Matrix (Fin κ₁) (Fin r) ℂ}
    {M₂ N₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (heq : triple M₁ M₂ M₃ = triple N₁ N₂ N₃)
    (hM₂ : LinearIndependent ℂ M₂.col) (hN₁ : LinearIndependent ℂ N₁.col)
    (c : Fin κ₃ → ℂ) (hc : ∀ i, matVec c M₃ i ≠ 0) (lam : Fin κ₃ → ℂ) :
    Submodule.span ℂ (M₁.col '' {i | StageD.label c M₃ i = lam}) ≤
      Submodule.span ℂ (N₁.col '' {i | StageD.label c N₃ i = lam}) := by
  rw [Submodule.span_le]
  rintro _ ⟨j, hj, rfl⟩
  obtain ⟨v, hv1, hv2⟩ := eig_of_label (M₁ := M₁) hM₂ c hc j
  have hj' : StageD.label c M₃ j = lam := hj
  rw [hj', heq] at hv1
  rw [heq] at hv2
  have hmem := mem_span_fiber_of_eig hN₁ c lam hv1
  have hcol : M₁.col j = (matVec c M₃ j)⁻¹ • act₂₃ (triple N₁ N₂ N₃) c v := by
    rw [hv2, smul_smul, inv_mul_cancel₀ (hc j), one_smul]
  rw [SetLike.mem_coe, hcol]
  exact Submodule.smul_mem _ _ hmem

end Kruskal.StageD3
