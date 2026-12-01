import Kruskal.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Rhodes' Corollary 2

Flatten the tensor in the first mode. Its slices span the outer products of
the second and third columns. Pairwise independence in the third mode makes
these the only rank-one lines in that span.
-/

noncomputable section

open Matrix BigOperators

namespace Kruskal

private theorem full_columns {κ r : ℕ} {M : Matrix (Fin κ) (Fin r) ℂ}
    (h : KRank M r) : LinearIndependent ℂ M.col := by
  have hu := h Finset.univ (by simp)
  exact hu.comp (fun i => ⟨i, Finset.mem_univ i⟩) (fun _ _ e => congrArg Subtype.val e)

/-- Extend a coordinate functional from the span of an independent family. -/
private theorem column_dual {ι V : Type*} [DecidableEq ι] [AddCommGroup V] [Module ℂ V]
    {v : ι → V} (h : LinearIndependent ℂ v) (i : ι) :
    ∃ f : V →ₗ[ℂ] ℂ, ∀ j, f (v j) = if j = i then 1 else 0 := by
  let p := Submodule.span ℂ (Set.range v)
  obtain ⟨f, hf⟩ := ((Finsupp.lapply i).comp h.repr).exists_extend
  refine ⟨f, fun j => ?_⟩
  let x : p := ⟨v j, Submodule.subset_span ⟨j, rfl⟩⟩
  have he := LinearMap.congr_fun hf x
  change f (v j) = h.repr x i at he
  rw [he, h.repr_eq_single j x rfl, Finsupp.single_apply]

private theorem third_columns {κ r : ℕ} (hr : 2 ≤ r) {M : Matrix (Fin κ) (Fin r) ℂ}
    (h : KRank M 2) :
    (∀ i, M.col i ≠ 0) ∧ (∀ i j, i ≠ j → ∀ a : ℂ, M.col i ≠ a • M.col j) := by
  classical
  have sep (i j : Fin r) (hij : i ≠ j) :
      ∃ f : (Fin κ → ℂ) →ₗ[ℂ] ℂ, f (M.col i) = 1 ∧ f (M.col j) = 0 := by
    let S : Finset (Fin r) := {i, j}
    let ii : S := ⟨i, by simp [S]⟩
    let jj : S := ⟨j, by simp [S]⟩
    obtain ⟨f, hf⟩ := column_dual (h S (Finset.card_pair hij)) ii
    have hji : jj ≠ ii := fun e => hij (congrArg Subtype.val e).symm
    exact ⟨f, by simpa using hf ii, by simpa [hji] using hf jj⟩
  constructor
  · intro i hi
    let := Fin.nontrivial_iff_two_le.mpr hr
    obtain ⟨j, hji⟩ := exists_ne i
    obtain ⟨f, hf, _⟩ := sep i j hji.symm
    simp [hi] at hf
  · intro i j hij a he
    obtain ⟨f, hi, hj⟩ := sep i j hij
    simp [he, hj] at hi

private def outer {α β : Type*} (x : α → ℂ) (y : β → ℂ) : α → β → ℂ :=
  fun k l => x k * y l

private theorem contract_triple {p q s r : ℕ}
    {A X : Matrix (Fin p) (Fin r) ℂ} {B Y : Matrix (Fin q) (Fin r) ℂ}
    {C Z : Matrix (Fin s) (Fin r) ℂ} (he : triple A B C = triple X Y Z)
    (f : (Fin p → ℂ) →ₗ[ℂ] ℂ) :
    ∑ i, f (A.col i) • outer (B.col i) (C.col i) =
      ∑ i, f (X.col i) • outer (Y.col i) (Z.col i) := by
  funext k l
  have hh : ∑ i, (B k i * C l i) • A.col i = ∑ i, (Y k i * Z l i) • X.col i := by
    funext j
    simpa [Finset.sum_apply, mul_comm, mul_left_comm, mul_assoc] using
      congrFun (congrFun (congrFun he j) k) l
  simpa [Finset.sum_apply, outer, mul_comm, mul_left_comm, mul_assoc] using congrArg f hh

private theorem contract_outer {α β ι : Type*} [Fintype ι]
    (x : α → ℂ) (y : β → ℂ) (u : ι → α → ℂ) (v : ι → β → ℂ) (a : ι → ℂ)
    (he : outer x y = ∑ i, a i • outer (u i) (v i)) (f : (α → ℂ) →ₗ[ℂ] ℂ) :
    f x • y = ∑ i, (a i * f (u i)) • v i := by
  funext l
  have hh : y l • x = ∑ i, (a i * v i l) • u i := by
    funext k
    simpa [Finset.sum_apply, outer, mul_comm, mul_left_comm, mul_assoc] using
      congrFun (congrFun he k) l
  simpa [Finset.sum_apply, mul_comm, mul_left_comm, mul_assoc] using congrArg f hh

private theorem outer_independent {α β ι : Type*} [Fintype ι]
    {u : ι → α → ℂ} {v : ι → β → ℂ} (hu : LinearIndependent ℂ u) (hv : ∀ i, v i ≠ 0) :
    LinearIndependent ℂ (fun i => outer (u i) (v i)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro a ha j
  obtain ⟨f, hf⟩ := column_dual hu j
  have hz : outer (0 : α → ℂ) (0 : β → ℂ) = ∑ i, a i • outer (u i) (v i) := by
    rw [ha]; funext k l; simp [outer]
  have hh := contract_outer _ _ _ _ _ hz f
  simp [hf, mul_ite, ite_smul] at hh
  exact (smul_eq_zero.mp hh.symm).resolve_right (hv j)

/-- Two families of the same length: if the span of the second contains the
independent first family, they are bases of the same subspace. -/
private theorem same_span {V ι : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Fintype ι]
    {v w : ι → V} (h : LinearIndependent ℂ v)
    (hle : Submodule.span ℂ (Set.range v) ≤ Submodule.span ℂ (Set.range w)) :
    Submodule.span ℂ (Set.range v) = Submodule.span ℂ (Set.range w) ∧
      LinearIndependent ℂ w := by
  have hm := Submodule.finrank_mono hle
  rw [finrank_span_eq_card h] at hm
  have hd := le_antisymm (finrank_range_le_card (R := ℂ) w) hm
  refine ⟨Submodule.eq_of_le_of_finrank_eq hle ((finrank_span_eq_card h).trans hd.symm), ?_⟩
  apply linearIndependent_iff_injective_fintypeLinearCombination.mpr
  apply LinearMap.ker_eq_bot.mp
  apply Submodule.finrank_eq_zero.mp
  have hr := (Fintype.linearCombination ℂ w).finrank_range_add_finrank_ker
  rw [Fintype.range_linearCombination, Module.finrank_pi] at hr
  change Module.finrank ℂ (Submodule.span ℂ (Set.range w)) = Fintype.card ι at hd
  omega

/-- Independence in the first mode lets us extract each outer product by
contracting the common tensor. A dimension count then gives equality of spans. -/
private theorem slice_spans {p q s r : ℕ}
    {A X : Matrix (Fin p) (Fin r) ℂ} {B Y : Matrix (Fin q) (Fin r) ℂ}
    {C Z : Matrix (Fin s) (Fin r) ℂ} (he : triple A B C = triple X Y Z)
    (hA : LinearIndependent ℂ A.col) (hB : LinearIndependent ℂ B.col)
    (hC : ∀ i, C.col i ≠ 0) :
    let w := fun i => outer (B.col i) (C.col i)
    let w' := fun i => outer (Y.col i) (Z.col i)
    Submodule.span ℂ (Set.range w) = Submodule.span ℂ (Set.range w') ∧
      LinearIndependent ℂ w' := by
  classical
  apply same_span (outer_independent hB hC)
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  obtain ⟨f, hf⟩ := column_dual hA j
  have hh := contract_triple he f
  simp [hf, ite_smul] at hh
  change outer (B.col j) (C.col j) ∈ Submodule.span ℂ _
  rw [hh]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The rank-one lines in this slice space are exactly its given generator
lines: extracting coordinate `i` forces `v i` to be proportional to `y`
whenever the coefficient at `i` is nonzero. -/
private theorem rank_one_line {α β ι : Type*} [Fintype ι]
    {u : ι → α → ℂ} {v : ι → β → ℂ} (hu : LinearIndependent ℂ u) (hv : ∀ i, v i ≠ 0)
    (hp : ∀ i j, i ≠ j → ∀ b : ℂ, v i ≠ b • v j)
    {x : α → ℂ} {y : β → ℂ} (hn : outer x y ≠ 0)
    (hm : outer x y ∈ Submodule.span ℂ (Set.range (fun i => outer (u i) (v i)))) :
    ∃ i, ∃ t : ℂ, t ≠ 0 ∧ outer x y = t • outer (u i) (v i) := by
  classical
  rw [← Fintype.range_linearCombination] at hm
  obtain ⟨a, he⟩ := hm
  rw [Fintype.linearCombination_apply] at he
  have supported (i : ι) (hi : a i ≠ 0) : ∃ b : ℂ, b ≠ 0 ∧ v i = b • y := by
    obtain ⟨f, hf⟩ := column_dual hu i
    have hh := contract_outer _ _ _ _ _ he.symm f
    simp [hf, mul_ite, ite_smul] at hh
    have eqv : v i = ((a i)⁻¹ * f x) • y := by
      rw [← smul_smul, hh, inv_smul_smul₀ hi]
    exact ⟨_, fun hb => hv i (by simpa [hb] using eqv), eqv⟩
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! hz
    exact hn (by simpa [hz] using he.symm)
  obtain ⟨b, hb, hbi⟩ := supported i hi
  have hz (j : ι) (hji : j ≠ i) : a j = 0 := by
    by_contra hj
    obtain ⟨c, _, hcj⟩ := supported j hj
    exact hp j i hji (c / b) (by rw [hbi, smul_smul, div_mul_cancel₀ _ hb, hcj])
  refine ⟨i, a i, hi, he.symm.trans ?_⟩
  exact Finset.sum_eq_single i (fun j _ hji => by simp [hz j hji]) (by simp)

/-- Independent generators cannot occupy the same line. For two equally
long families, a line matching is therefore a permutation. -/
private theorem permute_lines {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℂ V]
    {w w' : ι → V} (hw : LinearIndependent ℂ w')
    (hm : ∀ j, ∃ i, ∃ t : ℂ, t ≠ 0 ∧ w' j = t • w i) :
    ∃ (σ : Equiv.Perm ι) (t : ι → ℂ), (∀ i, t i ≠ 0) ∧ ∀ i, w' (σ i) = t i • w i := by
  classical
  choose g t ht he using hm
  have hinj : Function.Injective g := by
    intro j k hg
    by_contra hjk
    obtain ⟨f, hf⟩ := column_dual hw j
    have hj : t j * f (w (g k)) = 1 := by
      simpa [he j, hg] using hf j
    have hk : t k * f (w (g k)) = 0 := by
      simpa [he k, Ne.symm hjk] using hf k
    replace hk := (mul_eq_zero.mp hk).resolve_left (ht k)
    simp [hk] at hj
  let e := Equiv.ofBijective g ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  refine ⟨e.symm, fun i => t (e.symm i), fun i => ht _, fun i => ?_⟩
  simpa only [show g (e.symm i) = i from e.apply_symm_apply i] using he (e.symm i)

/-- Split a nonzero proportionality between outer products into scalar
proportionalities of their two factors. -/
private theorem split_outer {α β : Type*} {x u : α → ℂ} {y v : β → ℂ} {t : ℂ}
    (hu : u ≠ 0) (hv : v ≠ 0) (ht : t ≠ 0) (he : outer x y = t • outer u v) :
    ∃ b c : ℂ, b ≠ 0 ∧ c ≠ 0 ∧ b * c = t ∧ x = b • u ∧ y = c • v := by
  classical
  obtain ⟨k, huk⟩ : ∃ k, u k ≠ 0 := by by_contra! h; exact hu (funext h)
  obtain ⟨l, hvl⟩ : ∃ l, v l ≠ 0 := by by_contra! h; exact hv (funext h)
  have H (i : α) (j : β) : x i * y j = t * (u i * v j) := congrFun (congrFun he i) j
  have hn : x k * y l ≠ 0 := (H k l).symm ▸ mul_ne_zero ht (mul_ne_zero huk hvl)
  have hxk := (mul_ne_zero_iff.mp hn).1
  have hyl := (mul_ne_zero_iff.mp hn).2
  let b := t * v l / y l
  let c := t * u k / x k
  have hx (i : α) : x i = b * u i := by
    apply (mul_left_inj' hyl).mp
    rw [H, mul_right_comm, div_mul_cancel₀ _ hyl, mul_right_comm, mul_assoc]
  have hy (j : β) : y j = c * v j := by
    apply (mul_right_inj' hxk).mp
    rw [H, ← mul_assoc (x k), mul_comm (x k) c, div_mul_cancel₀ _ hxk, mul_assoc]
  refine ⟨b, c, div_ne_zero (mul_ne_zero ht hvl) hyl, div_ne_zero (mul_ne_zero ht huk) hxk,
    ?_, funext hx, funext hy⟩
  apply (mul_left_inj' (mul_ne_zero huk hvl)).mp
  calc b * c * (u k * v l) = (b * u k) * (c * v l) := by ac_rfl
       _ = t * (u k * v l) := by rw [← hx, ← hy, H]

/-- **Rhodes, Corollary 2.** With two full-column-rank factors and a third
factor of K-rank at least two, the triple product is essentially unique. -/
theorem corollary2_proof {κ₁ κ₂ κ₃ r : ℕ} (hr : 2 ≤ r)
    (M₁ : Matrix (Fin κ₁) (Fin r) ℂ) (M₂ : Matrix (Fin κ₂) (Fin r) ℂ)
    (M₃ : Matrix (Fin κ₃) (Fin r) ℂ) (N₁ : Matrix (Fin κ₁) (Fin r) ℂ)
    (N₂ : Matrix (Fin κ₂) (Fin r) ℂ) (N₃ : Matrix (Fin κ₃) (Fin r) ℂ)
    (h : IsType M₁ M₂ M₃ 0 0 (r - 2))
    (heq : triple M₁ M₂ M₃ = triple N₁ N₂ N₃) :
    EssentiallyEqual M₁ M₂ M₃ N₁ N₂ N₃ := by
  classical
  obtain ⟨h₁, h₂, h₃⟩ := h
  have hA := full_columns (by simpa using h₁)
  have hB := full_columns (by simpa using h₂)
  rw [show r - (r - 2) = 2 by omega] at h₃
  obtain ⟨hC, hp⟩ := third_columns hr h₃
  let w := fun i => outer (M₂.col i) (M₃.col i)
  let w' := fun i => outer (N₂.col i) (N₃.col i)
  obtain ⟨hs, hw'⟩ := slice_spans heq hA hB hC
  have line (j : Fin r) : ∃ i, ∃ t : ℂ, t ≠ 0 ∧ w' j = t • w i := by
    apply rank_one_line hB hC hp (hw'.ne_zero j)
    rw [hs]
    exact Submodule.subset_span ⟨j, rfl⟩
  obtain ⟨σ, t, ht, he⟩ := permute_lines (w := w) (w' := w') hw' line
  choose b c hb hc hbc h₂' h₃' using fun i => split_outer (hB.ne_zero i) (hC i) (ht i) (he i)
  have hw : LinearIndependent ℂ w := outer_independent hB hC
  have coeff (j : Fin κ₁) : (fun i => M₁ j i) = fun i => N₁ j (σ i) * t i := by
    apply (linearIndependent_iff_injective_fintypeLinearCombination.mp hw)
    simp only [Fintype.linearCombination_apply]
    calc ∑ i, M₁ j i • w i = ∑ i, N₁ j i • w' i := contract_triple heq (LinearMap.proj j)
         _ = ∑ i, N₁ j (σ i) • w' (σ i) := (Equiv.sum_comp σ (fun i => N₁ j i • w' i)).symm
         _ = ∑ i, (N₁ j (σ i) * t i) • w i := by simp only [he, smul_smul]
  refine ⟨σ, fun i => (t i)⁻¹, b, c, fun i => inv_ne_zero (ht i), hb, hc, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [mul_assoc, hbc i, inv_mul_cancel₀ (ht i)]
  · intro j i
    rw [show M₁ j i = N₁ j (σ i) * t i from congrFun (coeff j) i, mul_assoc,
      mul_inv_cancel₀ (ht i), mul_one]
  · intro k i
    simpa [mul_comm] using congrFun (h₂' i) k
  · intro l i
    simpa [mul_comm] using congrFun (h₃' i) l

end Kruskal
