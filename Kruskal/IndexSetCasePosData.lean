import Kruskal.IndexSetCasePosSetup

/-!
# Stage D10B: the `a₁ ≥ 1` construction, with `S` avoiding two independent columns of `Π₃M₃`

Same existential as `StageD10.exists_index_set_casePos_stage`, but `S = S₁ ∪ S₂` is chosen
inside `univ \ {x, y}` where `Π₃M₃` has columns `x, y` with `col x ≠ 0` and
`col y ∉ span {col x}` (rhodes.txt: "S excludes at least two indices of independent columns of
Π₃M₃").  The small line then follows from `StageD4.exists_small_fiber` without any bound
`finrank W ≤ a₃`.

Not imported by `Kruskal.lean`.
-/

open Matrix BigOperators

namespace Kruskal.StageD10G

open StageD6

/-- Rank–nullity: `Π₃M₃` has two independent columns (pair form: `col x ≠ 0`,
`col y ∉ span {col x}`). -/
theorem exists_pair {κ₃ r : ℕ} {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (P₃ : Matrix (Fin κ₃) (Fin κ₃) ℂ) (W : Submodule ℂ (Fin κ₃ → ℂ))
    (hP₃ : ∀ v, P₃ *ᵥ v = 0 ↔ v ∈ W)
    (hK : KRank M₃ (Module.finrank ℂ W + 2)) (hr : Module.finrank ℂ W + 2 ≤ r) :
    ∃ x y : Fin r, (mulRow P₃ M₃).col x ≠ 0 ∧
      (mulRow P₃ M₃).col y ∉ Submodule.span ℂ {(mulRow P₃ M₃).col x} := by
  classical
  set A := mulRow P₃ M₃
  -- rank of `Π₃M₃` is at least 2
  obtain ⟨X, -, hX⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin r)))
      (n := Module.finrank ℂ W + 2) (by rw [Finset.card_univ, Fintype.card_fin]; exact hr)
  have hdim : Module.finrank ℂ (Submodule.span ℂ (M₃.col '' (X : Set (Fin r))))
      = Module.finrank ℂ W + 2 :=
    hX ▸ StageD5.finrank_span_cols_of_independent X (hK X hX)
  have hmap : (Submodule.span ℂ (M₃.col '' (X : Set (Fin r)))).map P₃.mulVecLin ≤
      Submodule.span ℂ (A.col '' Set.univ) := by
    rw [← StageD7.span_mulRow_image]
    exact Submodule.span_mono (Set.image_mono (Set.subset_univ _))
  have h1 := Submodule.finrank_mono hmap
  have hker : LinearMap.ker P₃.mulVecLin = W := by
    ext v; simp [hP₃]
  have h2 := StageD8.finrank_le_map_add_ker P₃.mulVecLin
    (Submodule.span ℂ (M₃.col '' (X : Set (Fin r))))
  rw [hker] at h2
  have hge : 2 ≤ Module.finrank ℂ (Submodule.span ℂ (A.col '' Set.univ)) := by omega
  by_contra hcon
  push Not at hcon
  by_cases hall : ∀ i, A.col i = 0
  · have : Submodule.span ℂ (A.col '' Set.univ) = ⊥ := by
      rw [Submodule.span_eq_bot]
      rintro _ ⟨i, -, rfl⟩; exact hall i
    rw [this, finrank_bot] at hge; omega
  · push Not at hall
    obtain ⟨x, hx⟩ := hall
    have hle : Submodule.span ℂ (A.col '' Set.univ) ≤ Submodule.span ℂ {A.col x} := by
      rw [Submodule.span_le]
      rintro _ ⟨i, -, rfl⟩; exact hcon x i hx
    have := Submodule.finrank_mono hle
    rw [finrank_span_singleton hx] at this
    omega

/-- The small line from a non-parallel pair inside `T`. -/
theorem small_line {κ₃ r a₂ a₃ : ℕ} {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (P₃ : Matrix (Fin κ₃) (Fin κ₃) ℂ) (T : Finset (Fin r)) (hT : T.card = a₃ + 2) (ha₂ : 1 ≤ a₂)
    (hnz : ∀ a, (subCols (mulRow P₃ M₃) T).col a ≠ 0)
    (x : Fin r) (hxT : x ∈ T) (y : Fin r) (hyT : y ∈ T)
    (hy : (mulRow P₃ M₃).col y ∉ Submodule.span ℂ {(mulRow P₃ M₃).col x}) :
    ∃ I : Set (Fin T.card), Maximal (StageD.IsLine (subCols (mulRow P₃ M₃) T).col) I ∧
      2 * I.ncard ≤ a₃ + 2 ∧ I.ncard ≤ a₂ + a₃ := by
  classical
  set A := subCols (mulRow P₃ M₃) T
  obtain ⟨c, hc⟩ := Hyperplane.exists_contract_ne_zero A hnz
  have hc' : ∀ i, matVec c A i ≠ 0 := hc
  have hnp : ∃ a ∈ (Finset.univ : Finset (Fin T.card)), ∃ b ∈ (Finset.univ : Finset (Fin T.card)),
      StageD.label c A a ≠ StageD.label c A b := by
    refine ⟨T.equivFin ⟨x, hxT⟩, Finset.mem_univ _, T.equivFin ⟨y, hyT⟩, Finset.mem_univ _, ?_⟩
    intro hl
    apply hy
    have hxa : A.col (T.equivFin ⟨x, hxT⟩) = (mulRow P₃ M₃).col x := by
      simp [A, StageD7.subCols_col]
    have hya : A.col (T.equivFin ⟨y, hyT⟩) = (mulRow P₃ M₃).col y := by
      simp [A, StageD7.subCols_col]
    rw [← hxa, ← hya]
    set a := T.equivFin ⟨x, hxT⟩
    set b := T.equivFin ⟨y, hyT⟩
    unfold StageD.label at hl
    have hb := hc' b
    have : A.col b = (matVec c A b * (matVec c A a)⁻¹) • A.col a := by
      rw [mul_smul, hl, smul_smul, mul_inv_cancel₀ hb, one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  obtain ⟨x, -, hx⟩ := StageD4.exists_small_fiber Finset.univ (StageD.label c A) hnp
  refine ⟨{i | StageD.label c A x = StageD.label c A i},
    (StageD.maximal_isLine_iff hc' _).2 ⟨x, rfl⟩, ?_⟩
  have hcard : ({i | StageD.label c A x = StageD.label c A i} : Set (Fin T.card)).ncard =
      (Finset.univ.filter fun i => StageD.label c A i = StageD.label c A x).card := by
    rw [Set.ncard_eq_toFinset_card']
    congr 1
    ext i; simp [eq_comm]
  rw [hcard]
  simp only [Finset.card_univ, Fintype.card_fin] at hx
  omega

theorem exists_index_set_casePos_stage3 {κ₁ κ₂ κ₃ r a₁ a₂ a₃ : ℕ}
    {M₁ : Matrix (Fin κ₁) (Fin r) ℂ} {M₂ : Matrix (Fin κ₂) (Fin r) ℂ}
    {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {N₂ : Matrix (Fin κ₂) (Fin r) ℂ}
    {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (h : IsType M₁ M₂ M₃ a₁ a₂ a₃) (hsum : a₁ + a₂ + a₃ = r - 2)
    (h12 : a₁ ≤ a₂) (h23 : a₂ ≤ a₃) (ha₂ : 1 ≤ a₂) (ha : 1 ≤ a₁)
    (heq : triple M₁ M₂ M₃ = triple N₁ N₂ N₃) :
    ∃ (P₁ : Matrix (Fin κ₁) (Fin κ₁) ℂ) (P₂ : Matrix (Fin κ₂) (Fin κ₂) ℂ)
      (P₃ : Matrix (Fin κ₃) (Fin κ₃) ℂ) (S₁ S₂ : Finset (Fin r)) (T U : Finset (Fin r))
      (σ : Fin T.card ≃ Fin U.card),
      S₁.card = a₂ ∧ S₂.card = a₁ ∧ Disjoint S₁ S₂ ∧
      T = Finset.univ \ (S₁ ∪ S₂) ∧ T.card = a₃ + 2 ∧ U.card = a₃ + 2 ∧
      (∀ i : Fin r, i ∉ U → (i : ℕ) < a₁ + a₂) ∧
      (∀ i : Fin r, i ∉ U → P₃ *ᵥ N₃.col i = 0) ∧
      (∀ v, P₁ *ᵥ v = 0 ↔ v ∈ Submodule.span ℂ (M₁.col '' (S₁ : Set (Fin r)))) ∧
      (∀ v, P₂ *ᵥ v = 0 ↔ v ∈ Submodule.span ℂ (M₂.col '' (S₂ : Set (Fin r)))) ∧
      (∀ a, (subCols (mulRow P₃ M₃) T).col a ≠ 0) ∧
      (∀ I : Set (Fin T.card), Maximal (StageD.IsLine (subCols (mulRow P₃ M₃) T).col) I →
        Submodule.span ℂ ((subCols (mulRow P₁ M₁) T).col '' I)
          = Submodule.span ℂ ((subCols (mulRow P₁ N₁) U).col '' (σ '' I))) ∧
      (∃ I : Set (Fin T.card), Maximal (StageD.IsLine (subCols (mulRow P₃ M₃) T).col) I ∧
        2 * I.ncard ≤ a₃ + 2 ∧ I.ncard ≤ a₂ + a₃) := by
  classical
  obtain ⟨hK₁, hK₂, hK₃⟩ := h
  have hr : 2 ≤ r := by omega
  -- Π₃: kernel = span of the first `a₁ + a₂` columns of `N₃`
  set L : Finset (Fin r) := Finset.univ.filter fun i : Fin r => (i : ℕ) < a₁ + a₂ with hL
  obtain ⟨P₃, hP₃⟩ := StageD5.exists_matrix_ker_span_cols N₃ L
  have hNloc : ∀ i : Fin r, (i : ℕ) < a₁ + a₂ → P₃ *ᵥ N₃.col i = 0 := fun i hi =>
    (hP₃ _).2 (Submodule.subset_span ⟨i, by simpa [L] using hi, rfl⟩)
  have hLc : L.card = a₁ + a₂ := by
    simp only [L, Fin.card_filter_val_lt]; omega
  set W := Submodule.span ℂ (N₃.col '' (L : Set (Fin r)))
  have hm : Module.finrank ℂ W ≤ a₁ + a₂ := hLc ▸ StageD8.finrank_span_cols_le N₃ L
  have hK₃' : KRank M₃ (Module.finrank ℂ W + 2) := StageD8.krank_mono hK₃ (by omega) (by omega)
  -- Z and the split
  set Z := Finset.univ.filter fun i => (mulRow P₃ M₃).col i = 0
  have hZ : Z.card ≤ a₁ + a₂ :=
    (StageD5.card_zero_cols_le P₃ W hP₃ rfl hK₃' (by omega)).trans hm
  -- (1) an independent pair of columns of `Π₃M₃`
  obtain ⟨x, y, hx0, hy⟩ := exists_pair P₃ W hP₃ hK₃' (by omega)
  have hy0 : (mulRow P₃ M₃).col y ≠ 0 := fun h0 =>
    hy (h0 ▸ Submodule.zero_mem _)
  have hxy : x ≠ y := by
    rintro rfl; exact hy (Submodule.mem_span_singleton_self _)
  -- (2) `S` avoids the pair
  have hZxy : Z ⊆ Finset.univ \ {x, y} := by
    intro i hi
    simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_or]
    exact ⟨fun h' => hx0 (h' ▸ hi), fun h' => hy0 (h' ▸ hi)⟩
  have hcxy : (Finset.univ \ ({x, y} : Finset (Fin r))).card = r - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hxy]
  obtain ⟨S, hZS', hSxy, hS⟩ := Finset.exists_subsuperset_card_eq hZxy hZ (by omega)
  obtain ⟨S₁, hS₁S, hS₁⟩ := Finset.exists_subset_card_eq (s := S) (n := a₂) (by omega)
  set S₂ := S \ S₁ with hS₂def
  have hd : Disjoint S₁ S₂ := Finset.disjoint_sdiff
  have hS₂ : S₂.card = a₁ := by rw [Finset.card_sdiff_of_subset hS₁S]; omega
  have hSU : S₁ ∪ S₂ = S := Finset.union_sdiff_of_subset hS₁S
  have hZS : Z ⊆ S₁ ∪ S₂ := hSU ▸ hZS'
  obtain ⟨P₁, hP₁⟩ := StageD5.exists_matrix_ker_span_cols M₁ S₁
  obtain ⟨P₂, hP₂⟩ := StageD5.exists_matrix_ker_span_cols M₂ S₂
  set T := Finset.univ \ (S₁ ∪ S₂) with hTdef
  set U := Finset.univ \ L with hUdef
  have hSc : (S₁ ∪ S₂).card = a₁ + a₂ := by
    rw [Finset.card_union_of_disjoint hd]; omega
  have hT : T.card = a₃ + 2 := StageD4.card_compl_split hr hsum hSc
  have hU : U.card = a₃ + 2 := StageD4.card_compl_split hr hsum hLc
  have hnz : ∀ i ∈ T, (mulRow P₃ M₃).col i ≠ 0 := by
    intro i hi h0
    have : i ∈ S₁ ∪ S₂ := hZS (by simp [Z, h0])
    simp [T] at hi
    rcases Finset.mem_union.1 this with h' | h'
    · exact hi.1 h'
    · exact hi.2 h'
  have hd₁ : Disjoint S₁ T := by
    rw [Finset.disjoint_left]; intro i hi hiT
    simp [T] at hiT; exact hiT.1 hi
  have hd₂ : Disjoint S₂ T := by
    rw [Finset.disjoint_left]; intro i hi hiT
    simp [T] at hiT; exact hiT.2 hi
  have hI₁ : LinearIndependent ℂ (fun i : T => (mulRow P₁ M₁).col (i : Fin r)) :=
    StageD4.proj_cols_independent (a₁ := a₁) (a₂ := a₂) P₁ S₁ T hK₁ hS₁ (by omega) hd₁ hP₁
  have hI₂ : LinearIndependent ℂ (fun i : T => (mulRow P₂ M₂).col (i : Fin r)) :=
    StageD4.proj_cols_independent (a₁ := a₂) (a₂ := a₁) P₂ S₂ T hK₂ hS₂ (by omega) hd₂ hP₂
  have hz₁ : ∀ i ∈ S₁, P₁ *ᵥ M₁.col i = 0 := fun i hi =>
    (hP₁ _).2 (Submodule.subset_span ⟨i, hi, rfl⟩)
  have hz₂ : ∀ i ∈ S₂, P₂ *ᵥ M₂.col i = 0 := fun i hi =>
    (hP₂ _).2 (Submodule.subset_span ⟨i, hi, rfl⟩)
  obtain ⟨σ, hσ⟩ := StageD7.restricted_lemma1 (a₁ := a₁) (a₂ := a₂)
    P₁ P₂ P₃ S₁ S₂ (S₁ ∪ S₂) T U rfl hd rfl rfl heq hz₁ hz₂ hNloc hI₁ hI₂ hnz (hT.trans hU.symm)
  have hnz' := StageD7.no_zero_cols_subCols T hnz
  refine ⟨P₁, P₂, P₃, S₁, S₂, T, U, σ, hS₁, hS₂, hd, rfl, hT, hU,
    (fun i hi => by simpa [hUdef, hL] using hi),
    (fun i hi => hNloc i (by simpa [hUdef, hL] using hi)),
    hP₁, hP₂, hnz', hσ, ?_⟩
  -- (3) the small line
  have hxT : x ∈ T := by
    have : x ∉ S := fun h' => by simpa using hSxy h'
    simpa [T, hSU] using this
  have hyT : y ∈ T := by
    have : y ∉ S := fun h' => by simpa using hSxy h'
    simpa [T, hSU] using this
  exact small_line P₃ T hT ha₂ hnz' x hxT y hyT hy

end Kruskal.StageD10G
