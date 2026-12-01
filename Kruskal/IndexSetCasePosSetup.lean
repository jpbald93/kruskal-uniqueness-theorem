import Kruskal.IndexSetCase0

/-!
# Stage D10a: the `a₁ ≥ 1` construction (no swap)

Eq. (3) for mode 1 comes directly from `StageD7.restricted_lemma1` (its output type is already
`Fin T.card ≃ Fin U.card`), so no `finCongr` transport / `StageD9` is needed.

The one open step is the small line: the `StageD8.exists_small_line` counting picks
`X ⊆ T` with `|X| = finrank W + 2`, which needs `finrank W ≤ a₃`.  For `a₁ = 0` this is
`a₂ ≤ a₃`; for `a₁ ≥ 1` only `finrank W ≤ a₁ + a₂` is known, and `a₁ + a₂ ≤ a₃` is not implied
by `a₁ ≤ a₂ ≤ a₃`.  That case is the single sorry (in the main theorem, where `heq` is still
available; the counting lemmas carry `hWa : finrank W ≤ a₃` and are sorry-free).

Not imported by `Kruskal.lean`.
-/

open Matrix BigOperators

namespace Kruskal.StageD10

open StageD6

/-- The restricted `Π₃M₃` is not a single line, provided `finrank W ≤ a₃` (the
`StageD8.exists_small_line` counting).  Without `hWa` this is false for an arbitrary `W`
(take `W` a hyperplane of `span M₃(T)`); see the module docstring. -/
theorem exists_nonparallel {κ₃ r a₃ : ℕ} {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (P₃ : Matrix (Fin κ₃) (Fin κ₃) ℂ) (W : Submodule ℂ (Fin κ₃ → ℂ))
    (hP₃ : ∀ v, P₃ *ᵥ v = 0 ↔ v ∈ W)
    (hK : KRank M₃ (Module.finrank ℂ W + 2)) (T : Finset (Fin r)) (hT : T.card = a₃ + 2)
    (hWa : Module.finrank ℂ W ≤ a₃) :
    ¬ StageD.IsLine (subCols (mulRow P₃ M₃) T).col Set.univ := by
  classical
  set A := subCols (mulRow P₃ M₃) T
  · intro hline
    obtain ⟨X, hXT, hX⟩ :=
      Finset.exists_subset_card_eq (s := T) (n := Module.finrank ℂ W + 2) (by omega)
    have hXli := hK X hX
    have hdim : Module.finrank ℂ (Submodule.span ℂ (M₃.col '' (X : Set (Fin r))))
        = Module.finrank ℂ W + 2 :=
      hX ▸ StageD5.finrank_span_cols_of_independent X hXli
    have hmap : (Submodule.span ℂ (M₃.col '' (X : Set (Fin r)))).map P₃.mulVecLin ≤
        Submodule.span ℂ (A.col '' Set.univ) := by
      rw [← StageD7.span_mulRow_image]
      apply Submodule.span_mono
      rintro _ ⟨i, hi, rfl⟩
      refine ⟨T.equivFin ⟨i, hXT hi⟩, trivial, ?_⟩
      simp [A, StageD7.subCols_col]
    have h1 := Submodule.finrank_mono hmap
    have hl : Module.finrank ℂ (Submodule.span ℂ (A.col '' Set.univ)) = 1 := hline
    have hker : LinearMap.ker P₃.mulVecLin = W := by
      ext v; simp [hP₃]
    have h2 := StageD8.finrank_le_map_add_ker P₃.mulVecLin
      (Submodule.span ℂ (M₃.col '' (X : Set (Fin r))))
    rw [hker] at h2
    omega

/-- The small line, both counts. -/
theorem exists_small_line_pos {κ₃ r a₂ a₃ : ℕ} {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (P₃ : Matrix (Fin κ₃) (Fin κ₃) ℂ) (W : Submodule ℂ (Fin κ₃ → ℂ))
    (hP₃ : ∀ v, P₃ *ᵥ v = 0 ↔ v ∈ W)
    (hK : KRank M₃ (Module.finrank ℂ W + 2)) (T : Finset (Fin r)) (hT : T.card = a₃ + 2)
    (hWa : Module.finrank ℂ W ≤ a₃) (ha₂ : 1 ≤ a₂)
    (hnz : ∀ a, (subCols (mulRow P₃ M₃) T).col a ≠ 0) :
    ∃ I : Set (Fin T.card), Maximal (StageD.IsLine (subCols (mulRow P₃ M₃) T).col) I ∧
      2 * I.ncard ≤ a₃ + 2 ∧ I.ncard ≤ a₂ + a₃ := by
  classical
  set A := subCols (mulRow P₃ M₃) T
  obtain ⟨c, hc⟩ := Hyperplane.exists_contract_ne_zero A hnz
  have hc' : ∀ i, matVec c A i ≠ 0 := hc
  have hnp : ∃ x ∈ (Finset.univ : Finset (Fin T.card)), ∃ y ∈ (Finset.univ : Finset (Fin T.card)),
      StageD.label c A x ≠ StageD.label c A y := by
    by_contra hcon
    push Not at hcon
    apply exists_nonparallel P₃ W hP₃ hK T hT hWa
    rw [StageD.isLine_iff hc']
    exact ⟨⟨⟨0, by omega⟩, trivial⟩, fun i _ j _ => hcon i (by simp) j (by simp)⟩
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

theorem exists_index_set_casePos_stage {κ₁ κ₂ κ₃ r a₁ a₂ a₃ : ℕ}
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
  have hN : ∀ i : Fin r, (i : ℕ) < a₁ + a₂ → P₃ *ᵥ N₃.col i = 0 := fun i hi =>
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
  obtain ⟨S₁, S₂, hd, hS₁, hS₂, hZS⟩ := StageD4.exists_split (a₁ := a₁) (a₂ := a₂) Z hZ (by omega)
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
    P₁ P₂ P₃ S₁ S₂ (S₁ ∪ S₂) T U rfl hd rfl rfl heq hz₁ hz₂ hN hI₁ hI₂ hnz (hT.trans hU.symm)
  have hnz' := StageD7.no_zero_cols_subCols T hnz
  refine ⟨P₁, P₂, P₃, S₁, S₂, T, U, σ, hS₁, hS₂, hd, rfl, hT, hU, hP₁, hP₂, hnz', hσ, ?_⟩
  by_cases hWa : Module.finrank ℂ W ≤ a₃
  · exact exists_small_line_pos P₃ W hP₃ hK₃' T hT hWa ha₂ hnz'
  · -- SORRY: small line when a₃ < finrank W ≤ a₁ + a₂ (K-rank counting alone is insufficient)
    sorry

end Kruskal.StageD10
