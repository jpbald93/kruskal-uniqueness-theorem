import Kruskal.IndexSetRestrictedLemma1

/-!
# Stage D8: the `a₁ = 0` case of the index-set claim

Assembles the Π-construction of Rhodes' eq. (2) for `a₁ = 0` and reads off `J`.

Correction to the brief: with `a₁ = 0` the paper's split (`StageD4.exists_split`: `|S₁| = a₂`,
`|S₂| = a₁`) gives `S₂ = ∅`, `Π₂ = 1` and `ker Π₁ = span M₁(S₁)` with `|S₁| = a₂`.  The brief's
assignment (`Π₁ = 1`, `|S₂| = a₂`) makes `hI₂` false in general: `T ∪ S₂` would be all `r` columns
of `M₂`, whose K-rank is only `r − a₂`.  Hence the injective projection is in **mode 2**, and
Lemma 1 is applied to the mode-swapped triple `(M₂, M₁, M₃)`; the output is a mode-2 span equality
with the bound `r − a₂ − 2` (as in `StageD7.exists_index_set_case0` / the docstring of
`StageD.exists_index_set`: "the case `a₁ = 0` yields `i = 2`").

Not imported by `Kruskal.lean`.
-/

open Matrix BigOperators

namespace Kruskal.StageD8

open StageD6

/-! ## Auxiliary -/

theorem krank_mono {κ r j k : ℕ} {M : Matrix (Fin κ) (Fin r) ℂ} (h : KRank M k) (hjk : j ≤ k)
    (hk : k ≤ r) : KRank M j := by
  intro S hS
  obtain ⟨U, hSU, -, hU⟩ := Finset.exists_subsuperset_card_eq (s := S) (t := Finset.univ) (n := k)
    (Finset.subset_univ _) (by omega) (by simpa using hk)
  exact (h U hU).comp (fun i : S => (⟨i.1, hSU i.2⟩ : U))
    (fun a b hab => Subtype.ext (congrArg Subtype.val hab :))

theorem finrank_span_cols_le {κ r : ℕ} (M : Matrix (Fin κ) (Fin r) ℂ) (S : Finset (Fin r)) :
    Module.finrank ℂ (Submodule.span ℂ (M.col '' (S : Set (Fin r)))) ≤ S.card := by
  have hr : Set.range (fun i : S => M.col (i : Fin r)) = M.col '' (S : Set (Fin r)) := by
    ext x; simp
  rw [← hr]
  exact (finrank_range_le_card (R := ℂ) (b := fun i : S => M.col (i : Fin r))).trans (by simp)

theorem triple_swap_eq {κ₁ κ₂ κ₃ r : ℕ} {M₁ : Matrix (Fin κ₁) (Fin r) ℂ}
    {M₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {N₂ : Matrix (Fin κ₂) (Fin r) ℂ}
    {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (heq : triple M₁ M₂ M₃ = triple N₁ N₂ N₃) : triple M₂ M₁ M₃ = triple N₂ N₁ N₃ := by
  funext k j l
  calc triple M₂ M₁ M₃ k j l = triple M₁ M₂ M₃ j k l := by
        simp only [triple]; exact Finset.sum_congr rfl fun i _ => by ring
    _ = triple N₁ N₂ N₃ j k l := by rw [heq]
    _ = triple N₂ N₁ N₃ k j l := by
        simp only [triple]; exact Finset.sum_congr rfl fun i _ => by ring

theorem mulRow_one {κ r : ℕ} (M : Matrix (Fin κ) (Fin r) ℂ) :
    mulRow (1 : Matrix (Fin κ) (Fin κ) ℂ) M = M := Matrix.one_mul M

/-! ## G1 -/

/-- G1. Needs non-zero columns (to obtain the contraction `c` of `maximal_isLine_iff`). -/
theorem exists_maximal_line {κ m : ℕ} (A : Matrix (Fin κ) (Fin m) ℂ) (hm : 1 ≤ m)
    (hA : ∀ i, A.col i ≠ 0) :
    ∃ I : Set (Fin m), Maximal (StageD.IsLine A.col) I ∧ I.Nonempty := by
  obtain ⟨c, hc⟩ := Hyperplane.exists_contract_ne_zero A hA
  let j : Fin m := ⟨0, hm⟩
  exact ⟨_, (StageD.maximal_isLine_iff (c := c) hc _).2 ⟨j, rfl⟩, ⟨j, rfl⟩⟩

/-- A maximal line set is non-empty (so `1 ≤ ncard`). -/
theorem one_le_ncard_of_maximal {κ m : ℕ} {A : Matrix (Fin κ) (Fin m) ℂ} {I : Set (Fin m)}
    (hA : ∀ i, A.col i ≠ 0) (hI : Maximal (StageD.IsLine A.col) I) : 1 ≤ I.ncard := by
  obtain ⟨c, hc⟩ := Hyperplane.exists_contract_ne_zero A hA
  obtain ⟨hne, -⟩ := (StageD.isLine_iff (c := c) hc I).1 hI.1
  exact (Set.ncard_pos).2 hne

/-! ## G2 — the construction -/

/-- G2: for `a₁ = 0` all hypotheses of `StageD7.restricted_lemma1` are discharged (on the
mode-swapped triple, `Π₂ = 1`), and eq. (3) is stated for the raw `M₂`/`N₂` columns. -/
theorem construction_a1_zero {κ₁ κ₂ κ₃ r a₂ a₃ : ℕ}
    {M₁ : Matrix (Fin κ₁) (Fin r) ℂ} {M₂ : Matrix (Fin κ₂) (Fin r) ℂ}
    {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {N₂ : Matrix (Fin κ₂) (Fin r) ℂ}
    {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (h : IsType M₁ M₂ M₃ 0 a₂ a₃) (hsum : a₂ + a₃ = r - 2) (hr : 2 ≤ r)
    (heq : triple M₁ M₂ M₃ = triple N₁ N₂ N₃) :
    ∃ (P₃ : Matrix (Fin κ₃) (Fin κ₃) ℂ) (W : Submodule ℂ (Fin κ₃ → ℂ)) (T U : Finset (Fin r))
      (σ' : Fin T.card ≃ Fin U.card),
      (∀ v, P₃ *ᵥ v = 0 ↔ v ∈ W) ∧ Module.finrank ℂ W ≤ a₂ ∧
      T.card = a₃ + 2 ∧ U.card = a₃ + 2 ∧
      (∀ a, (subCols (mulRow P₃ M₃) T).col a ≠ 0) ∧
      ∀ I : Set (Fin T.card), Maximal (StageD.IsLine (subCols (mulRow P₃ M₃) T).col) I →
        Submodule.span ℂ ((subCols M₂ T).col '' I)
          = Submodule.span ℂ ((subCols N₂ U).col '' (σ' '' I)) := by
  classical
  obtain ⟨hK₁, hK₂, hK₃⟩ := h
  -- Π₃: kernel = span of the first `a₂` columns of `N₃`
  set L : Finset (Fin r) := Finset.univ.filter fun i : Fin r => (i : ℕ) < 0 + a₂ with hL
  obtain ⟨P₃, hP₃⟩ := StageD5.exists_matrix_ker_span_cols N₃ L
  have hN : ∀ i : Fin r, (i : ℕ) < 0 + a₂ → P₃ *ᵥ N₃.col i = 0 := fun i hi =>
    (hP₃ _).2 (Submodule.subset_span ⟨i, by simpa [L] using hi, rfl⟩)
  have hLc : L.card = a₂ := by
    simp only [L, zero_add, Fin.card_filter_val_lt]; omega
  set W := Submodule.span ℂ (N₃.col '' (L : Set (Fin r)))
  have hm : Module.finrank ℂ W ≤ a₂ := hLc ▸ finrank_span_cols_le N₃ L
  have hK₃' : KRank M₃ (Module.finrank ℂ W + 2) := krank_mono hK₃ (by omega) (by omega)
  -- Z and S ⊇ Z with |S| = a₂
  set Z := Finset.univ.filter fun i => (mulRow P₃ M₃).col i = 0
  have hZ : Z.card ≤ a₂ :=
    (StageD5.card_zero_cols_le P₃ W hP₃ rfl hK₃' (by omega)).trans hm
  obtain ⟨S, hZS, -, hS⟩ :=
    Finset.exists_subsuperset_card_eq (Finset.subset_univ Z) hZ (by simp; omega)
  -- Π₁: kernel = span of `M₁`'s `S` columns; Π₂ = 1
  obtain ⟨P₁, hP₁⟩ := StageD5.exists_matrix_ker_span_cols M₁ S
  set T := Finset.univ \ S with hTdef
  set U := Finset.univ \ L with hUdef
  have hT : T.card = a₃ + 2 :=
    StageD4.card_compl_split (a₁ := 0) hr (by omega) (by omega : S.card = 0 + a₂)
  have hU : U.card = a₃ + 2 :=
    StageD4.card_compl_split (a₁ := 0) hr (by omega) (by omega : L.card = 0 + a₂)
  have hnz : ∀ i ∈ T, (mulRow P₃ M₃).col i ≠ 0 := by
    intro i hi h0
    have : i ∈ S := hZS (by simp [Z, h0])
    simp [T] at hi
    exact hi this
  have hI₁ : LinearIndependent ℂ
      (fun i : T => (mulRow (1 : Matrix (Fin κ₂) (Fin κ₂) ℂ) M₂).col (i : Fin r)) := by
    rw [mulRow_one]; exact hK₂ T (by omega)
  have hI₂ : LinearIndependent ℂ (fun i : T => (mulRow P₁ M₁).col (i : Fin r)) :=
    StageD4.proj_cols_independent (a₁ := 0) P₁ S T hK₁ hS (by omega) Finset.disjoint_sdiff hP₁
  have hz₂ : ∀ i ∈ S, P₁ *ᵥ M₁.col i = 0 := fun i hi =>
    (hP₁ _).2 (Submodule.subset_span ⟨i, hi, rfl⟩)
  obtain ⟨σ', hσ'⟩ := StageD7.restricted_lemma1 (a₁ := 0) (a₂ := a₂)
    (M₁ := M₂) (M₂ := M₁) (M₃ := M₃) (N₁ := N₂) (N₂ := N₁) (N₃ := N₃)
    1 P₁ P₃ ∅ S S T U (Finset.empty_union S).symm (Finset.disjoint_empty_left _) rfl rfl
    (triple_swap_eq heq) (by simp) hz₂ hN hI₁ hI₂ hnz (hT.trans hU.symm)
  refine ⟨P₃, W, T, U, σ', hP₃, hm, hT, hU, StageD7.no_zero_cols_subCols T hnz, fun I hI => ?_⟩
  have := hσ' I hI
  rwa [mulRow_one, mulRow_one] at this

/-- G2, read-off: a span equality on the restricted index types transports to `Fin r`. -/
theorem index_set_of_restricted_span {κ r : ℕ} {M N : Matrix (Fin κ) (Fin r) ℂ}
    (T U : Finset (Fin r)) (σ' : Fin T.card ≃ Fin U.card) (I : Set (Fin T.card))
    (hspan : Submodule.span ℂ ((subCols M T).col '' I)
      = Submodule.span ℂ ((subCols N U).col '' (σ' '' I))) :
    ∃ (J : Finset (Fin r)) (σ : Equiv.Perm (Fin r)), J.card = I.ncard ∧
      Submodule.span ℂ (M.col '' (J : Set (Fin r)))
        = Submodule.span ℂ (N.col '' (σ '' (J : Set (Fin r)))) := by
  classical
  obtain ⟨σ, hσ, -⟩ := StageD6.exists_perm_extend T U σ'
  let f : Fin T.card → Fin r := fun a => (T.equivFin.symm a : Fin r)
  have hf : Function.Injective f := fun a b hab => T.equivFin.symm.injective (Subtype.ext hab)
  refine ⟨I.toFinset.image f, σ, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hf, Set.ncard_eq_toFinset_card']
  · have hJ : ((I.toFinset.image f : Finset (Fin r)) : Set (Fin r)) = f '' I := by simp
    have h2 : σ '' (f '' I) = (fun b => (U.equivFin.symm b : Fin r)) '' (σ' '' I) := by
      rw [Set.image_image, Set.image_image]
      exact Set.image_congr fun a _ => hσ a
    simp only [hJ, h2, Set.image_image] at hspan ⊢
    exact hspan

/-- G2, combined: given the construction and a maximal line `I` of the restricted `Π₃M₃`
with `|I| ≤ a₃`, the index set exists. -/
theorem exists_index_set_a1_zero_of_line {κ₂ κ₃ r a₂ a₃ : ℕ}
    {M₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₂ : Matrix (Fin κ₂) (Fin r) ℂ}
    (P₃ : Matrix (Fin κ₃) (Fin κ₃) ℂ) (T U : Finset (Fin r)) (σ' : Fin T.card ≃ Fin U.card)
    (hsum : a₂ + a₃ = r - 2) (hr : 2 ≤ r)
    (hnz : ∀ a, (subCols (mulRow P₃ M₃) T).col a ≠ 0)
    (hspan : ∀ I : Set (Fin T.card), Maximal (StageD.IsLine (subCols (mulRow P₃ M₃) T).col) I →
        Submodule.span ℂ ((subCols M₂ T).col '' I)
          = Submodule.span ℂ ((subCols N₂ U).col '' (σ' '' I)))
    (I : Set (Fin T.card)) (hI : Maximal (StageD.IsLine (subCols (mulRow P₃ M₃) T).col) I)
    (hIc : I.ncard ≤ a₃) :
    ∃ (J : Finset (Fin r)) (σ : Equiv.Perm (Fin r)), 1 ≤ J.card ∧ J.card ≤ r - a₂ - 2 ∧
      Submodule.span ℂ (M₂.col '' (J : Set (Fin r)))
        = Submodule.span ℂ (N₂.col '' (σ '' (J : Set (Fin r)))) := by
  obtain ⟨J, σ, hJ, hJs⟩ := index_set_of_restricted_span T U σ' I (hspan I hI)
  have h1 := one_le_ncard_of_maximal hnz hI
  exact ⟨J, σ, by omega, by omega, hJs⟩

/-! ## The small-line counting -/

/-- Rank–nullity for the restriction of `f` to `V`. -/
theorem finrank_le_map_add_ker {V₀ V₁ : Type*} [AddCommGroup V₀] [Module ℂ V₀]
    [FiniteDimensional ℂ V₀] [AddCommGroup V₁] [Module ℂ V₁] (f : V₀ →ₗ[ℂ] V₁)
    (V : Submodule ℂ V₀) :
    Module.finrank ℂ V ≤ Module.finrank ℂ (V.map f) + Module.finrank ℂ (LinearMap.ker f) := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict V)
  rw [LinearMap.range_domRestrict] at h
  have hk : Module.finrank ℂ (LinearMap.ker (f.domRestrict V)) ≤
      Module.finrank ℂ (LinearMap.ker f) := by
    rw [← Submodule.finrank_map_subtype_eq]
    apply Submodule.finrank_mono
    rintro _ ⟨x, hx, rfl⟩
    simpa [LinearMap.mem_ker] using hx
  omega

/-- The counting: under `a₂ ≤ a₃` and `1 ≤ a₃`, the restricted `Π₃M₃` has a maximal line set
with at most `a₃` elements. -/
theorem exists_small_line {κ₃ r a₂ a₃ : ℕ} {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (P₃ : Matrix (Fin κ₃) (Fin κ₃) ℂ) (W : Submodule ℂ (Fin κ₃ → ℂ))
    (hP₃ : ∀ v, P₃ *ᵥ v = 0 ↔ v ∈ W) (hW : Module.finrank ℂ W ≤ a₂)
    (hK : KRank M₃ (a₂ + 2)) (T : Finset (Fin r)) (hT : T.card = a₃ + 2)
    (h23 : a₂ ≤ a₃) (ha₃ : 1 ≤ a₃)
    (hnz : ∀ a, (subCols (mulRow P₃ M₃) T).col a ≠ 0) :
    ∃ I : Set (Fin T.card),
      Maximal (StageD.IsLine (subCols (mulRow P₃ M₃) T).col) I ∧ I.ncard ≤ a₃ := by
  classical
  set A := subCols (mulRow P₃ M₃) T
  obtain ⟨c, hc⟩ := Hyperplane.exists_contract_ne_zero A hnz
  have hc' : ∀ i, matVec c A i ≠ 0 := hc
  -- two non-parallel columns
  have hnp : ∃ x ∈ (Finset.univ : Finset (Fin T.card)), ∃ y ∈ (Finset.univ : Finset (Fin T.card)),
      StageD.label c A x ≠ StageD.label c A y := by
    by_contra hcon
    push Not at hcon
    have hline : StageD.IsLine A.col Set.univ := by
      rw [StageD.isLine_iff hc']
      exact ⟨⟨⟨0, by omega⟩, trivial⟩, fun i _ j _ => hcon i (by simp) j (by simp)⟩
    obtain ⟨X, hXT, hX⟩ := Finset.exists_subset_card_eq (s := T) (n := a₂ + 2) (by omega)
    have hXli := hK X hX
    have hdim : Module.finrank ℂ (Submodule.span ℂ (M₃.col '' (X : Set (Fin r)))) = a₂ + 2 :=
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
    have h2 := finrank_le_map_add_ker P₃.mulVecLin
      (Submodule.span ℂ (M₃.col '' (X : Set (Fin r))))
    rw [hker] at h2
    omega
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

/-! ## G3 -/

/-- G3 (corrected): the `a₁ = 0` case yields a **mode-2** index set with bound `r − a₂ − 2`.
`h23 : a₂ ≤ a₃` is the paper's normalisation (used in the counting).
`ha₃ : 1 ≤ a₃` is necessary: for `a₃ = 0` the bound `r − a₂ − 2 = 0` contradicts `1 ≤ |J|`
(it holds under the paper's normalisation `1 ≤ a₂ ≤ a₃`). -/
theorem exists_index_set_a1_zero {κ₁ κ₂ κ₃ r a₂ a₃ : ℕ}
    {M₁ : Matrix (Fin κ₁) (Fin r) ℂ} {M₂ : Matrix (Fin κ₂) (Fin r) ℂ}
    {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {N₂ : Matrix (Fin κ₂) (Fin r) ℂ}
    {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (h : IsType M₁ M₂ M₃ 0 a₂ a₃) (hsum : a₂ + a₃ = r - 2) (h23 : a₂ ≤ a₃) (ha₃ : 1 ≤ a₃)
    (heq : triple M₁ M₂ M₃ = triple N₁ N₂ N₃) :
    ∃ (J : Finset (Fin r)) (σ : Equiv.Perm (Fin r)), 1 ≤ J.card ∧ J.card ≤ r - a₂ - 2 ∧
      Submodule.span ℂ (M₂.col '' (J : Set (Fin r)))
        = Submodule.span ℂ (N₂.col '' (σ '' (J : Set (Fin r)))) := by
  have hr : 2 ≤ r := by omega
  obtain ⟨P₃, W, T, U, σ', hP₃, hW, hT, -, hnz, hspan⟩ := construction_a1_zero h hsum hr heq
  have hK : KRank M₃ (a₂ + 2) := krank_mono h.2.2 (by omega) (by omega)
  obtain ⟨I, hI, hIc⟩ := exists_small_line P₃ W hP₃ hW hK T hT h23 ha₃ hnz
  exact exists_index_set_a1_zero_of_line P₃ T U σ' hsum hr hnz hspan I hI hIc

end Kruskal.StageD8
