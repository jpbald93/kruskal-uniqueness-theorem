import Kruskal.Lemma1AllModes
import Kruskal.IndexSetCasePosSetup

/-!
# Stage D10E: eq. (3) twice with one permutation (`Π₁` and the swapped `Π₁′`)

Only the transport.  Not imported by `Kruskal.lean`.

Correction to the brief: the brief's statement has no hypothesis linking `U`/`P₃'` to `N₃`, and
is false without one (take `N = M`, `U = (T \ {t}) ∪ {s}` with `s ∈ S₁`: then `P₁ N₁` has a zero
column on `U`, so the right-hand spans have total dimension `≤ a₃ + 1 < a₃ + 2`).  We add the one
hypothesis that links them, in the general form of `StageD6.triple_restricted_eq`:
`hN : ∀ i ∉ U, P₃' *ᵥ N₃.col i = 0` (in `StageD10.exists_index_set_casePos_stage`,
`U = univ \ [a₁+a₂]` and this is its `hN`).
-/

open Matrix BigOperators

namespace Kruskal.StageD10E

open StageD6

/-- `exists_label_perm` across propositionally equal column counts. -/
theorem label_perm_cast {κ₁ κ₂ κ₃ m n : ℕ} (hmn : m = n)
    {A₁ : Matrix (Fin κ₁) (Fin m) ℂ} {A₂ : Matrix (Fin κ₂) (Fin m) ℂ}
    {A₃ : Matrix (Fin κ₃) (Fin m) ℂ}
    {B₁ : Matrix (Fin κ₁) (Fin n) ℂ} {B₂ : Matrix (Fin κ₂) (Fin n) ℂ}
    {B₃ : Matrix (Fin κ₃) (Fin n) ℂ}
    (hA₁ : LinearIndependent ℂ A₁.col) (hA₂ : LinearIndependent ℂ A₂.col)
    (heq : triple A₁ A₂ A₃ = triple B₁ B₂ B₃) (c : Fin κ₃ → ℂ)
    (hc : ∀ i, matVec c A₃ i ≠ 0) :
    ∃ σ : Fin m ≃ Fin n, ∀ i, StageD.label c B₃ (σ i) = StageD.label c A₃ i := by
  subst hmn
  exact StageD9.exists_label_perm hA₁ hA₂ heq c hc

/-- `mode1_of_label_perm` across propositionally equal column counts. -/
theorem mode1_cast {κ₁ κ₂ κ₃ m n : ℕ} (hmn : m = n)
    {A₁ : Matrix (Fin κ₁) (Fin m) ℂ} {A₂ : Matrix (Fin κ₂) (Fin m) ℂ}
    {A₃ : Matrix (Fin κ₃) (Fin m) ℂ}
    {B₁ : Matrix (Fin κ₁) (Fin n) ℂ} {B₂ : Matrix (Fin κ₂) (Fin n) ℂ}
    {B₃ : Matrix (Fin κ₃) (Fin n) ℂ}
    (hA₁ : LinearIndependent ℂ A₁.col) (hA₂ : LinearIndependent ℂ A₂.col)
    (heq : triple A₁ A₂ A₃ = triple B₁ B₂ B₃) (c : Fin κ₃ → ℂ)
    (hc : ∀ i, matVec c A₃ i ≠ 0) (σ : Fin m ≃ Fin n)
    (hσ : ∀ i, StageD.label c B₃ (σ i) = StageD.label c A₃ i) :
    ∀ I : Set (Fin m), Maximal (StageD.IsLine A₃.col) I →
      Submodule.span ℂ (A₁.col '' I) = Submodule.span ℂ (B₁.col '' (σ '' I)) := by
  subst hmn
  exact StageD9.mode1_of_label_perm hA₁ hA₂ heq c hc (σ := σ) hσ

theorem two_sigma_relations {κ₁ κ₂ κ₃ r a₁ a₂ a₃ : ℕ}
    {M₁ : Matrix (Fin κ₁) (Fin r) ℂ} {M₂ : Matrix (Fin κ₂) (Fin r) ℂ}
    {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {N₂ : Matrix (Fin κ₂) (Fin r) ℂ}
    {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (h : IsType M₁ M₂ M₃ a₁ a₂ a₃) (hsum : a₁ + a₂ + a₃ = r - 2)
    (h12 : a₁ ≤ a₂) (h23 : a₂ ≤ a₃) (ha₂ : 1 ≤ a₂) (ha : 1 ≤ a₁)
    (heq : triple M₁ M₂ M₃ = triple N₁ N₂ N₃)
    (P₁ P₃ : Matrix (Fin κ₁) (Fin κ₁) ℂ) (P₃' : Matrix (Fin κ₃) (Fin κ₃) ℂ)
    (S₁ S₂ T U : Finset (Fin r))
    (hP₁ : ∀ v, P₁ *ᵥ v = 0 ↔ v ∈ Submodule.span ℂ (M₁.col '' (S₁ : Set (Fin r))))
    (hS₁ : S₁.card = a₂) (hS₂ : S₂.card = a₁) (hd : Disjoint S₁ S₂)
    (hT : T = Finset.univ \ (S₁ ∪ S₂)) (hTcard : T.card = a₃ + 2) (hUcard : U.card = a₃ + 2)
    (hN : ∀ i, i ∉ U → P₃' *ᵥ N₃.col i = 0)
    (hnz : ∀ a, (subCols (mulRow P₃' M₃) T).col a ≠ 0) :
    ∃ (σ : Fin T.card ≃ Fin U.card) (c : Fin κ₃ → ℂ),
      (∀ i, matVec c (subCols (mulRow P₃' M₃) T) i ≠ 0) ∧
      (∀ I : Set (Fin T.card), Maximal (StageD.IsLine (subCols (mulRow P₃' M₃) T).col) I →
        Submodule.span ℂ ((subCols (mulRow P₁ M₁) T).col '' I)
          = Submodule.span ℂ ((subCols (mulRow P₁ N₁) U).col '' (σ '' I))) ∧
      ∀ p : Fin r, p ∈ S₁ → ∃ (q : Fin r) (P₁' : Matrix (Fin κ₁) (Fin κ₁) ℂ), q ∈ S₂ ∧
        (∀ v, P₁' *ᵥ v = 0 ↔ v ∈ Submodule.span ℂ
          (M₁.col '' ((insert q (S₁.erase p) : Finset (Fin r)) : Set (Fin r)))) ∧
        (∀ I : Set (Fin T.card), Maximal (StageD.IsLine (subCols (mulRow P₃' M₃) T).col) I →
          Submodule.span ℂ ((subCols (mulRow P₁' M₁) T).col '' I)
            = Submodule.span ℂ ((subCols (mulRow P₁' N₁) U).col '' (σ '' I))) := by
  classical
  obtain ⟨hK₁, hK₂, -⟩ := h
  have hTU : T.card = U.card := hTcard.trans hUcard.symm
  have hSc : (S₁ ∪ S₂).card = a₁ + a₂ := by
    rw [Finset.card_union_of_disjoint hd]; omega
  have hTr : T.card = r - a₁ - a₂ := by
    rw [hT, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, hSc]; omega
  -- generic: kernels span M₁(S), M₂(S') with S ⊔ S' = S₁ ∪ S₂ give the restricted data
  have key : ∀ (S S' : Finset (Fin r)) (Q : Matrix (Fin κ₁) (Fin κ₁) ℂ)
      (Q₂ : Matrix (Fin κ₂) (Fin κ₂) ℂ), S.card = a₂ → S'.card = a₁ → Disjoint S S' →
      S ∪ S' = S₁ ∪ S₂ →
      (∀ v, Q *ᵥ v = 0 ↔ v ∈ Submodule.span ℂ (M₁.col '' (S : Set (Fin r)))) →
      (∀ v, Q₂ *ᵥ v = 0 ↔ v ∈ Submodule.span ℂ (M₂.col '' (S' : Set (Fin r)))) →
      LinearIndependent ℂ (subCols (mulRow Q M₁) T).col ∧
      LinearIndependent ℂ (subCols (mulRow Q₂ M₂) T).col ∧
      triple (subCols (mulRow Q M₁) T) (subCols (mulRow Q₂ M₂) T) (subCols (mulRow P₃' M₃) T)
        = triple (subCols (mulRow Q N₁) U) (subCols (mulRow Q₂ N₂) U)
            (subCols (mulRow P₃' N₃) U) := by
    intro S S' Q Q₂ hS hS' hdS hU' hQ hQ₂
    have hT' : T = Finset.univ \ (S ∪ S') := hU' ▸ hT
    have hdT : Disjoint S T := by
      rw [hT', Finset.disjoint_left]; intro i hi hiT
      simp at hiT; exact hiT.1 hi
    have hdT' : Disjoint S' T := by
      rw [hT', Finset.disjoint_left]; intro i hi hiT
      simp at hiT; exact hiT.2 hi
    have hz : ∀ i ∈ S, Q *ᵥ M₁.col i = 0 := fun i hi =>
      (hQ _).2 (Submodule.subset_span ⟨i, hi, rfl⟩)
    have hz' : ∀ i ∈ S', Q₂ *ᵥ M₂.col i = 0 := fun i hi =>
      (hQ₂ _).2 (Submodule.subset_span ⟨i, hi, rfl⟩)
    exact ⟨StageD7.indep_subCols T (StageD4.proj_cols_independent (a₁ := a₁) (a₂ := a₂) Q S T
        hK₁ hS (by omega) hdT hQ),
      StageD7.indep_subCols T (StageD4.proj_cols_independent (a₁ := a₂) (a₂ := a₁) Q₂ S' T
        hK₂ hS' (by omega) hdT' hQ₂),
      triple_restricted_eq Q Q₂ P₃' S S' _ T U heq rfl hdS hT' hz hz' hN⟩
  obtain ⟨P₂, hP₂⟩ := StageD5.exists_matrix_ker_span_cols M₂ S₂
  obtain ⟨hI₁, hI₂, htr⟩ := key S₁ S₂ P₁ P₂ hS₁ hS₂ hd rfl hP₁ hP₂
  obtain ⟨c, hc⟩ := Hyperplane.exists_contract_ne_zero _ hnz
  obtain ⟨σ, hσ⟩ := label_perm_cast hTU hI₁ hI₂ htr c hc
  refine ⟨σ, c, hc, mode1_cast hTU hI₁ hI₂ htr c hc σ hσ, fun p hp => ?_⟩
  obtain ⟨q, hq⟩ : S₂.Nonempty := Finset.card_pos.1 (by omega)
  have hqS₁ : q ∉ S₁ := Finset.disjoint_right.1 hd hq
  have hpS₂ : p ∉ S₂ := Finset.disjoint_left.1 hd hp
  obtain ⟨P₁', hP₁'⟩ := StageD5.exists_matrix_ker_span_cols M₁ (insert q (S₁.erase p))
  obtain ⟨P₂', hP₂'⟩ := StageD5.exists_matrix_ker_span_cols M₂ (insert p (S₂.erase q))
  have hc1 : (insert q (S₁.erase p)).card = a₂ := by
    rw [Finset.card_insert_of_notMem (fun h => hqS₁ (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem hp]; omega
  have hc2 : (insert p (S₂.erase q)).card = a₁ := by
    rw [Finset.card_insert_of_notMem (fun h => hpS₂ (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem hq]; omega
  have hpq : p ≠ q := fun h => hqS₁ (h ▸ hp)
  have hd' : Disjoint (insert q (S₁.erase p)) (insert p (S₂.erase q)) := by
    rw [Finset.disjoint_left]; intro i hi hi'
    rcases Finset.mem_insert.1 hi with rfl | hi <;> rcases Finset.mem_insert.1 hi' with rfl | hi'
    · exact hpq rfl
    · exact (Finset.notMem_erase i S₂) hi'
    · exact (Finset.notMem_erase i S₁) hi
    · exact Finset.disjoint_left.1 hd (Finset.mem_of_mem_erase hi) (Finset.mem_of_mem_erase hi')
  have hu' : insert q (S₁.erase p) ∪ insert p (S₂.erase q) = S₁ ∪ S₂ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ((rfl | ⟨-, h⟩) | (rfl | ⟨-, h⟩))
      · exact Or.inr hq
      · exact Or.inl h
      · exact Or.inl hp
      · exact Or.inr h
    · rintro (h | h)
      · by_cases hip : i = p
        · exact Or.inr (Or.inl hip)
        · exact Or.inl (Or.inr ⟨hip, h⟩)
      · by_cases hiq : i = q
        · exact Or.inl (Or.inl hiq)
        · exact Or.inr (Or.inr ⟨hiq, h⟩)
  obtain ⟨hI₁', hI₂', htr'⟩ := key _ _ P₁' P₂' hc1 hc2 hd' hu' hP₁' hP₂'
  exact ⟨q, P₁', hq, hP₁', mode1_cast hTU hI₁' hI₂' htr' c hc σ hσ⟩

end Kruskal.StageD10E
