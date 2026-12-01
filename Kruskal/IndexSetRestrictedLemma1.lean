import Kruskal.IndexSetReindex

/-!
# Stage D7: Lemma 1 on the restricted `(a₃+2)`-column triple (Rhodes' eq. (3))

Not imported by `Kruskal.lean`.
-/

open Matrix BigOperators

namespace Kruskal.StageD7

open StageD6

/-! ## E1 -/

theorem subCols_col {κ r : ℕ} (M : Matrix (Fin κ) (Fin r) ℂ) (T : Finset (Fin r))
    (a : Fin T.card) : (subCols M T).col a = M.col (T.equivFin.symm a : Fin r) := rfl

theorem indep_subCols {κ r : ℕ} {M : Matrix (Fin κ) (Fin r) ℂ} (T : Finset (Fin r))
    (h : LinearIndependent ℂ (fun i : T => M.col (i : Fin r))) :
    LinearIndependent ℂ (subCols M T).col :=
  h.comp _ T.equivFin.symm.injective

theorem no_zero_cols_subCols {κ r : ℕ} {M : Matrix (Fin κ) (Fin r) ℂ} (T : Finset (Fin r))
    (h : ∀ i ∈ T, M.col i ≠ 0) : ∀ a : Fin T.card, (subCols M T).col a ≠ 0 := fun a =>
  h _ (T.equivFin.symm a).2

/-! ## E2 -/

theorem restricted_hyps {κ₁ κ₂ κ₃ r a₁ a₂ : ℕ} {M₁ : Matrix (Fin κ₁) (Fin r) ℂ}
    {M₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {N₂ : Matrix (Fin κ₂) (Fin r) ℂ}
    {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (P₁ : Matrix (Fin κ₁) (Fin κ₁) ℂ) (P₂ : Matrix (Fin κ₂) (Fin κ₂) ℂ)
    (P₃ : Matrix (Fin κ₃) (Fin κ₃) ℂ) (S₁ S₂ S T U : Finset (Fin r))
    (hS : S = S₁ ∪ S₂) (hd : Disjoint S₁ S₂)
    (hT : T = Finset.univ \ S)
    (hU : U = Finset.univ \ Finset.univ.filter fun i : Fin r => (i : ℕ) < a₁ + a₂)
    (heq : triple M₁ M₂ M₃ = triple N₁ N₂ N₃)
    (hz₁ : ∀ i ∈ S₁, P₁ *ᵥ M₁.col i = 0) (hz₂ : ∀ i ∈ S₂, P₂ *ᵥ M₂.col i = 0)
    (hN : ∀ i : Fin r, (i : ℕ) < a₁ + a₂ → P₃ *ᵥ N₃.col i = 0)
    (hI₁ : LinearIndependent ℂ (fun i : T => (mulRow P₁ M₁).col (i : Fin r)))
    (hI₂ : LinearIndependent ℂ (fun i : T => (mulRow P₂ M₂).col (i : Fin r)))
    (hnz : ∀ i ∈ T, (mulRow P₃ M₃).col i ≠ 0) :
    LinearIndependent ℂ (subCols (mulRow P₁ M₁) T).col ∧
    LinearIndependent ℂ (subCols (mulRow P₂ M₂) T).col ∧
    (∀ a, (subCols (mulRow P₃ M₃) T).col a ≠ 0) ∧
    triple (subCols (mulRow P₁ M₁) T) (subCols (mulRow P₂ M₂) T) (subCols (mulRow P₃ M₃) T)
      = triple (subCols (mulRow P₁ N₁) U) (subCols (mulRow P₂ N₂) U)
          (subCols (mulRow P₃ N₃) U) :=
  ⟨indep_subCols T hI₁, indep_subCols T hI₂, no_zero_cols_subCols T hnz,
    triple_restricted_eq' P₁ P₂ P₃ S₁ S₂ S T U heq hS hd hT hU hz₁ hz₂ hN⟩

/-! ## E3 -/

/-- Lemma 1 (mode 1, fibre form) for two triples whose column index types `Fin m`, `Fin n`
are only propositionally equal.  The output is a bijection `Fin m ≃ Fin n`. -/
theorem lemma1_mode1_cast {κ₁ κ₂ κ₃ m n : ℕ} (hmn : m = n)
    {A₁ : Matrix (Fin κ₁) (Fin m) ℂ} {A₂ : Matrix (Fin κ₂) (Fin m) ℂ}
    {A₃ : Matrix (Fin κ₃) (Fin m) ℂ}
    {B₁ : Matrix (Fin κ₁) (Fin n) ℂ} {B₂ : Matrix (Fin κ₂) (Fin n) ℂ}
    {B₃ : Matrix (Fin κ₃) (Fin n) ℂ}
    (hA₁ : LinearIndependent ℂ A₁.col) (hA₂ : LinearIndependent ℂ A₂.col)
    (hA₃ : ∀ a, A₃.col a ≠ 0)
    (heq : triple A₁ A₂ A₃ = triple B₁ B₂ B₃) :
    ∃ σ' : Fin m ≃ Fin n, ∀ I : Set (Fin m), Maximal (StageD.IsLine A₃.col) I →
      Submodule.span ℂ (A₁.col '' I) = Submodule.span ℂ (B₁.col '' (σ' '' I)) := by
  subst hmn
  obtain ⟨c, hc⟩ := Hyperplane.exists_contract_ne_zero A₃ hA₃
  exact StageD3C.lemma1_mode1' hA₁ hA₂ heq c hc

/-- E3, pair-index form: `σ' : Fin T.card ≃ Fin U.card` (directly consumable by
`StageD6.exists_perm_extend`). -/
theorem restricted_lemma1 {κ₁ κ₂ κ₃ r a₁ a₂ : ℕ} {M₁ : Matrix (Fin κ₁) (Fin r) ℂ}
    {M₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {N₂ : Matrix (Fin κ₂) (Fin r) ℂ}
    {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (P₁ : Matrix (Fin κ₁) (Fin κ₁) ℂ) (P₂ : Matrix (Fin κ₂) (Fin κ₂) ℂ)
    (P₃ : Matrix (Fin κ₃) (Fin κ₃) ℂ) (S₁ S₂ S T U : Finset (Fin r))
    (hS : S = S₁ ∪ S₂) (hd : Disjoint S₁ S₂)
    (hT : T = Finset.univ \ S)
    (hU : U = Finset.univ \ Finset.univ.filter fun i : Fin r => (i : ℕ) < a₁ + a₂)
    (heq : triple M₁ M₂ M₃ = triple N₁ N₂ N₃)
    (hz₁ : ∀ i ∈ S₁, P₁ *ᵥ M₁.col i = 0) (hz₂ : ∀ i ∈ S₂, P₂ *ᵥ M₂.col i = 0)
    (hN : ∀ i : Fin r, (i : ℕ) < a₁ + a₂ → P₃ *ᵥ N₃.col i = 0)
    (hI₁ : LinearIndependent ℂ (fun i : T => (mulRow P₁ M₁).col (i : Fin r)))
    (hI₂ : LinearIndependent ℂ (fun i : T => (mulRow P₂ M₂).col (i : Fin r)))
    (hnz : ∀ i ∈ T, (mulRow P₃ M₃).col i ≠ 0)
    (hTU : T.card = U.card) :
    ∃ σ' : Fin T.card ≃ Fin U.card,
      ∀ I : Set (Fin T.card),
        Maximal (StageD.IsLine (subCols (mulRow P₃ M₃) T).col) I →
        Submodule.span ℂ ((subCols (mulRow P₁ M₁) T).col '' I)
          = Submodule.span ℂ ((subCols (mulRow P₁ N₁) U).col '' (σ' '' I)) := by
  obtain ⟨h1, h2, h3, h4⟩ := restricted_hyps P₁ P₂ P₃ S₁ S₂ S T U hS hd hT hU heq hz₁ hz₂ hN
    hI₁ hI₂ hnz
  exact lemma1_mode1_cast hTU h1 h2 h3 h4

/-- E3, the brief's form: `σ' : Perm (Fin T.card)`, with the N side read through
`finCongr hTU : Fin T.card ≃ Fin U.card`. -/
theorem restricted_lemma1_perm {κ₁ κ₂ κ₃ r a₁ a₂ : ℕ} {M₁ : Matrix (Fin κ₁) (Fin r) ℂ}
    {M₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {N₂ : Matrix (Fin κ₂) (Fin r) ℂ}
    {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (P₁ : Matrix (Fin κ₁) (Fin κ₁) ℂ) (P₂ : Matrix (Fin κ₂) (Fin κ₂) ℂ)
    (P₃ : Matrix (Fin κ₃) (Fin κ₃) ℂ) (S₁ S₂ S T U : Finset (Fin r))
    (hS : S = S₁ ∪ S₂) (hd : Disjoint S₁ S₂)
    (hT : T = Finset.univ \ S)
    (hU : U = Finset.univ \ Finset.univ.filter fun i : Fin r => (i : ℕ) < a₁ + a₂)
    (heq : triple M₁ M₂ M₃ = triple N₁ N₂ N₃)
    (hz₁ : ∀ i ∈ S₁, P₁ *ᵥ M₁.col i = 0) (hz₂ : ∀ i ∈ S₂, P₂ *ᵥ M₂.col i = 0)
    (hN : ∀ i : Fin r, (i : ℕ) < a₁ + a₂ → P₃ *ᵥ N₃.col i = 0)
    (hI₁ : LinearIndependent ℂ (fun i : T => (mulRow P₁ M₁).col (i : Fin r)))
    (hI₂ : LinearIndependent ℂ (fun i : T => (mulRow P₂ M₂).col (i : Fin r)))
    (hnz : ∀ i ∈ T, (mulRow P₃ M₃).col i ≠ 0)
    (hTU : T.card = U.card) :
    ∃ σ' : Equiv.Perm (Fin T.card),
      ∀ I : Set (Fin T.card),
        Maximal (StageD.IsLine (subCols (mulRow P₃ M₃) T).col) I →
        Submodule.span ℂ ((subCols (mulRow P₁ M₁) T).col '' I)
          = Submodule.span ℂ
              ((fun a => (subCols (mulRow P₁ N₁) U).col (finCongr hTU a)) '' (σ' '' I)) := by
  obtain ⟨τ, hτ⟩ := restricted_lemma1 P₁ P₂ P₃ S₁ S₂ S T U hS hd hT hU heq hz₁ hz₂ hN
    hI₁ hI₂ hnz hTU
  refine ⟨τ.trans (finCongr hTU).symm, fun I hI => ?_⟩
  rw [hτ I hI, Set.image_image, Set.image_image]
  congr 2

/-! ## Pull-back of eq. (3) through `Π` (first step towards E4) -/

theorem span_mulRow_image {κ r : ℕ} (P : Matrix (Fin κ) (Fin κ) ℂ) (A : Matrix (Fin κ) (Fin r) ℂ)
    (X : Set (Fin r)) :
    Submodule.span ℂ ((mulRow P A).col '' X)
      = (Submodule.span ℂ (A.col '' X)).map P.mulVecLin := by
  rw [Submodule.map_span, Set.image_image]
  congr 1

/-- If the `Π`-images of two column spans agree, the spans agree modulo `ker Π`. -/
theorem span_sup_ker_of_span_mulRow {κ r s : ℕ} (P : Matrix (Fin κ) (Fin κ) ℂ)
    (A : Matrix (Fin κ) (Fin r) ℂ) (B : Matrix (Fin κ) (Fin s) ℂ) (X : Set (Fin r))
    (Y : Set (Fin s))
    (h : Submodule.span ℂ ((mulRow P A).col '' X) = Submodule.span ℂ ((mulRow P B).col '' Y)) :
    Submodule.span ℂ (A.col '' X) ⊔ LinearMap.ker P.mulVecLin
      = Submodule.span ℂ (B.col '' Y) ⊔ LinearMap.ker P.mulVecLin := by
  rw [span_mulRow_image, span_mulRow_image] at h
  rw [← Submodule.comap_map_eq, ← Submodule.comap_map_eq, h]

/-- When `Π` is injective (the `S₁ = ∅`, i.e. `a₁ = 0`, situation), eq. (3) is already a
statement about raw columns. -/
theorem span_eq_of_span_mulRow_of_ker {κ r s : ℕ} (P : Matrix (Fin κ) (Fin κ) ℂ)
    (A : Matrix (Fin κ) (Fin r) ℂ) (B : Matrix (Fin κ) (Fin s) ℂ) (X : Set (Fin r))
    (Y : Set (Fin s)) (hP : ∀ v, P *ᵥ v = 0 → v = 0)
    (h : Submodule.span ℂ ((mulRow P A).col '' X) = Submodule.span ℂ ((mulRow P B).col '' Y)) :
    Submodule.span ℂ (A.col '' X) = Submodule.span ℂ (B.col '' Y) := by
  have hk : LinearMap.ker P.mulVecLin = ⊥ := by
    rw [eq_bot_iff]; intro v hv; exact (Submodule.mem_bot ℂ).2 (hP v hv)
  simpa [hk] using span_sup_ker_of_span_mulRow P A B X Y h

/-! ## E4 — the case split (statements only) -/

theorem exists_index_set_case0 {κ₁ κ₂ κ₃ r a₂ a₃ : ℕ}
    {M₁ : Matrix (Fin κ₁) (Fin r) ℂ} {M₂ : Matrix (Fin κ₂) (Fin r) ℂ}
    {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {N₂ : Matrix (Fin κ₂) (Fin r) ℂ}
    {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (h : IsType M₁ M₂ M₃ 0 a₂ a₃) (hsum : a₂ + a₃ = r - 2)
    (heq : triple M₁ M₂ M₃ = triple N₁ N₂ N₃) :
    ∃ (J : Finset (Fin r)) (σ : Equiv.Perm (Fin r)), 1 ≤ J.card ∧ J.card ≤ r - a₂ - 2 ∧
      Submodule.span ℂ (M₂.col '' (J : Set (Fin r)))
        = Submodule.span ℂ (N₂.col '' (σ '' (J : Set (Fin r)))) := by
  -- SORRY: mode-2 output needs the same construction with modes 1 and 2 exchanged
  --        (StageD6.triple_subCols₂ on the other pair) + |I| ≤ a₃ from exists_small_fiber;
  --        additionally the passage from spans of Π₂-columns (eq. (3)) to spans of raw
  --        M₂/N₂ columns, which is NOT supplied by restricted_lemma1 (see report).
  sorry

theorem exists_index_set_casePos {κ₁ κ₂ κ₃ r a₁ a₂ a₃ : ℕ}
    {M₁ : Matrix (Fin κ₁) (Fin r) ℂ} {M₂ : Matrix (Fin κ₂) (Fin r) ℂ}
    {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {N₂ : Matrix (Fin κ₂) (Fin r) ℂ}
    {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (h : IsType M₁ M₂ M₃ a₁ a₂ a₃) (hsum : a₁ + a₂ + a₃ = r - 2) (ha : 1 ≤ a₁)
    (heq : triple M₁ M₂ M₃ = triple N₁ N₂ N₃) :
    ∃ (J : Finset (Fin r)) (σ : Equiv.Perm (Fin r)), 1 ≤ J.card ∧ J.card ≤ r - a₁ - 2 ∧
      Submodule.span ℂ (M₁.col '' (J : Set (Fin r)))
        = Submodule.span ℂ (N₁.col '' (σ '' (J : Set (Fin r)))) := by
  -- SORRY: needs the eq. (4)-(5) swap (second Lemma 1 with S₁′ = (S₁ \ {p}) ∪ {q}) to pass from
  --        spans of Π₁-columns (eq. (3)) to spans of the raw columns
  sorry

end Kruskal.StageD7
