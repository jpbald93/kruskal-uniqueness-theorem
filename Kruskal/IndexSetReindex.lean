import Kruskal.IndexSetProjection
import Kruskal.IndexSetProj2
import Kruskal.Lemma1ZeroFree
import Mathlib.Logic.Equiv.Fintype

/-!
# Stage D6: cutting the projected triple down to `a₃ + 2` columns

Rhodes' eq. (2): after the projections Π₁, Π₂, Π₃ the columns killed on the M side (indices in
`S`) and on the N side (indices in `[a₁+a₂]`) can be dropped, leaving two triples with
`a₃ + 2` columns.  Not imported by `Kruskal.lean`.
-/

open Matrix BigOperators

namespace Kruskal.StageD6

/-- `M` restricted to the columns in `T`, indexed by `Fin T.card`. -/
noncomputable def subCols {κ r : ℕ} (M : Matrix (Fin κ) (Fin r) ℂ) (T : Finset (Fin r)) :
    Matrix (Fin κ) (Fin T.card) ℂ := fun j a => M j (T.equivFin.symm a : Fin r)

/-- R1 core: if every index outside `T` makes the summand vanish, the triple product only
sees the columns in `T`.  Hypothesis: for each `i ∉ T`, one of the three columns is zero. -/
theorem triple_subCols_of {κ₁ κ₂ κ₃ r : ℕ} (M₁ : Matrix (Fin κ₁) (Fin r) ℂ)
    (M₂ : Matrix (Fin κ₂) (Fin r) ℂ) (M₃ : Matrix (Fin κ₃) (Fin r) ℂ) (T : Finset (Fin r))
    (h : ∀ i, i ∉ T → M₁.col i = 0 ∨ M₂.col i = 0 ∨ M₃.col i = 0) :
    triple M₁ M₂ M₃ = triple (subCols M₁ T) (subCols M₂ T) (subCols M₃ T) := by
  funext j k l
  simp only [triple, subCols]
  rw [← Finset.sum_subset (Finset.subset_univ T)]
  · rw [← Finset.sum_coe_sort T]
    exact (Equiv.sum_comp T.equivFin.symm
      (fun x : T => M₁ j x * M₂ k x * M₃ l x)).symm
  · intro i _ hi
    rcases h i hi with h1 | h2 | h3
    · have := congrFun h1 j; simp only [Matrix.col_apply, Pi.zero_apply] at this; simp [this]
    · have := congrFun h2 k; simp only [Matrix.col_apply, Pi.zero_apply] at this; simp [this]
    · have := congrFun h3 l; simp only [Matrix.col_apply, Pi.zero_apply] at this; simp [this]

/-- R1 as in the brief (all three modes vanish outside `T`). -/
theorem triple_subCols {κ₁ κ₂ κ₃ r : ℕ} (M₁ : Matrix (Fin κ₁) (Fin r) ℂ)
    (M₂ : Matrix (Fin κ₂) (Fin r) ℂ) (M₃ : Matrix (Fin κ₃) (Fin r) ℂ) (T : Finset (Fin r))
    (h₁ : ∀ i, i ∉ T → M₁.col i = 0) (_h₂ : ∀ i, i ∉ T → M₂.col i = 0)
    (_h₃ : ∀ i, i ∉ T → M₃.col i = 0) :
    triple M₁ M₂ M₃ = triple (subCols M₁ T) (subCols M₂ T) (subCols M₃ T) :=
  triple_subCols_of M₁ M₂ M₃ T fun i hi => Or.inl (h₁ i hi)

/-- R1 two-hypothesis variant: outside `T`, every index lies in `S₁` (first mode vanishes) or
in `S₂` (second mode vanishes). -/
theorem triple_subCols₂ {κ₁ κ₂ κ₃ r : ℕ} (M₁ : Matrix (Fin κ₁) (Fin r) ℂ)
    (M₂ : Matrix (Fin κ₂) (Fin r) ℂ) (M₃ : Matrix (Fin κ₃) (Fin r) ℂ) (S₁ S₂ T : Finset (Fin r))
    (hcov : ∀ i, i ∉ T → i ∈ S₁ ∨ i ∈ S₂)
    (h₁ : ∀ i ∈ S₁, M₁.col i = 0) (h₂ : ∀ i ∈ S₂, M₂.col i = 0) :
    triple M₁ M₂ M₃ = triple (subCols M₁ T) (subCols M₂ T) (subCols M₃ T) :=
  triple_subCols_of M₁ M₂ M₃ T fun i hi =>
    (hcov i hi).elim (fun h => Or.inl (h₁ i h)) (fun h => Or.inr (Or.inl (h₂ i h)))

/-- R1 third-mode variant (used on the N side). -/
theorem triple_subCols₃ {κ₁ κ₂ κ₃ r : ℕ} (M₁ : Matrix (Fin κ₁) (Fin r) ℂ)
    (M₂ : Matrix (Fin κ₂) (Fin r) ℂ) (M₃ : Matrix (Fin κ₃) (Fin r) ℂ) (T : Finset (Fin r))
    (h₃ : ∀ i, i ∉ T → M₃.col i = 0) :
    triple M₁ M₂ M₃ = triple (subCols M₁ T) (subCols M₂ T) (subCols M₃ T) :=
  triple_subCols_of M₁ M₂ M₃ T fun i hi => Or.inr (Or.inr (h₃ i hi))

/-- R2: the M-side cut.  (`hd` is not needed; kept for the brief's signature.) -/
theorem triple_mulRow_subCols {κ₁ κ₂ κ₃ r : ℕ} {M₁ : Matrix (Fin κ₁) (Fin r) ℂ}
    {M₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (P₁ : Matrix (Fin κ₁) (Fin κ₁) ℂ) (P₂ : Matrix (Fin κ₂) (Fin κ₂) ℂ)
    (P₃ : Matrix (Fin κ₃) (Fin κ₃) ℂ) (S₁ S₂ S T : Finset (Fin r))
    (hT : S = S₁ ∪ S₂) (_hd : Disjoint S₁ S₂) (hcom : T = Finset.univ \ S)
    (hz₁ : ∀ i ∈ S₁, P₁ *ᵥ M₁.col i = 0) (hz₂ : ∀ i ∈ S₂, P₂ *ᵥ M₂.col i = 0) :
    triple (mulRow P₁ M₁) (mulRow P₂ M₂) (mulRow P₃ M₃)
      = triple (subCols (mulRow P₁ M₁) T) (subCols (mulRow P₂ M₂) T)
          (subCols (mulRow P₃ M₃) T) := by
  refine triple_subCols₂ _ _ _ S₁ S₂ T ?_ ?_ ?_
  · intro i hi
    subst hcom hT
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_not] at hi
    exact hi
  · intro i hi; rw [mulRow_col]; exact hz₁ i hi
  · intro i hi; rw [mulRow_col]; exact hz₂ i hi

/-- R3: the restricted identity of eq. (2), with a general `U` (N side) and the hypothesis that
`Π₃` kills the `N₃`-columns outside `U`. -/
theorem triple_restricted_eq {κ₁ κ₂ κ₃ r : ℕ} {M₁ : Matrix (Fin κ₁) (Fin r) ℂ}
    {M₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {N₂ : Matrix (Fin κ₂) (Fin r) ℂ}
    {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (P₁ : Matrix (Fin κ₁) (Fin κ₁) ℂ) (P₂ : Matrix (Fin κ₂) (Fin κ₂) ℂ)
    (P₃ : Matrix (Fin κ₃) (Fin κ₃) ℂ) (S₁ S₂ S T U : Finset (Fin r))
    (heq : triple M₁ M₂ M₃ = triple N₁ N₂ N₃)
    (hS : S = S₁ ∪ S₂) (hd : Disjoint S₁ S₂) (hT : T = Finset.univ \ S)
    (hz₁ : ∀ i ∈ S₁, P₁ *ᵥ M₁.col i = 0) (hz₂ : ∀ i ∈ S₂, P₂ *ᵥ M₂.col i = 0)
    (hN : ∀ i, i ∉ U → P₃ *ᵥ N₃.col i = 0) :
    triple (subCols (mulRow P₁ M₁) T) (subCols (mulRow P₂ M₂) T) (subCols (mulRow P₃ M₃) T)
      = triple (subCols (mulRow P₁ N₁) U) (subCols (mulRow P₂ N₂) U)
          (subCols (mulRow P₃ N₃) U) := by
  rw [← triple_mulRow_subCols P₁ P₂ P₃ S₁ S₂ S T hS hd hT hz₁ hz₂,
    StageD4.proj_triple_eq P₁ P₂ P₃ heq]
  exact triple_subCols₃ _ _ _ U fun i hi => by rw [mulRow_col]; exact hN i hi

/-- R3 with the paper's `U = [r] \ [a₁+a₂]` (filter form). -/
theorem triple_restricted_eq' {κ₁ κ₂ κ₃ r a₁ a₂ : ℕ} {M₁ : Matrix (Fin κ₁) (Fin r) ℂ}
    {M₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {N₂ : Matrix (Fin κ₂) (Fin r) ℂ}
    {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (P₁ : Matrix (Fin κ₁) (Fin κ₁) ℂ) (P₂ : Matrix (Fin κ₂) (Fin κ₂) ℂ)
    (P₃ : Matrix (Fin κ₃) (Fin κ₃) ℂ) (S₁ S₂ S T U : Finset (Fin r))
    (heq : triple M₁ M₂ M₃ = triple N₁ N₂ N₃)
    (hS : S = S₁ ∪ S₂) (hd : Disjoint S₁ S₂) (hT : T = Finset.univ \ S)
    (hU : U = Finset.univ \ Finset.univ.filter fun i : Fin r => (i : ℕ) < a₁ + a₂)
    (hz₁ : ∀ i ∈ S₁, P₁ *ᵥ M₁.col i = 0) (hz₂ : ∀ i ∈ S₂, P₂ *ᵥ M₂.col i = 0)
    (hN : ∀ i : Fin r, (i : ℕ) < a₁ + a₂ → P₃ *ᵥ N₃.col i = 0) :
    triple (subCols (mulRow P₁ M₁) T) (subCols (mulRow P₂ M₂) T) (subCols (mulRow P₃ M₃) T)
      = triple (subCols (mulRow P₁ N₁) U) (subCols (mulRow P₂ N₂) U)
          (subCols (mulRow P₃ N₃) U) :=
  triple_restricted_eq P₁ P₂ P₃ S₁ S₂ S T U heq hS hd hT hz₁ hz₂ fun i hi =>
    hN i (by subst hU; simpa using hi)

/-- R4 bookkeeping: a bijection `σ' : Fin T.card ≃ Fin U.card` (e.g. the permutation produced by
Lemma 1 on the restricted triple, after `T.card = U.card = a₃+2` is used) extends to a permutation
of `Fin r` mapping `T` onto `U` and agreeing with `σ'` through the `equivFin`s. -/
theorem exists_perm_extend {r : ℕ} (T U : Finset (Fin r)) (σ' : Fin T.card ≃ Fin U.card) :
    ∃ σ : Equiv.Perm (Fin r),
      (∀ a : Fin T.card, σ (T.equivFin.symm a) = U.equivFin.symm (σ' a)) ∧
      σ '' (T : Set (Fin r)) = (U : Set (Fin r)) := by
  classical
  let e : {x // x ∈ T} ≃ {x // x ∈ U} := T.equivFin.trans (σ'.trans U.equivFin.symm)
  refine ⟨e.extendSubtype, ?_, ?_⟩
  · intro a
    rw [Equiv.extendSubtype_apply_of_mem e _ (T.equivFin.symm a).2]
    simp [e]
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact Equiv.extendSubtype_mem e x hx
    · intro hy
      refine ⟨(e.symm ⟨y, hy⟩ : Fin r), (e.symm ⟨y, hy⟩).2, ?_⟩
      rw [Equiv.extendSubtype_apply_of_mem e _ (e.symm ⟨y, hy⟩).2]
      simp

/-- R4: the transport statement consumed downstream. -/
theorem exists_index_set_of_restricted {κ₁ κ₂ κ₃ r a₁ a₂ a₃ : ℕ}
    {M₁ : Matrix (Fin κ₁) (Fin r) ℂ} {M₂ : Matrix (Fin κ₂) (Fin r) ℂ}
    {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {N₂ : Matrix (Fin κ₂) (Fin r) ℂ}
    {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (h : IsType M₁ M₂ M₃ a₁ a₂ a₃) (hsum : a₁ + a₂ + a₃ = r - 2)
    (heq : triple M₁ M₂ M₃ = triple N₁ N₂ N₃) :
    ∃ (J : Finset (Fin r)) (σ : Equiv.Perm (Fin r)), 1 ≤ J.card ∧ J.card ≤ r - a₁ - 2 ∧
      Submodule.span ℂ (M₁.col '' (J : Set (Fin r)))
        = Submodule.span ℂ (N₁.col '' (σ '' (J : Set (Fin r)))) := by
  -- SORRY: needs (i) construction of P₁,P₂,P₃ with the kernel conditions (StageD5) and the
  --        N-side kernel condition `hN` for Π₃ on columns `[a₁+a₂]` of N₃; (ii) R3 to get the
  --        restricted (a₃+2)-column identity; (iii) the restricted triple being of type
  --        (a₃+2; 0,0,a₃+1) (StageD4.proj_cols_independent, transported through subCols) and
  --        Lemma 1 (StageD3C.lemma1_mode1') on it; (iv) half-fibre choice of I
  --        (StageD4.exists_small_fiber); (v) pulling spans of Π₁-images back to spans of M₁/N₁
  --        columns and σ back via `exists_perm_extend`. Also: J.card ≤ r - a₁ - 2 needs
  --        checking against the paper's bound (unverified).
  sorry

end Kruskal.StageD6
