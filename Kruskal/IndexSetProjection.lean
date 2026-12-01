import Kruskal.Lemma1ZeroFree
import Kruskal.Act
import Kruskal.ActRank

/-!
# Stage D4: the Π₁/Π₂/Π₃ projection of Rhodes' eq. (2)

Split of `Z`, the projected product identity, full column rank of `Π₁M₁` on the complement,
the half-fibre count, and the (still `sorry`) statement consumed by Stage E.
Not imported by `Kruskal.lean`.
-/

open Matrix BigOperators

namespace Kruskal.StageD4

/-- T1: split a superset of `Z` of size `a₁+a₂` into disjoint pieces of sizes `a₂`, `a₁`. -/
theorem exists_split {r a₁ a₂ : ℕ} (Z : Finset (Fin r)) (hZ : Z.card ≤ a₁ + a₂)
    (hr : a₁ + a₂ ≤ r) :
    ∃ S₁ S₂ : Finset (Fin r), Disjoint S₁ S₂ ∧ S₁.card = a₂ ∧ S₂.card = a₁ ∧ Z ⊆ S₁ ∪ S₂ := by
  classical
  obtain ⟨S, hZS, -, hS⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ Z) hZ
    (by simpa using hr)
  obtain ⟨S₁, hS₁, hc₁⟩ := Finset.exists_subset_card_eq (s := S) (n := a₂) (by omega)
  refine ⟨S₁, S \ S₁, Finset.disjoint_sdiff, hc₁, ?_, ?_⟩
  · rw [Finset.card_sdiff_of_subset hS₁]; omega
  · rwa [Finset.union_sdiff_of_subset hS₁]

/-- T1 corollary: the complement has `a₃ + 2` elements. Correction to the brief: needs
`2 ≤ r` (for `r = 1`, `a₁ = a₂ = a₃ = 0` the complement has one element). -/
theorem card_compl_split {r a₁ a₂ a₃ : ℕ} (hr : 2 ≤ r) (hsum : a₁ + a₂ + a₃ = r - 2)
    {S : Finset (Fin r)} (hS : S.card = a₁ + a₂) : (Finset.univ \ S).card = a₃ + 2 := by
  classical
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
  omega

/-- T2: eq. (2)'s product identity. -/
theorem proj_triple_eq {κ₁ κ₂ κ₃ r : ℕ} (P₁ : Matrix (Fin κ₁) (Fin κ₁) ℂ)
    (P₂ : Matrix (Fin κ₂) (Fin κ₂) ℂ) (P₃ : Matrix (Fin κ₃) (Fin κ₃) ℂ)
    {M₁ : Matrix (Fin κ₁) (Fin r) ℂ} {M₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {N₂ : Matrix (Fin κ₂) (Fin r) ℂ} {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (heq : triple M₁ M₂ M₃ = triple N₁ N₂ N₃) :
    triple (mulRow P₁ M₁) (mulRow P₂ M₂) (mulRow P₃ M₃)
      = triple (mulRow P₁ N₁) (mulRow P₂ N₂) (mulRow P₃ N₃) := by
  funext j k l
  simp only [triple_mulRow₃, triple_mulRow₂, triple_mulRow₁, heq]

/-- T3: the columns of `P M` indexed by `T` are independent when `ker P = span (M.col '' S)`,
`S ∩ T = ∅`, and `|S ∪ T| = r - a₁` columns of `M` are always independent. -/
theorem proj_cols_independent {κ r a₁ a₂ : ℕ} {M : Matrix (Fin κ) (Fin r) ℂ}
    (P : Matrix (Fin κ) (Fin κ) ℂ) (S T : Finset (Fin r))
    (hK : KRank M (r - a₁)) (hS : S.card = a₂) (hT : T.card = r - a₁ - a₂) (hd : Disjoint S T)
    (hker : ∀ v : Fin κ → ℂ,
      P *ᵥ v = 0 ↔ v ∈ Submodule.span ℂ (M.col '' (S : Set (Fin r)))) :
    LinearIndependent ℂ (fun i : T => (mulRow P M).col (i : Fin r)) := by
  classical
  rcases T.eq_empty_or_nonempty with hT0 | hTne
  · subst hT0
    have : IsEmpty (↥(∅ : Finset (Fin r))) := ⟨fun x => Finset.notMem_empty _ x.2⟩
    exact linearIndependent_empty_type
  have hTpos : 0 < T.card := Finset.card_pos.mpr hTne
  have hcard : (T ∪ S).card = r - a₁ := by
    rw [Finset.card_union_of_disjoint hd.symm]; omega
  have hli : LinearIndepOn ℂ M.col ((T : Set (Fin r)) ∪ (S : Set (Fin r))) := by
    have := hK (T ∪ S) hcard
    rw [← Finset.coe_union]
    exact this
  have hdj : Disjoint (T : Set (Fin r)) (S : Set (Fin r)) := by
    rw [Finset.disjoint_coe]; exact hd.symm
  obtain ⟨hTli, -, hspan⟩ := (linearIndepOn_union_iff hdj).mp hli
  have hTli' : LinearIndependent ℂ (fun i : T => M.col (i : Fin r)) := hTli
  have hfun : (fun i : T => (mulRow P M).col (i : Fin r))
      = (Matrix.mulVecLin P) ∘ (fun i : T => M.col (i : Fin r)) := by
    funext i; simp [mulRow_col]
  rw [hfun]
  refine hTli'.map ?_
  have hker' : LinearMap.ker (Matrix.mulVecLin P)
      = Submodule.span ℂ (M.col '' (S : Set (Fin r))) := by
    ext v; simp [hker]
  have hrange : Set.range (fun i : T => M.col (i : Fin r)) = M.col '' (T : Set (Fin r)) := by
    ext v; simp
  rw [hker', hrange]
  exact hspan

/-- T4: some fibre of `f` on `U` has at most half of `U`, provided `f` is non-constant on `U`. -/
theorem exists_small_fiber {ι Λ : Type*} [DecidableEq ι] [DecidableEq Λ] (U : Finset ι)
    (f : ι → Λ) (h : ∃ x ∈ U, ∃ y ∈ U, f x ≠ f y) :
    ∃ x ∈ U, 2 * (U.filter fun i => f i = f x).card ≤ U.card := by
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  have hdisj : Disjoint (U.filter fun i => f i = f x) (U.filter fun i => f i = f y) := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    exact hxy (h1.symm.trans h2)
  have hle : (U.filter fun i => f i = f x).card + (U.filter fun i => f i = f y).card
      ≤ U.card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))
  by_cases hcx : 2 * (U.filter fun i => f i = f x).card ≤ U.card
  · exact ⟨x, hx, hcx⟩
  · exact ⟨y, hy, by omega⟩

/-- T5: the statement Stage E consumes (Rhodes, claim (1) with the set `J`). Not proved. -/
theorem exists_index_set_projected {κ₁ κ₂ κ₃ r a₁ a₂ a₃ : ℕ}
    {M₁ : Matrix (Fin κ₁) (Fin r) ℂ} {M₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {N₂ : Matrix (Fin κ₂) (Fin r) ℂ} {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (h : IsType M₁ M₂ M₃ a₁ a₂ a₃) (hsum : a₁ + a₂ + a₃ = r - 2)
    (heq : triple M₁ M₂ M₃ = triple N₁ N₂ N₃) :
    (∃ (J : Finset (Fin r)) (σ : Equiv.Perm (Fin r)), 1 ≤ J.card ∧ J.card ≤ r - a₁ - 2 ∧
      Submodule.span ℂ (M₁.col '' (J : Set (Fin r)))
        = Submodule.span ℂ (N₁.col '' (σ '' (J : Set (Fin r))))) ∨
    (∃ (J : Finset (Fin r)) (σ : Equiv.Perm (Fin r)), 1 ≤ J.card ∧ J.card ≤ r - a₂ - 2 ∧
      Submodule.span ℂ (M₂.col '' (J : Set (Fin r)))
        = Submodule.span ℂ (N₂.col '' (σ '' (J : Set (Fin r))))) := by
  -- SORRY: needs the existence of Π₁,Π₂,Π₃ with the prescribed nullspaces, |Z| ≤ a₁+a₂
  --        (kernel-dimension bound), the σ-translation back through the reindexing, and the
  --        eq. (4)-(5) swap that moves to i = 1 in the a₁ ≥ 1 case
  sorry

end Kruskal.StageD4
