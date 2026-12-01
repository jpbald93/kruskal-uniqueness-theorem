import Kruskal.IndexSetProjection

/-!
# Stage D5: pieces 1 and 2 of the Π-projection of Rhodes' eq. (2)

* Job A: a matrix with prescribed nullspace (`exists_matrix_ker`) and corollaries.
* Job B: at most `m` columns are killed by such a matrix (`card_zero_cols_le`).
Not imported by `Kruskal.lean`.
-/

open Matrix BigOperators

namespace Kruskal.StageD5

/-- Job A: every subspace of `ℂ^κ` is the nullspace of some `κ × κ` matrix. -/
theorem exists_matrix_ker {κ : ℕ} (W : Submodule ℂ (Fin κ → ℂ)) :
    ∃ P : Matrix (Fin κ) (Fin κ) ℂ, ∀ v : Fin κ → ℂ, P *ᵥ v = 0 ↔ v ∈ W := by
  obtain ⟨W', hW'⟩ := Submodule.exists_isCompl W
  let f : (Fin κ → ℂ) →ₗ[ℂ] (Fin κ → ℂ) :=
    W'.subtype ∘ₗ W'.projectionOnto W hW'.symm
  refine ⟨LinearMap.toMatrix' f, fun v => ?_⟩
  rw [LinearMap.toMatrix'_mulVec]
  have hk : LinearMap.ker f = W := by
    simp only [f, LinearMap.ker_comp, Submodule.ker_subtype, Submodule.comap_bot]
    exact Submodule.ker_projectionOnto _
  rw [← hk, LinearMap.mem_ker]

theorem exists_matrix_ker_span_cols {κ r : ℕ} (M : Matrix (Fin κ) (Fin r) ℂ) (S : Finset (Fin r)) :
    ∃ P : Matrix (Fin κ) (Fin κ) ℂ, ∀ v : Fin κ → ℂ,
      P *ᵥ v = 0 ↔ v ∈ Submodule.span ℂ (M.col '' (S : Set (Fin r))) :=
  exists_matrix_ker _

theorem finrank_span_cols_of_independent {κ r : ℕ} {M : Matrix (Fin κ) (Fin r) ℂ}
    (S : Finset (Fin r))
    (h : LinearIndependent ℂ (fun i : S => M.col (i : Fin r))) :
    Module.finrank ℂ (Submodule.span ℂ (M.col '' (S : Set (Fin r)))) = S.card := by
  have hr : Set.range (fun i : S => M.col (i : Fin r)) = M.col '' (S : Set (Fin r)) := by
    ext x; simp
  rw [← hr, finrank_span_eq_card h, Fintype.card_coe]

/-- Job B: if `ker P = W` with `dim W = m` and `M` has K-rank `≥ m+2`, then `P` kills at most
`m` columns of `M`. -/
theorem card_zero_cols_le {κ r m : ℕ} {M : Matrix (Fin κ) (Fin r) ℂ}
    (P : Matrix (Fin κ) (Fin κ) ℂ) (W : Submodule ℂ (Fin κ → ℂ))
    (hker : ∀ v : Fin κ → ℂ, P *ᵥ v = 0 ↔ v ∈ W) (hW : Module.finrank ℂ W = m)
    (hK : KRank M (m + 2)) (hr : m + 2 ≤ r) :
    (Finset.univ.filter fun i => (Kruskal.mulRow P M).col i = 0).card ≤ m := by
  set Z := Finset.univ.filter fun i => (Kruskal.mulRow P M).col i = 0
  by_contra hlt
  replace hlt := Nat.lt_of_not_le hlt
  obtain ⟨T, hTZ, hTc⟩ := Finset.exists_subset_card_eq (s := Z) (n := m + 1) hlt
  obtain ⟨U, hTU, -, hUc⟩ :=
    Finset.exists_subsuperset_card_eq (s := T) (t := Finset.univ) (n := m + 2)
      (Finset.subset_univ _) (by omega) (by simpa using hr)
  have hU := hK U hUc
  have hT : LinearIndependent ℂ (fun i : T => M.col (i : Fin r)) :=
    hU.comp (fun i : T => (⟨i.1, hTU i.2⟩ : U)) (fun a b hab => Subtype.ext (congrArg Subtype.val hab :))
  have hmem : ∀ i : T, M.col (i : Fin r) ∈ W := by
    intro i
    have := hTZ i.2
    simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and, mulRow_col] at this
    exact (hker _).1 this
  have hTW : LinearIndependent ℂ (fun i : T => (⟨M.col (i : Fin r), hmem i⟩ : W)) :=
    LinearIndependent.of_comp W.subtype hT
  have := hTW.fintype_card_le_finrank
  rw [Fintype.card_coe, hTc, hW] at this
  omega

end Kruskal.StageD5
