import Kruskal.StageE4Smaller
import Kruskal.StageE5Projection

/-!
# Stage E6 — the reduction to the smaller instance (mode 1), assembled

From eq. (1) + the normalized type + `SpanMatch` on mode 1, produce the smaller instance.

Works around two defects of earlier bricks (without editing them):
1. `StageE4.smaller_instance` carries an unused, undischargeable `hs1 : s ≤ a₁`;
   `smaller_instance'` is the same theorem without it.
2. `StageE5.exists_projection_mode1` loses the link `s = J.card`;
   `exists_projection_mode1_fixed` reproduces it with `s := J.card`.

Not imported by `Kruskal.lean`.
-/

noncomputable section

open Matrix BigOperators

namespace Kruskal.StageE6

open Kruskal

/-! ## Deliverable 1 — the projection with `s := J.card` -/

theorem exists_projection_mode1_fixed {κ₁ r a₁ : ℕ}
    {M₁ N₁ : Matrix (Fin κ₁) (Fin r) ℂ}
    (J : Finset (Fin r)) (σ : Equiv.Perm (Fin r))
    (hJle : J.card ≤ r - a₁ - 2)
    (hspan : Submodule.span ℂ (M₁.col '' (J : Set (Fin r)))
      = Submodule.span ℂ (N₁.col '' (σ '' (J : Set (Fin r))))) :
    ∃ (hs : J.card ≤ r) (ρ : Equiv.Perm (Fin r)) (P₁ : Matrix (Fin κ₁) (Fin κ₁) ℂ)
      (e' : Fin (r - J.card) → Fin r),
      Function.Injective e' ∧
      (∀ v : Fin κ₁ → ℂ, P₁ *ᵥ v = 0 ↔ v ∈ Submodule.span ℂ
          ((Kruskal.compCols ρ M₁).col '' (StageE2.firstBlock J.card r : Set (Fin r)))) ∧
      (∀ i : Fin r, (∀ j : Fin (r - J.card), e' j ≠ i) →
          (Kruskal.mulRow P₁ (Kruskal.compCols ρ N₁)).col i = 0) := by
  classical
  have hs : J.card ≤ r := by omega
  obtain ⟨ρ₀, hρimg, -⟩ := StageE2.exists_perm_image_eq_firstBlock J J.card rfl
  have hM : Submodule.span ℂ ((compCols ρ₀.symm M₁).col ''
      (StageE2.firstBlock J.card r : Set (Fin r))) =
        Submodule.span ℂ (M₁.col '' (J : Set (Fin r))) := by
    rw [← hρimg]; exact StageE2.span_compCols_image ρ₀ M₁ J
  obtain ⟨P₁, hP₁⟩ :=
    StageD5.exists_matrix_ker_span_cols (compCols ρ₀.symm M₁) (StageE2.firstBlock J.card r)
  set ZN : Finset (Fin r) := (J.image σ).image ρ₀ with hZN
  have hZNc : ZN.card = J.card := by
    rw [hZN, StageE5.card_image_perm, StageE5.card_image_perm]
  obtain ⟨ν, -, hν⟩ := StageE2.exists_perm_image_eq_firstBlock ZN J.card hZNc
  refine ⟨hs, ρ₀.symm, P₁, fun k => ν.symm (shiftEmb J.card r hs k), ?_, hP₁, ?_⟩
  · intro a b hab
    exact shiftEmb_injective J.card r hs (ν.symm.injective hab)
  · intro i hi
    have hiZ : i ∈ ZN := StageE5.mem_of_not_mem_range_shift hs ν hν i hi
    rw [hZN, Finset.mem_image] at hiZ
    obtain ⟨y, hy, rfl⟩ := hiZ
    rw [Finset.mem_image] at hy
    obtain ⟨j, hj, rfl⟩ := hy
    rw [mulRow_col, compCols_col, Equiv.symm_apply_apply]
    refine (hP₁ _).2 ?_
    rw [hM, hspan]
    exact Submodule.subset_span ⟨σ j, ⟨j, Finset.mem_coe.2 hj, rfl⟩, rfl⟩

/-! ## Deliverable 2 — `smaller_instance'` (E4 without the dead `hs1`) -/

theorem smaller_instance' {κ₁ κ₂ κ₃ r s a₁ a₂ a₃ : ℕ} (hs : s ≤ r)
    {P₁ : Matrix (Fin κ₁) (Fin κ₁) ℂ}
    {M₁ : Matrix (Fin κ₁) (Fin r) ℂ} {M₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {N₂ : Matrix (Fin κ₂) (Fin r) ℂ} {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (hker : ∀ v : Fin κ₁ → ℂ, P₁ *ᵥ v = 0 ↔
      v ∈ Submodule.span ℂ (M₁.col '' (StageE2.firstBlock s r : Set (Fin r))))
    (hT : IsType M₁ M₂ M₃ a₁ a₂ a₃) (hsr : s + a₁ ≤ r)
    (heq : Kruskal.triple M₁ M₂ M₃ = Kruskal.triple N₁ N₂ N₃)
    (hsum : a₁ + a₂ + a₃ ≤ r - 2) (hs23 : s ≤ a₂ + a₃)
    (e' : Fin (r - s) → Fin r) (he' : Function.Injective e')
    (hNY : ∀ i : Fin r, (∀ j : Fin (r - s), e' j ≠ i) →
      (Kruskal.mulRow P₁ N₁).col i = 0) :
    IsType (Kruskal.deleteFirstCols s hs (Kruskal.mulRow P₁ M₁))
           (Kruskal.deleteFirstCols s hs M₂) (Kruskal.deleteFirstCols s hs M₃)
           a₁ (max 0 (a₂ - s)) (max 0 (a₃ - s))
    ∧ Kruskal.triple (Kruskal.deleteFirstCols s hs (Kruskal.mulRow P₁ M₁))
        (Kruskal.deleteFirstCols s hs M₂) (Kruskal.deleteFirstCols s hs M₃)
      = Kruskal.triple (Kruskal.compCols e' (Kruskal.mulRow P₁ N₁))
        (Kruskal.compCols e' N₂) (Kruskal.compCols e' N₃)
    ∧ a₁ + max 0 (a₂ - s) + max 0 (a₃ - s) ≤ (r - s) - 2 := by
  refine ⟨⟨?_, StageE4.KRank.deleteFirstCols_max hs hT.2.1,
      StageE4.KRank.deleteFirstCols_max hs hT.2.2⟩,
    ?_, StageE4.sum_bound hsum hs23⟩
  · have h := StageE3.KRank.deleteFirstCols_mulRow_ker_firstBlock hs P₁ M₁ hker hT.1
      (by omega) (Nat.sub_le r a₁)
    rw [show (r - a₁) - s = r - s - a₁ by omega] at h
    exact h
  · have hNX : ∀ i : Fin r, (∀ j : Fin (r - s), shiftEmb s r hs j ≠ i) →
        (Kruskal.mulRow P₁ M₁).col i = 0 := by
      intro i hi
      refine StageE1.col_eq_zero_of_mem_span_ker P₁ M₁ _ hker (StageE2.mem_firstBlock.2 ?_)
      by_contra hlt
      exact hi ⟨(i : ℕ) - s, by omega⟩ (Fin.ext (by simp [shiftEmb]; omega))
    exact StageE4.triple_compCols_congr (shiftEmb s r hs) e' (shiftEmb_injective s r hs) he'
      hNX hNY (StageE1.triple_mulRow_congr heq)

/-! ## Deliverable 3 — the reduction lemma (mode 1) -/

theorem reduce_mode1 {κ₁ κ₂ κ₃ r a₁ a₂ a₃ : ℕ}
    {M₁ : Matrix (Fin κ₁) (Fin r) ℂ} {M₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {N₂ : Matrix (Fin κ₂) (Fin r) ℂ} {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (hT : IsType M₁ M₂ M₃ a₁ a₂ a₃) (hsum : a₁ + a₂ + a₃ = r - 2)
    (heq : Kruskal.triple M₁ M₂ M₃ = Kruskal.triple N₁ N₂ N₃)
    (hsm : Kruskal.StageD.SpanMatch M₁ N₁ a₁) :
    ∃ (s : ℕ) (hs : s ≤ r) (ρ : Equiv.Perm (Fin r)) (P₁ : Matrix (Fin κ₁) (Fin κ₁) ℂ)
      (e' : Fin (r - s) → Fin r),
      1 ≤ s ∧ s + a₁ ≤ r ∧ s ≤ a₂ + a₃ ∧ Function.Injective e' ∧
      IsType (Kruskal.deleteFirstCols s hs (Kruskal.mulRow P₁ (Kruskal.compCols ρ M₁)))
             (Kruskal.deleteFirstCols s hs (Kruskal.compCols ρ M₂))
             (Kruskal.deleteFirstCols s hs (Kruskal.compCols ρ M₃))
             a₁ (max 0 (a₂ - s)) (max 0 (a₃ - s)) ∧
      Kruskal.triple (Kruskal.deleteFirstCols s hs (Kruskal.mulRow P₁ (Kruskal.compCols ρ M₁)))
          (Kruskal.deleteFirstCols s hs (Kruskal.compCols ρ M₂))
          (Kruskal.deleteFirstCols s hs (Kruskal.compCols ρ M₃))
        = Kruskal.triple (Kruskal.compCols e' (Kruskal.mulRow P₁ (Kruskal.compCols ρ N₁)))
          (Kruskal.compCols e' (Kruskal.compCols ρ N₂))
          (Kruskal.compCols e' (Kruskal.compCols ρ N₃)) ∧
      a₁ + max 0 (a₂ - s) + max 0 (a₃ - s) ≤ (r - s) - 2 := by
  obtain ⟨J, σ, hJ1, hJle, hspan⟩ := hsm
  have hsr : J.card + a₁ ≤ r := by omega
  have hs23 : J.card ≤ a₂ + a₃ := by omega
  obtain ⟨hs, ρ, P₁, e', he', hker, hNY⟩ := exists_projection_mode1_fixed J σ hJle hspan
  have heq' := StageE2.triple_compCols_perm ρ heq
  have hT' : IsType (compCols ρ M₁) (compCols ρ M₂) (compCols ρ M₃) a₁ a₂ a₃ :=
    IsType.compCols ρ.injective hT
  obtain ⟨h1, h2, h3⟩ := smaller_instance' hs hker hT' hsr heq' (by omega) hs23 e' he' hNY
  exact ⟨J.card, hs, ρ, P₁, e', hJ1, hsr, hs23, he', h1, h2, h3⟩

/-! ## Optional — mode 2, stated in the natural index order `(M₁, M₂, M₃)` -/

theorem triple_swap12 {κ₁ κ₂ κ₃ r : ℕ} (M₁ : Matrix (Fin κ₁) (Fin r) ℂ)
    (M₂ : Matrix (Fin κ₂) (Fin r) ℂ) (M₃ : Matrix (Fin κ₃) (Fin r) ℂ) :
    Kruskal.triple M₂ M₁ M₃ = fun k j l => Kruskal.triple M₁ M₂ M₃ j k l := by
  funext k j l
  simp only [Kruskal.triple]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem triple_swap12_eq {κ₁ κ₂ κ₃ r : ℕ} {M₁ N₁ : Matrix (Fin κ₁) (Fin r) ℂ}
    {M₂ N₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (heq : Kruskal.triple M₂ M₁ M₃ = Kruskal.triple N₂ N₁ N₃) :
    Kruskal.triple M₁ M₂ M₃ = Kruskal.triple N₁ N₂ N₃ := by
  funext j k l
  have := congrFun (congrFun (congrFun heq k) j) l
  rw [congrFun (congrFun (congrFun (triple_swap12 M₁ M₂ M₃) k) j) l,
    congrFun (congrFun (congrFun (triple_swap12 N₁ N₂ N₃) k) j) l] at this
  exact this

theorem reduce_mode2 {κ₁ κ₂ κ₃ r a₁ a₂ a₃ : ℕ}
    {M₁ : Matrix (Fin κ₁) (Fin r) ℂ} {M₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {N₂ : Matrix (Fin κ₂) (Fin r) ℂ} {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (hT : IsType M₁ M₂ M₃ a₁ a₂ a₃) (hsum : a₁ + a₂ + a₃ = r - 2)
    (heq : Kruskal.triple M₁ M₂ M₃ = Kruskal.triple N₁ N₂ N₃)
    (hsm : Kruskal.StageD.SpanMatch M₂ N₂ a₂) :
    ∃ (s : ℕ) (hs : s ≤ r) (ρ : Equiv.Perm (Fin r)) (P₂ : Matrix (Fin κ₂) (Fin κ₂) ℂ)
      (e' : Fin (r - s) → Fin r),
      1 ≤ s ∧ s + a₂ ≤ r ∧ s ≤ a₁ + a₃ ∧ Function.Injective e' ∧
      IsType (Kruskal.deleteFirstCols s hs (Kruskal.compCols ρ M₁))
             (Kruskal.deleteFirstCols s hs (Kruskal.mulRow P₂ (Kruskal.compCols ρ M₂)))
             (Kruskal.deleteFirstCols s hs (Kruskal.compCols ρ M₃))
             (max 0 (a₁ - s)) a₂ (max 0 (a₃ - s)) ∧
      Kruskal.triple (Kruskal.deleteFirstCols s hs (Kruskal.compCols ρ M₁))
          (Kruskal.deleteFirstCols s hs (Kruskal.mulRow P₂ (Kruskal.compCols ρ M₂)))
          (Kruskal.deleteFirstCols s hs (Kruskal.compCols ρ M₃))
        = Kruskal.triple (Kruskal.compCols e' (Kruskal.compCols ρ N₁))
          (Kruskal.compCols e' (Kruskal.mulRow P₂ (Kruskal.compCols ρ N₂)))
          (Kruskal.compCols e' (Kruskal.compCols ρ N₃)) ∧
      max 0 (a₁ - s) + a₂ + max 0 (a₃ - s) ≤ (r - s) - 2 := by
  have hT' : IsType M₂ M₁ M₃ a₂ a₁ a₃ := ⟨hT.2.1, hT.1, hT.2.2⟩
  have heq' : Kruskal.triple M₂ M₁ M₃ = Kruskal.triple N₂ N₁ N₃ := triple_swap12_eq heq
  obtain ⟨s, hs, ρ, P₂, e', h1, h2, h3, he', hTs, hEq, hB⟩ :=
    reduce_mode1 hT' (by omega) heq' hsm
  refine ⟨s, hs, ρ, P₂, e', h1, h2, by omega, he', ⟨hTs.2.1, hTs.1, hTs.2.2⟩,
    triple_swap12_eq hEq, by omega⟩

end Kruskal.StageE6
