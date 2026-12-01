import Kruskal.Action
import Kruskal.Hyperplane
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Stage D: the index set `J` and the permutation `σ`

Labels and fibres of a column family (Lemma 1 device), the permutation built
from equal fibre cardinalities, the fibre-span equality, and the statement of the
index-set claim of Theorem 3 (eq. (1)).
Not imported by `Kruskal.lean`.
-/

open Matrix BigOperators

namespace Kruskal.StageD

/-! ## D2.1 labels and fibres -/

/-- The label of column `i`: the column normalised by `cᵀ m_i`. -/
noncomputable def label {κ r : ℕ} (c : Fin κ → ℂ) (M : Matrix (Fin κ) (Fin r) ℂ) (i : Fin r) :
    Fin κ → ℂ := (matVec c M i)⁻¹ • M.col i

/-- The span of the family over `I` is one-dimensional. -/
def IsLine {κ r : ℕ} (v : Fin r → Fin κ → ℂ) (I : Set (Fin r)) : Prop :=
  Module.finrank ℂ (Submodule.span ℂ (v '' I)) = 1

theorem matVec_of_col_eq {κ r : ℕ} (c : Fin κ → ℂ) (M : Matrix (Fin κ) (Fin r) ℂ)
    {i j : Fin r} {t : ℂ} (h : M.col j = t • M.col i) :
    matVec c M j = t * matVec c M i := by
  simp only [matVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have := congrFun h k
  simp only [Matrix.col_apply, Pi.smul_apply, smul_eq_mul] at this
  rw [this]; ring

theorem col_ne_zero {κ r : ℕ} {c : Fin κ → ℂ} {M : Matrix (Fin κ) (Fin r) ℂ}
    (hc : ∀ i, matVec c M i ≠ 0) (i : Fin r) : M.col i ≠ 0 := by
  intro h
  apply hc i
  have := matVec_of_col_eq c M (i := i) (j := i) (t := 0) (by rw [h, zero_smul])
  rw [this, zero_mul]

theorem label_eq_iff_smul {κ r : ℕ} {c : Fin κ → ℂ} {M : Matrix (Fin κ) (Fin r) ℂ}
    (hc : ∀ i, matVec c M i ≠ 0) (i j : Fin r) :
    label c M i = label c M j ↔ ∃ t : ℂ, t ≠ 0 ∧ M.col j = t • M.col i := by
  constructor
  · intro h
    refine ⟨matVec c M j * (matVec c M i)⁻¹, mul_ne_zero (hc j) (inv_ne_zero (hc i)), ?_⟩
    unfold label at h
    rw [mul_smul, h, smul_smul, mul_inv_cancel₀ (hc j), one_smul]
  · rintro ⟨t, ht, h⟩
    unfold label
    rw [h, matVec_of_col_eq c M h, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ ht,
      mul_one]

theorem span_image_smul {V : Type*} [AddCommGroup V] [Module ℂ V] {r : ℕ}
    {t : Fin r → ℂ} {v : Fin r → V} (I : Set (Fin r)) (ht : ∀ i, t i ≠ 0) :
    Submodule.span ℂ ((fun i => t i • v i) '' I) = Submodule.span ℂ (v '' I) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    have : v i = (t i)⁻¹ • (t i • v i) := by rw [smul_smul, inv_mul_cancel₀ (ht i), one_smul]
    rw [SetLike.mem_coe, this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)

/-- A set of columns spans a line iff it is non-empty and all labels agree. -/
theorem isLine_iff {κ r : ℕ} {c : Fin κ → ℂ} {M : Matrix (Fin κ) (Fin r) ℂ}
    (hc : ∀ i, matVec c M i ≠ 0) (I : Set (Fin r)) :
    IsLine M.col I ↔ I.Nonempty ∧ ∀ i ∈ I, ∀ j ∈ I, label c M i = label c M j := by
  constructor
  · intro h
    have hne : I.Nonempty := by
      by_contra hI
      rw [Set.not_nonempty_iff_eq_empty] at hI
      subst hI
      unfold IsLine at h
      rw [Set.image_empty, Submodule.span_empty, finrank_bot] at h
      exact zero_ne_one h
    refine ⟨hne, fun i hi j hj => ?_⟩
    rw [label_eq_iff_smul hc]
    set W := Submodule.span ℂ (M.col '' I)
    let vi : W := ⟨M.col i, Submodule.subset_span ⟨i, hi, rfl⟩⟩
    let vj : W := ⟨M.col j, Submodule.subset_span ⟨j, hj, rfl⟩⟩
    have hvi : vi ≠ 0 := fun e => col_ne_zero hc i (congrArg Subtype.val e)
    obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_nonzero' vi hvi).1 h vj
    have ht' : t • M.col i = M.col j := congrArg Subtype.val ht
    refine ⟨t, ?_, ht'.symm⟩
    rintro rfl
    rw [zero_smul] at ht'
    exact col_ne_zero hc j ht'.symm
  · rintro ⟨⟨i₀, hi₀⟩, hl⟩
    have hspan : Submodule.span ℂ (M.col '' I) = Submodule.span ℂ {M.col i₀} := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨j, hj, rfl⟩
        obtain ⟨t, -, ht⟩ := (label_eq_iff_smul hc i₀ j).1 (hl i₀ hi₀ j hj)
        rw [SetLike.mem_coe, ht]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
      · rw [Submodule.span_le, Set.singleton_subset_iff]
        exact Submodule.subset_span ⟨i₀, hi₀, rfl⟩
    unfold IsLine
    rw [hspan, finrank_span_singleton (col_ne_zero hc i₀)]

/-- Every non-empty fibre of the label spans a line. -/
theorem isLine_fiber {κ r : ℕ} {c : Fin κ → ℂ} {M : Matrix (Fin κ) (Fin r) ℂ}
    (hc : ∀ i, matVec c M i ≠ 0) (j : Fin r) :
    IsLine M.col {i | label c M j = label c M i} := by
  rw [isLine_iff hc]
  exact ⟨⟨j, rfl⟩, fun a ha b hb => (Eq.trans ha.symm hb)⟩

/-- A fibre `{i | label c M i = λ}` spans a line iff it is non-empty. -/
theorem isLine_fiber_iff {κ r : ℕ} {c : Fin κ → ℂ} {M : Matrix (Fin κ) (Fin r) ℂ}
    (hc : ∀ i, matVec c M i ≠ 0) (lam : Fin κ → ℂ) :
    IsLine M.col {i | label c M i = lam} ↔ {i | label c M i = lam}.Nonempty := by
  rw [isLine_iff hc]
  exact ⟨fun h => h.1, fun h => ⟨h, fun a ha b hb => ha.trans hb.symm⟩⟩

/-- The maximal line-spanning sets are exactly the label fibres. -/
theorem maximal_isLine_iff {κ r : ℕ} {c : Fin κ → ℂ} {M : Matrix (Fin κ) (Fin r) ℂ}
    (hc : ∀ i, matVec c M i ≠ 0) (I : Set (Fin r)) :
    Maximal (IsLine M.col) I ↔ ∃ j, I = {i | label c M j = label c M i} := by
  constructor
  · rintro ⟨hI, hmax⟩
    obtain ⟨⟨j, hj⟩, hl⟩ := (isLine_iff hc I).1 hI
    refine ⟨j, le_antisymm (fun i hi => hl j hj i hi) ?_⟩
    exact hmax (isLine_fiber hc j) (fun i hi => hl j hj i hi)
  · rintro ⟨j, rfl⟩
    refine ⟨isLine_fiber hc j, fun J hJ hsub x hx => ?_⟩
    obtain ⟨-, hl⟩ := (isLine_iff hc J).1 hJ
    exact hl j (hsub rfl) x hx

/-! ## D2.2 the permutation -/

theorem exists_perm_of_fiber_card {Λ : Type*} [DecidableEq Λ] {r : ℕ} {f g : Fin r → Λ}
    (h : ∀ x, Fintype.card {i // f i = x} = Fintype.card {i // g i = x}) :
    ∃ σ : Equiv.Perm (Fin r), ∀ i, g (σ i) = f i :=
  ⟨Equiv.ofFiberEquiv (fun x => Fintype.equivOfCardEq (h x)),
    fun i => Equiv.ofFiberEquiv_map _ i⟩

/-! ## D2.3 fibre spans -/

theorem finrank_span_fiber {V Λ : Type*} [DecidableEq Λ] [AddCommGroup V] [Module ℂ V]
    {r : ℕ} {u : Fin r → V} {f : Fin r → Λ} (hu : LinearIndependent ℂ u) (x : Λ) :
    Module.finrank ℂ (Submodule.span ℂ (u '' {i | f i = x})) =
      Fintype.card {i // f i = x} := by
  have hl : LinearIndependent ℂ (fun i : {i // f i = x} => u i) :=
    hu.comp Subtype.val Subtype.val_injective
  have hr : Set.range (fun i : {i // f i = x} => u i) = u '' {i | f i = x} := by
    ext v; simp
  rw [← hr, finrank_span_eq_card hl]

theorem fiber_span_eq {V Λ : Type*} [DecidableEq Λ] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {r : ℕ} {u w : Fin r → V} {f g : Fin r → Λ}
    (hu : LinearIndependent ℂ u) (hw : LinearIndependent ℂ w)
    (hle : ∀ x, Submodule.span ℂ (u '' {i | f i = x}) ≤ Submodule.span ℂ (w '' {i | g i = x})) :
    (∀ x, Submodule.span ℂ (u '' {i | f i = x}) = Submodule.span ℂ (w '' {i | g i = x})) ∧
    (∀ x, Fintype.card {i // f i = x} = Fintype.card {i // g i = x}) := by
  have hcle : ∀ x, Fintype.card {i // f i = x} ≤ Fintype.card {i // g i = x} := by
    intro x
    rw [← finrank_span_fiber hu x, ← finrank_span_fiber hw x]
    exact Submodule.finrank_mono (hle x)
  have hcard : ∀ x, Fintype.card {i // f i = x} = Fintype.card {i // g i = x} := by
    classical
    let T : Finset Λ := Finset.univ.image f ∪ Finset.univ.image g
    have hf : (Finset.univ : Finset (Fin r)).card =
        ∑ x ∈ T, (Finset.univ.filter (fun i => f i = x)).card :=
      Finset.card_eq_sum_card_fiberwise (fun i _ => by simp [T])
    have hg : (Finset.univ : Finset (Fin r)).card =
        ∑ x ∈ T, (Finset.univ.filter (fun i => g i = x)).card :=
      Finset.card_eq_sum_card_fiberwise (fun i _ => by simp [T])
    have hsum : ∑ x ∈ T, Fintype.card {i // f i = x} = ∑ x ∈ T, Fintype.card {i // g i = x} := by
      simp only [Fintype.card_subtype]
      rw [← hf, ← hg]
    have hT := (Finset.sum_eq_sum_iff_of_le (fun x _ => hcle x)).1 hsum
    intro x
    by_cases hx : x ∈ T
    · exact hT x hx
    · have h1 : ∀ i, f i ≠ x := fun i e => hx (by simp [T, ← e])
      have h2 : ∀ i, g i ≠ x := fun i e => hx (by simp [T, ← e])
      rw [Fintype.card_eq_zero_iff.2 ⟨fun i => h1 i.1 i.2⟩,
        Fintype.card_eq_zero_iff.2 ⟨fun i => h2 i.1 i.2⟩]
  refine ⟨fun x => Submodule.eq_of_le_of_finrank_eq (hle x) ?_, hcard⟩
  rw [finrank_span_fiber hu x, finrank_span_fiber hw x, hcard x]

/-! ## D2.4 the index-set claim of Theorem 3 (eq. (1)) -/

/-- The brief's `i = 1` statement is **false as phrased**: for `r = 0` (or whenever
`a₁ ≥ r - 2`) the bound `J.card ≤ r - a₁ - 2 = 0` contradicts `1 ≤ J.card`, while all
hypotheses hold. -/
theorem exists_index_set_brief_false :
    ¬ (∀ (M₁ M₂ M₃ N₁ N₂ N₃ : Matrix (Fin 1) (Fin 0) ℂ),
        IsType M₁ M₂ M₃ 0 0 0 → 0 + 0 + 0 ≤ 0 - 2 →
        triple M₁ M₂ M₃ = triple N₁ N₂ N₃ →
        ∃ (J : Finset (Fin 0)) (σ : Equiv.Perm (Fin 0)),
          1 ≤ J.card ∧ J.card ≤ 0 - 0 - 2 ∧
          Submodule.span ℂ (M₁.col '' (J : Set (Fin 0))) =
            Submodule.span ℂ (N₁.col '' (σ '' (J : Set (Fin 0))))) := by
  intro H
  have hK : ∀ M : Matrix (Fin 1) (Fin 0) ℂ, KRank M (0 - 0) := by
    intro M S _
    exact linearIndependent_empty_type
  obtain ⟨J, -, h1, h2, -⟩ := H 0 0 0 0 0 0 ⟨hK 0, hK 0, hK 0⟩ le_rfl rfl
  omega

/-- The span condition of eq. (1) for a column family pair. -/
def SpanMatch {κ r : ℕ} (M N : Matrix (Fin κ) (Fin r) ℂ) (b : ℕ) : Prop :=
  ∃ (J : Finset (Fin r)) (σ : Equiv.Perm (Fin r)),
    1 ≤ J.card ∧ J.card ≤ r - b - 2 ∧
    Submodule.span ℂ (M.col '' (J : Set (Fin r))) =
      Submodule.span ℂ (N.col '' (σ '' (J : Set (Fin r))))

/-- Corrected claim of Theorem 3, eq. (1), under the normalisations the paper makes
before it (`a₁ + a₂ + a₃ = r - 2`, `a₁ ≤ a₂ ≤ a₃`, `a₂ ≥ 1`; the case `a₁ = a₂ = 0` is
Corollary 2).  The index `i` is existential, as in the paper: the case `a₁ = 0` yields
`i = 2`, the case `a₁ ≥ 1` yields `i = 1`. -/
theorem exists_index_set {κ₁ κ₂ κ₃ r a₁ a₂ a₃ : ℕ} {M₁ : Matrix (Fin κ₁) (Fin r) ℂ}
    {M₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {N₂ : Matrix (Fin κ₂) (Fin r) ℂ}
    {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (h : IsType M₁ M₂ M₃ a₁ a₂ a₃) (hsum : a₁ + a₂ + a₃ = r - 2)
    (h12 : a₁ ≤ a₂) (h23 : a₂ ≤ a₃) (ha₂ : 1 ≤ a₂)
    (heq : triple M₁ M₂ M₃ = triple N₁ N₂ N₃) :
    SpanMatch M₁ N₁ a₁ ∨ SpanMatch M₂ N₂ a₂ ∨ SpanMatch M₃ N₃ a₃ := by
  -- SORRY: needs the Π₃-projection of eq. (2), Lemma 1 on it, the |I| ≤ ⌊(r−a₁−a₂)/2⌋ counting and the eq. (4)-(5) swap
  sorry

end Kruskal.StageD
