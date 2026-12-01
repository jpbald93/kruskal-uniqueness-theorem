import Kruskal.StageE5Projection
import Kruskal.IndexSet
import Kruskal.StageE6Reduce
import Kruskal.StageE6Mode23
import Kruskal.StageENormalize

/-!
# Stage EL5 — the paper's "take `J = {j}`" singleton step

The paper's closing move (rhodes.txt 227–232) takes the index set to be a singleton
`J = {j}`.  This file builds the singleton `SpanMatch` and runs the existing reduction on
it with `s = J.card = 1` *pinned* (the `Mode*Reduction` statements of `StageE6`/
`StageE6Mode23` are existential in `s`, so they cannot be used to conclude `s = 1`; we
assemble the same two bricks `StageE6.exists_projection_mode1_fixed` and
`StageE6.smaller_instance'` that `StageE6.reduce_mode1` uses, with `J := {j}`).

Corrections to the brief (see `REPORT_STAGE_EL5_JOHN.md`):
* the brief's `singleton_mode2_reduction` is ill-typed (`P₂ : Matrix (Fin κ₂) (Fin κ₂)`
  applied by `mulRow` to `compCols ρ M₁ : Matrix (Fin κ₁) _`). In mode 2 the projection
  acts on factor 2 and the trimmed type is `(a₁ - 1, a₂, a₃ - 1)`; that is what is proved.
  The brief's shape `(a₁, a₂ - 1, a₃ - 1)` is the *mode-1* singleton step, proved as
  `singleton_mode1_reduction`.
* `hsum : ≤` is kept. `StageE6.smaller_instance'` demands `s ≤ a₂ + a₃` only for its sum
  bound, which with `s = 1` follows from `ha` directly; `smaller_instance_noBound` is that
  brick without the hypothesis (proof copied).

Not imported by `Kruskal.lean`.
-/

noncomputable section

open Matrix BigOperators

namespace Kruskal.StageE8Singleton

open Kruskal

/-- A nonzero multiple gives equality of the spans of the single columns. -/
theorem span_singleton_of_smul {κ r : ℕ} {M N : Matrix (Fin κ) (Fin r) ℂ} {i i' : Fin r} {c : ℂ}
    (hc : c ≠ 0) (h : ∀ x, N x i' = M x i * c) :
    Submodule.span ℂ ({M.col i} : Set (Fin κ → ℂ)) = Submodule.span ℂ ({N.col i'} : Set (Fin κ → ℂ)) := by
  have hN : N.col i' = c • M.col i := by
    funext x
    simp [Matrix.col, h x, mul_comm]
  rw [hN, Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hc)]

/-- The singleton image form of a single-column span equation. -/
theorem span_image_singleton {κ r : ℕ} {M N : Matrix (Fin κ) (Fin r) ℂ} {j : Fin r}
    (σ : Equiv.Perm (Fin r))
    (hspan : Submodule.span ℂ ({M.col j} : Set (Fin κ → ℂ))
      = Submodule.span ℂ ({N.col (σ j)} : Set (Fin κ → ℂ))) :
    Submodule.span ℂ (M.col '' (({j} : Finset (Fin r)) : Set (Fin r)))
      = Submodule.span ℂ (N.col '' (σ '' (({j} : Finset (Fin r)) : Set (Fin r)))) := by
  simpa [Finset.coe_singleton, Set.image_singleton] using hspan

/-- The singleton index set `J = {j}` is a `SpanMatch` as soon as the two single columns match and
`1 ≤ r - b - 2`. -/
theorem spanMatch_singleton {κ r b : ℕ} {M N : Matrix (Fin κ) (Fin r) ℂ} {j : Fin r}
    (hb : 1 ≤ r - b - 2) (σ : Equiv.Perm (Fin r))
    (hspan : Submodule.span ℂ ({M.col j} : Set (Fin κ → ℂ))
      = Submodule.span ℂ ({N.col (σ j)} : Set (Fin κ → ℂ))) :
    Kruskal.StageD.SpanMatch M N b :=
  ⟨{j}, σ, by simp, by simpa using hb, span_image_singleton σ hspan⟩

/-- With `s = 1` the trimmed instance has type `(a₁, a₂-1, a₃-1)` at `r-1`, and its sum bound holds. -/
theorem sum_bound_singleton {r a₁ a₂ a₃ : ℕ} (hsum : a₁ + a₂ + a₃ = r - 2) (h2 : 1 ≤ a₂) (h3 : 1 ≤ a₃) :
    a₁ + (a₂ - 1) + (a₃ - 1) ≤ (r - 1) - 2 := by
  omega

/-- Mode-2 analogue of `sum_bound_singleton`: the trimmed type is `(a₁-1, a₂, a₃-1)`. -/
theorem sum_bound_singleton_mode2 {r a₁ a₂ a₃ : ℕ} (hsum : a₁ + a₂ + a₃ ≤ r - 2)
    (ha : 1 ≤ r - a₂ - 2) :
    (a₁ - 1) + a₂ + (a₃ - 1) ≤ (r - 1) - 2 := by
  omega

/-- `StageE6.smaller_instance'` without its (sum-bound-only) hypothesis `s ≤ a₂ + a₃`
and without the sum bound in the conclusion. Proof copied from `StageE6`. -/
theorem smaller_instance_noBound {κ₁ κ₂ κ₃ r s a₁ a₂ a₃ : ℕ} (hs : s ≤ r)
    {P₁ : Matrix (Fin κ₁) (Fin κ₁) ℂ}
    {M₁ : Matrix (Fin κ₁) (Fin r) ℂ} {M₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {N₂ : Matrix (Fin κ₂) (Fin r) ℂ} {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (hker : ∀ v : Fin κ₁ → ℂ, P₁ *ᵥ v = 0 ↔
      v ∈ Submodule.span ℂ (M₁.col '' (StageE2.firstBlock s r : Set (Fin r))))
    (hT : IsType M₁ M₂ M₃ a₁ a₂ a₃) (hsr : s + a₁ ≤ r)
    (heq : Kruskal.triple M₁ M₂ M₃ = Kruskal.triple N₁ N₂ N₃)
    (e' : Fin (r - s) → Fin r) (he' : Function.Injective e')
    (hNY : ∀ i : Fin r, (∀ j : Fin (r - s), e' j ≠ i) →
      (Kruskal.mulRow P₁ N₁).col i = 0) :
    IsType (Kruskal.deleteFirstCols s hs (Kruskal.mulRow P₁ M₁))
           (Kruskal.deleteFirstCols s hs M₂) (Kruskal.deleteFirstCols s hs M₃)
           a₁ (max 0 (a₂ - s)) (max 0 (a₃ - s))
    ∧ Kruskal.triple (Kruskal.deleteFirstCols s hs (Kruskal.mulRow P₁ M₁))
        (Kruskal.deleteFirstCols s hs M₂) (Kruskal.deleteFirstCols s hs M₃)
      = Kruskal.triple (Kruskal.compCols e' (Kruskal.mulRow P₁ N₁))
        (Kruskal.compCols e' N₂) (Kruskal.compCols e' N₃) := by
  refine ⟨⟨?_, StageE4.KRank.deleteFirstCols_max hs hT.2.1,
      StageE4.KRank.deleteFirstCols_max hs hT.2.2⟩, ?_⟩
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

/-- **Mode 1 singleton step** (the brief's `(a₁, a₂-1, a₃-1)` shape). -/
theorem singleton_mode1_reduction {κ₁ κ₂ κ₃ r a₁ a₂ a₃ : ℕ}
    {M₁ : Matrix (Fin κ₁) (Fin r) ℂ} {M₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {N₂ : Matrix (Fin κ₂) (Fin r) ℂ} {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (hT : IsType M₁ M₂ M₃ a₁ a₂ a₃) (hsum : a₁ + a₂ + a₃ ≤ r - 2)
    (heq : Kruskal.triple M₁ M₂ M₃ = Kruskal.triple N₁ N₂ N₃)
    (j : Fin r) (σ : Equiv.Perm (Fin r)) (ha : 1 ≤ r - a₁ - 2)
    (hspan : Submodule.span ℂ ({M₁.col j} : Set (Fin κ₁ → ℂ))
      = Submodule.span ℂ ({N₁.col (σ j)} : Set (Fin κ₁ → ℂ))) :
    ∃ (hs : 1 ≤ r) (ρ : Equiv.Perm (Fin r)) (P₁ : Matrix (Fin κ₁) (Fin κ₁) ℂ)
      (e' : Fin (r - 1) → Fin r),
      Function.Injective e' ∧
      (∀ v : Fin κ₁ → ℂ, P₁ *ᵥ v = 0 ↔ v ∈ Submodule.span ℂ
        ((Kruskal.compCols ρ M₁).col '' (StageE2.firstBlock 1 r : Set (Fin r)))) ∧
      (∀ i : Fin r, (∀ jj : Fin (r - 1), e' jj ≠ i) →
        (Kruskal.mulRow P₁ (Kruskal.compCols ρ N₁)).col i = 0) ∧
      IsType (Kruskal.deleteFirstCols 1 hs (Kruskal.mulRow P₁ (Kruskal.compCols ρ M₁)))
             (Kruskal.deleteFirstCols 1 hs (Kruskal.compCols ρ M₂))
             (Kruskal.deleteFirstCols 1 hs (Kruskal.compCols ρ M₃))
             a₁ (a₂ - 1) (a₃ - 1) ∧
      Kruskal.triple (Kruskal.deleteFirstCols 1 hs (Kruskal.mulRow P₁ (Kruskal.compCols ρ M₁)))
          (Kruskal.deleteFirstCols 1 hs (Kruskal.compCols ρ M₂))
          (Kruskal.deleteFirstCols 1 hs (Kruskal.compCols ρ M₃))
        = Kruskal.triple (Kruskal.compCols e' (Kruskal.mulRow P₁ (Kruskal.compCols ρ N₁)))
          (Kruskal.compCols e' (Kruskal.compCols ρ N₂))
          (Kruskal.compCols e' (Kruskal.compCols ρ N₃)) ∧
      a₁ + (a₂ - 1) + (a₃ - 1) ≤ (r - 1) - 2 := by
  have hJle : ({j} : Finset (Fin r)).card ≤ r - a₁ - 2 := by simpa using ha
  obtain ⟨hs, ρ, P₁, e', he', hker, hNY⟩ :=
    StageE6.exists_projection_mode1_fixed (M₁ := M₁) (N₁ := N₁) {j} σ hJle
      (span_image_singleton σ hspan)
  have heq' := StageE2.triple_compCols_perm ρ heq
  have hT' : IsType (compCols ρ M₁) (compCols ρ M₂) (compCols ρ M₃) a₁ a₂ a₃ :=
    IsType.compCols ρ.injective hT
  obtain ⟨hT₁, hE₁⟩ := smaller_instance_noBound (s := 1) hs hker hT' (by omega) heq'
    e' he' hNY
  simp only [Nat.zero_max] at hT₁
  exact ⟨hs, ρ, P₁, e', he', hker, hNY, hT₁, hE₁, by omega⟩

/-- **The stage's point (mode 2, corrected).** A singleton mode-2 index set gives the whole
`(r-1)`-instance: relabelling, projection `P₂` on factor 2, the embedded `e'`, the kernel and
zero-column facts, the type at `r-1` with `(a₁-1, a₂, a₃-1)`, the trimmed triple equality and
the sum bound. -/
theorem singleton_mode2_reduction {κ₁ κ₂ κ₃ r a₁ a₂ a₃ : ℕ}
    {M₁ : Matrix (Fin κ₁) (Fin r) ℂ} {M₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {N₂ : Matrix (Fin κ₂) (Fin r) ℂ} {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (hT : IsType M₁ M₂ M₃ a₁ a₂ a₃) (hsum : a₁ + a₂ + a₃ ≤ r - 2)
    (heq : Kruskal.triple M₁ M₂ M₃ = Kruskal.triple N₁ N₂ N₃)
    (j : Fin r) (σ : Equiv.Perm (Fin r)) (ha : 1 ≤ r - a₂ - 2)
    (hspan : Submodule.span ℂ ({M₂.col j} : Set (Fin κ₂ → ℂ))
      = Submodule.span ℂ ({N₂.col (σ j)} : Set (Fin κ₂ → ℂ))) :
    ∃ (hs : 1 ≤ r) (ρ : Equiv.Perm (Fin r)) (P₂ : Matrix (Fin κ₂) (Fin κ₂) ℂ)
      (e' : Fin (r - 1) → Fin r),
      Function.Injective e' ∧
      (∀ v : Fin κ₂ → ℂ, P₂ *ᵥ v = 0 ↔ v ∈ Submodule.span ℂ
        ((Kruskal.compCols ρ M₂).col '' (StageE2.firstBlock 1 r : Set (Fin r)))) ∧
      (∀ i : Fin r, (∀ jj : Fin (r - 1), e' jj ≠ i) →
        (Kruskal.mulRow P₂ (Kruskal.compCols ρ N₂)).col i = 0) ∧
      IsType (Kruskal.deleteFirstCols 1 hs (Kruskal.compCols ρ M₁))
             (Kruskal.deleteFirstCols 1 hs (Kruskal.mulRow P₂ (Kruskal.compCols ρ M₂)))
             (Kruskal.deleteFirstCols 1 hs (Kruskal.compCols ρ M₃))
             (a₁ - 1) a₂ (a₃ - 1) ∧
      Kruskal.triple (Kruskal.deleteFirstCols 1 hs (Kruskal.compCols ρ M₁))
          (Kruskal.deleteFirstCols 1 hs (Kruskal.mulRow P₂ (Kruskal.compCols ρ M₂)))
          (Kruskal.deleteFirstCols 1 hs (Kruskal.compCols ρ M₃))
        = Kruskal.triple (Kruskal.compCols e' (Kruskal.compCols ρ N₁))
          (Kruskal.compCols e' (Kruskal.mulRow P₂ (Kruskal.compCols ρ N₂)))
          (Kruskal.compCols e' (Kruskal.compCols ρ N₃)) ∧
      (a₁ - 1) + a₂ + (a₃ - 1) ≤ (r - 1) - 2 := by
  obtain ⟨hs, ρ, P₂, e', he', hker, hNY, hT₁, hE₁, hB₁⟩ :=
    singleton_mode1_reduction (StageE6Mode23.IsType.swap12 hT) (by omega)
      (StageENormalize.triple_swap12 heq) j σ ha hspan
  exact ⟨hs, ρ, P₂, e', he', hker, hNY, StageE6Mode23.IsType.swap12 hT₁,
    StageENormalize.triple_swap12 hE₁, by omega⟩

/-- The singleton hypothesis `ha` in the lift's setting: from `1 ≤ s ≤ a₂ + a₃`, `a₂ ≤ a₃` and
`a₁ + a₂ + a₃ = r - 2` we get `a₃ ≥ 1`, hence `r - a₂ - 2 = a₁ + a₃ ≥ 1`. -/
theorem ha_of_lift {r s a₁ a₂ a₃ : ℕ} (hsum : a₁ + a₂ + a₃ = r - 2) (h1s : 1 ≤ s)
    (hs23 : s ≤ a₂ + a₃) (h23 : a₂ ≤ a₃) : 1 ≤ r - a₂ - 2 := by
  omega

end Kruskal.StageE8Singleton
