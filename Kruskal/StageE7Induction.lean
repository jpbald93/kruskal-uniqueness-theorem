import Kruskal.StageE6Reduce
import Kruskal.StageENormalize
import Kruskal.IndexSetFinal
import Kruskal.Corollary2

/-!
# Stage E7 — the induction for Theorem 3 (all wiring, one documented hole)

* `IsType.swap12/23/13` — factor swaps for the type hypothesis.
* `Core r`, `Gen r` — the two induction predicates; `core_and_gen` proves both for all `r`
  by strong induction.
* `reduce_mode1'` — `StageE6.reduce_mode1` additionally exporting the kernel property of
  `P₁` and the vanishing of the non-selected columns of `P₁ N₁` (same proof).
* `lift_trimmed` — the paper's last paragraph (rhodes.txt 213–225): the single tagged
  `sorry` of this file.
* `kruskal_general` — the top-level statement for Stage F.

Modes 2 and 3 of the index-set claim are reduced to mode 1 by factor symmetry, so they
need no separate hole.

Not imported by `Kruskal.lean`.
-/

noncomputable section

open Matrix BigOperators

namespace Kruskal.StageE7

open Kruskal

/-! ## Deliverable 0 — factor swaps for `IsType` -/

section Swap

variable {κ₁ κ₂ κ₃ r a₁ a₂ a₃ : ℕ} {M₁ : Matrix (Fin κ₁) (Fin r) ℂ}
    {M₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}

theorem IsType.swap12 (h : IsType M₁ M₂ M₃ a₁ a₂ a₃) : IsType M₂ M₁ M₃ a₂ a₁ a₃ :=
  ⟨h.2.1, h.1, h.2.2⟩

theorem IsType.swap23 (h : IsType M₁ M₂ M₃ a₁ a₂ a₃) : IsType M₁ M₃ M₂ a₁ a₃ a₂ :=
  ⟨h.1, h.2.2, h.2.1⟩

theorem IsType.swap13 (h : IsType M₁ M₂ M₃ a₁ a₂ a₃) : IsType M₃ M₂ M₁ a₃ a₂ a₁ :=
  ⟨h.2.2, h.2.1, h.1⟩

end Swap

/-! ## Deliverable 1 — the two induction predicates -/

/-- The normalized case of Theorem 3: `a₁ + a₂ + a₃ = r - 2`, `a₁ ≤ a₂ ≤ a₃`, `1 ≤ a₂`. -/
def Core (r : ℕ) : Prop :=
  ∀ (κ₁ κ₂ κ₃ a₁ a₂ a₃ : ℕ) (M₁ : Matrix (Fin κ₁) (Fin r) ℂ) (M₂ : Matrix (Fin κ₂) (Fin r) ℂ)
    (M₃ : Matrix (Fin κ₃) (Fin r) ℂ) (N₁ : Matrix (Fin κ₁) (Fin r) ℂ)
    (N₂ : Matrix (Fin κ₂) (Fin r) ℂ) (N₃ : Matrix (Fin κ₃) (Fin r) ℂ),
    a₁ + a₂ + a₃ = r - 2 → a₁ ≤ a₂ → a₂ ≤ a₃ → 1 ≤ a₂ →
    IsType M₁ M₂ M₃ a₁ a₂ a₃ → Kruskal.triple M₁ M₂ M₃ = Kruskal.triple N₁ N₂ N₃ →
    EssentiallyEqual M₁ M₂ M₃ N₁ N₂ N₃

/-- Theorem 3 in general form.  DEVIATION from the brief: carries `2 ≤ r` (for `r = 1` the
statement is the rank-one case, which is not Corollary 2 and is never needed: the smaller
instances produced by the reduction always have `r - s ≥ a₁ + 2 ≥ 2`). -/
def Gen (r : ℕ) : Prop :=
  ∀ (κ₁ κ₂ κ₃ a₁ a₂ a₃ : ℕ) (M₁ : Matrix (Fin κ₁) (Fin r) ℂ) (M₂ : Matrix (Fin κ₂) (Fin r) ℂ)
    (M₃ : Matrix (Fin κ₃) (Fin r) ℂ) (N₁ : Matrix (Fin κ₁) (Fin r) ℂ)
    (N₂ : Matrix (Fin κ₂) (Fin r) ℂ) (N₃ : Matrix (Fin κ₃) (Fin r) ℂ),
    2 ≤ r → a₁ + a₂ + a₃ ≤ r - 2 →
    IsType M₁ M₂ M₃ a₁ a₂ a₃ → Kruskal.triple M₁ M₂ M₃ = Kruskal.triple N₁ N₂ N₃ →
    EssentiallyEqual M₁ M₂ M₃ N₁ N₂ N₃

/-! ## `reduce_mode1'` — `reduce_mode1` with the projection data exported -/

theorem reduce_mode1' {κ₁ κ₂ κ₃ r a₁ a₂ a₃ : ℕ}
    {M₁ : Matrix (Fin κ₁) (Fin r) ℂ} {M₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {N₂ : Matrix (Fin κ₂) (Fin r) ℂ} {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (hT : IsType M₁ M₂ M₃ a₁ a₂ a₃) (hsum : a₁ + a₂ + a₃ = r - 2)
    (heq : Kruskal.triple M₁ M₂ M₃ = Kruskal.triple N₁ N₂ N₃)
    (hsm : Kruskal.StageD.SpanMatch M₁ N₁ a₁) :
    ∃ (s : ℕ) (hs : s ≤ r) (ρ : Equiv.Perm (Fin r)) (P₁ : Matrix (Fin κ₁) (Fin κ₁) ℂ)
      (e' : Fin (r - s) → Fin r),
      1 ≤ s ∧ s + a₁ ≤ r ∧ s ≤ a₂ + a₃ ∧ Function.Injective e' ∧
      (∀ v : Fin κ₁ → ℂ, P₁ *ᵥ v = 0 ↔ v ∈ Submodule.span ℂ
          ((Kruskal.compCols ρ M₁).col '' (StageE2.firstBlock s r : Set (Fin r)))) ∧
      (∀ i : Fin r, (∀ j : Fin (r - s), e' j ≠ i) →
          (Kruskal.mulRow P₁ (Kruskal.compCols ρ N₁)).col i = 0) ∧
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
  obtain ⟨hs, ρ, P₁, e', he', hker, hNY⟩ :=
    StageE6.exists_projection_mode1_fixed J σ hJle hspan
  have heq' := StageE2.triple_compCols_perm ρ heq
  have hT' : IsType (compCols ρ M₁) (compCols ρ M₂) (compCols ρ M₃) a₁ a₂ a₃ :=
    IsType.compCols ρ.injective hT
  obtain ⟨h1, h2, h3⟩ :=
    StageE6.smaller_instance' hs hker hT' hsr heq' (by omega) hs23 e' he' hNY
  exact ⟨J.card, hs, ρ, P₁, e', hJ1, hsr, hs23, he', hker, hNY, h1, h2, h3⟩

/-! ## Deliverable 2 — the lift (the paper's last paragraph)

DEVIATION from the brief: the brief's statement (only `hE` as hypothesis) is false — `hE`
never sees the first `s` columns of `compCols ρ M₂`, `compCols ρ M₃`, which are therefore
unconstrained.  The statement below adds every datum available at the call site: the
induction hypothesis, the original instance (`hT`, `hsum`, `heq`), and all outputs of
`reduce_mode1'`.  It is true (its conclusion is Theorem 3 at `r`). -/

theorem lift_trimmed {κ₁ κ₂ κ₃ r s a₁ a₂ a₃ : ℕ} (hs : s ≤ r)
    {ρ : Equiv.Perm (Fin r)} {P₁ : Matrix (Fin κ₁) (Fin κ₁) ℂ} {e' : Fin (r - s) → Fin r}
    {M₁ : Matrix (Fin κ₁) (Fin r) ℂ} {M₂ : Matrix (Fin κ₂) (Fin r) ℂ}
    {M₃ : Matrix (Fin κ₃) (Fin r) ℂ} {N₁ : Matrix (Fin κ₁) (Fin r) ℂ}
    {N₂ : Matrix (Fin κ₂) (Fin r) ℂ} {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (ih : ∀ r' < r, Gen r')
    (hT : IsType M₁ M₂ M₃ a₁ a₂ a₃) (hsum : a₁ + a₂ + a₃ = r - 2)
    (heq : Kruskal.triple M₁ M₂ M₃ = Kruskal.triple N₁ N₂ N₃)
    (h1s : 1 ≤ s) (hsar : s + a₁ ≤ r) (hs23 : s ≤ a₂ + a₃) (he' : Function.Injective e')
    (hker : ∀ v : Fin κ₁ → ℂ, P₁ *ᵥ v = 0 ↔ v ∈ Submodule.span ℂ
          ((Kruskal.compCols ρ M₁).col '' (StageE2.firstBlock s r : Set (Fin r))))
    (hNY : ∀ i : Fin r, (∀ j : Fin (r - s), e' j ≠ i) →
          (Kruskal.mulRow P₁ (Kruskal.compCols ρ N₁)).col i = 0)
    (hT' : IsType (Kruskal.deleteFirstCols s hs (Kruskal.mulRow P₁ (Kruskal.compCols ρ M₁)))
             (Kruskal.deleteFirstCols s hs (Kruskal.compCols ρ M₂))
             (Kruskal.deleteFirstCols s hs (Kruskal.compCols ρ M₃))
             a₁ (max 0 (a₂ - s)) (max 0 (a₃ - s)))
    (heq' : Kruskal.triple
          (Kruskal.deleteFirstCols s hs (Kruskal.mulRow P₁ (Kruskal.compCols ρ M₁)))
          (Kruskal.deleteFirstCols s hs (Kruskal.compCols ρ M₂))
          (Kruskal.deleteFirstCols s hs (Kruskal.compCols ρ M₃))
        = Kruskal.triple (Kruskal.compCols e' (Kruskal.mulRow P₁ (Kruskal.compCols ρ N₁)))
          (Kruskal.compCols e' (Kruskal.compCols ρ N₂))
          (Kruskal.compCols e' (Kruskal.compCols ρ N₃)))
    (hE : EssentiallyEqual
      (Kruskal.deleteFirstCols s hs (Kruskal.mulRow P₁ (Kruskal.compCols ρ M₁)))
      (Kruskal.deleteFirstCols s hs (Kruskal.compCols ρ M₂))
      (Kruskal.deleteFirstCols s hs (Kruskal.compCols ρ M₃))
      (Kruskal.compCols e' (Kruskal.mulRow P₁ (Kruskal.compCols ρ N₁)))
      (Kruskal.compCols e' (Kruskal.compCols ρ N₂))
      (Kruskal.compCols e' (Kruskal.compCols ρ N₃))) :
    EssentiallyEqual M₁ M₂ M₃ N₁ N₂ N₃ := by
  -- SORRY: the paper's singleton step (rhodes.txt 213–225): from the trimmed equality take the i = 2,3 column correspondence on the tail; eq. (1) at the singleton {j} then pins the remaining column; repeat with i = 3 to get M₁
  sorry

/-! ## The mathematical step: mode 1, then modes 2/3 by symmetry -/

theorem core_mode1 {r : ℕ} (ih : ∀ r' < r, Gen r') {κ₁ κ₂ κ₃ a₁ a₂ a₃ : ℕ}
    {M₁ : Matrix (Fin κ₁) (Fin r) ℂ} {M₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {N₂ : Matrix (Fin κ₂) (Fin r) ℂ} {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (hT : IsType M₁ M₂ M₃ a₁ a₂ a₃) (hsum : a₁ + a₂ + a₃ = r - 2)
    (heq : Kruskal.triple M₁ M₂ M₃ = Kruskal.triple N₁ N₂ N₃)
    (hsm : Kruskal.StageD.SpanMatch M₁ N₁ a₁) :
    EssentiallyEqual M₁ M₂ M₃ N₁ N₂ N₃ := by
  obtain ⟨s, hs, ρ, P₁, e', h1s, hsar, hs23, he', hker, hNY, hT', heq', hbound⟩ :=
    reduce_mode1' hT hsum heq hsm
  have hr2 : 2 ≤ r - s := by omega
  have hE := ih (r - s) (by omega) κ₁ κ₂ κ₃ a₁ (max 0 (a₂ - s)) (max 0 (a₃ - s)) _ _ _ _ _ _
    hr2 hbound hT' heq'
  exact lift_trimmed hs ih hT hsum heq h1s hsar hs23 he' hker hNY hT' heq' hE

theorem core_step {r : ℕ} (ih : ∀ r' < r, Gen r') : Core r := by
  intro κ₁ κ₂ κ₃ a₁ a₂ a₃ M₁ M₂ M₃ N₁ N₂ N₃ hsum h12 h23 ha₂ hT heq
  rcases StageD12.exists_index_set_full hT hsum h12 h23 ha₂ heq with hsm | hsm | hsm
  · exact core_mode1 ih hT hsum heq hsm
  · exact StageENormalize.EssentiallyEqual.swap12
      (core_mode1 ih (IsType.swap12 hT) (by omega) (StageENormalize.triple_swap12 heq) hsm)
  · exact StageENormalize.EssentiallyEqual.swap13
      (core_mode1 ih (IsType.swap13 hT) (by omega) (StageENormalize.triple_swap13 heq) hsm)

/-! ## Normalization: `Gen r` from `Core r` -/

theorem gen_sorted {r : ℕ} (core : Core r) {κ₁ κ₂ κ₃ a₁ a₂ a₃ : ℕ}
    {M₁ : Matrix (Fin κ₁) (Fin r) ℂ} {M₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {N₂ : Matrix (Fin κ₂) (Fin r) ℂ} {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (hr : 2 ≤ r) (h12 : a₁ ≤ a₂) (h23 : a₂ ≤ a₃) (hsum : a₁ + a₂ + a₃ ≤ r - 2)
    (hT : IsType M₁ M₂ M₃ a₁ a₂ a₃)
    (heq : Kruskal.triple M₁ M₂ M₃ = Kruskal.triple N₁ N₂ N₃) :
    EssentiallyEqual M₁ M₂ M₃ N₁ N₂ N₃ := by
  rcases Nat.eq_zero_or_pos a₂ with h0 | hpos
  · have hT0 : IsType M₁ M₂ M₃ 0 0 (r - 2) :=
      StageENormalize.IsType.mono hT (by omega) (by omega) (by omega)
    exact corollary2_proof hr M₁ M₂ M₃ N₁ N₂ N₃ hT0 heq
  · have hT' : IsType M₁ M₂ M₃ a₁ a₂ (r - 2 - a₁ - a₂) :=
      StageENormalize.IsType.mono hT le_rfl le_rfl (by omega)
    exact core κ₁ κ₂ κ₃ a₁ a₂ (r - 2 - a₁ - a₂) M₁ M₂ M₃ N₁ N₂ N₃ (by omega) h12 (by omega)
      hpos hT' heq

theorem gen_step {r : ℕ} (core : Core r) : Gen r := by
  intro κ₁ κ₂ κ₃ a₁ a₂ a₃ M₁ M₂ M₃ N₁ N₂ N₃ hr hsum hT heq
  rcases le_total a₁ a₂ with h12 | h21 <;> rcases le_total a₂ a₃ with h23 | h32 <;>
    rcases le_total a₁ a₃ with h13 | h31
  -- order 1 ≤ 2 ≤ 3
  all_goals first
    | exact gen_sorted core hr h12 h23 hsum hT heq
    -- order 2 ≤ 1 ≤ 3
    | exact StageENormalize.EssentiallyEqual.swap12
        (gen_sorted core hr h21 h13 (by omega) (IsType.swap12 hT)
          (StageENormalize.triple_swap12 heq))
    -- order 1 ≤ 3 ≤ 2
    | exact StageENormalize.EssentiallyEqual.swap23
        (gen_sorted core hr h13 h32 (by omega) (IsType.swap23 hT)
          (StageENormalize.triple_swap23 heq))
    -- order 3 ≤ 2 ≤ 1
    | exact StageENormalize.EssentiallyEqual.swap13
        (gen_sorted core hr h32 h21 (by omega) (IsType.swap13 hT)
          (StageENormalize.triple_swap13 heq))
    -- order 2 ≤ 3 ≤ 1
    | exact StageENormalize.EssentiallyEqual.swap12
        (StageENormalize.EssentiallyEqual.swap23
          (gen_sorted core hr h23 h31 (by omega) (IsType.swap23 (IsType.swap12 hT))
            (StageENormalize.triple_swap23 (StageENormalize.triple_swap12 heq))))
    -- order 3 ≤ 1 ≤ 2
    | exact StageENormalize.EssentiallyEqual.swap13
        (StageENormalize.EssentiallyEqual.swap23
          (gen_sorted core hr h31 h12 (by omega) (IsType.swap23 (IsType.swap13 hT))
            (StageENormalize.triple_swap23 (StageENormalize.triple_swap13 heq))))

/-! ## The induction -/

theorem core_and_gen : ∀ r : ℕ, Core r ∧ Gen r := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    have core_r : Core r := core_step (fun r' h => (ih r' h).2)
    have gen_r : Gen r := gen_step core_r
    exact ⟨core_r, gen_r⟩

/-! ## Deliverable 3 — the top-level statement -/

theorem kruskal_general {κ₁ κ₂ κ₃ r a₁ a₂ a₃ : ℕ} (hr : 2 ≤ r)
    (M₁ : Matrix (Fin κ₁) (Fin r) ℂ) (M₂ : Matrix (Fin κ₂) (Fin r) ℂ)
    (M₃ : Matrix (Fin κ₃) (Fin r) ℂ) (N₁ : Matrix (Fin κ₁) (Fin r) ℂ)
    (N₂ : Matrix (Fin κ₂) (Fin r) ℂ) (N₃ : Matrix (Fin κ₃) (Fin r) ℂ)
    (hT : IsType M₁ M₂ M₃ a₁ a₂ a₃) (hsum : a₁ + a₂ + a₃ ≤ r - 2)
    (heq : Kruskal.triple M₁ M₂ M₃ = Kruskal.triple N₁ N₂ N₃) :
    EssentiallyEqual M₁ M₂ M₃ N₁ N₂ N₃ :=
  (core_and_gen r).2 κ₁ κ₂ κ₃ a₁ a₂ a₃ M₁ M₂ M₃ N₁ N₂ N₃ hr hsum hT heq

end Kruskal.StageE7
