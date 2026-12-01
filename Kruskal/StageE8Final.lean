import Kruskal.StageE8LiftAssemble
import Kruskal.StageE7Induction

/-!
# Stage G — the Theorem 3 induction, re-pointed at the assembled lift

Verbatim copy of `Core`, `Gen`, `core_mode1`, `core_step`, `gen_sorted`, `gen_step`,
`core_and_gen`, `kruskal_general` from `Kruskal.StageE7Induction`, with the single change that
`core_mode1` calls `StageE8LiftAssemble.lift_trimmed_assembled` instead of the raw-`sorry`
`StageE7.lift_trimmed`.  `reduce_mode1'` and the `IsType.swap*` lemmas are reused from
`StageE7` (sorry-free).  The only remaining hole reachable from `kruskal_general` is
`StageE8LiftAssemble.deleted_block_match`.
-/

noncomputable section

open Matrix BigOperators

namespace Kruskal.StageE8Final

open Kruskal

/-! ## The two induction predicates -/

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

/-! ## The mathematical step: mode 1, then modes 2/3 by symmetry -/

theorem core_mode1 {r : ℕ} (ih : ∀ r' < r, Gen r') {κ₁ κ₂ κ₃ a₁ a₂ a₃ : ℕ}
    {M₁ : Matrix (Fin κ₁) (Fin r) ℂ} {M₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {N₂ : Matrix (Fin κ₂) (Fin r) ℂ} {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (hT : IsType M₁ M₂ M₃ a₁ a₂ a₃) (hsum : a₁ + a₂ + a₃ = r - 2)
    (heq : Kruskal.triple M₁ M₂ M₃ = Kruskal.triple N₁ N₂ N₃)
    (hsm : Kruskal.StageD.SpanMatch M₁ N₁ a₁) :
    EssentiallyEqual M₁ M₂ M₃ N₁ N₂ N₃ := by
  obtain ⟨s, hs, ρ, P₁, e', h1s, hsar, hs23, he', hker, hNY, hT', heq', hbound⟩ :=
    StageE7.reduce_mode1' hT hsum heq hsm
  have hr2 : 2 ≤ r - s := by omega
  have hE := ih (r - s) (by omega) κ₁ κ₂ κ₃ a₁ (max 0 (a₂ - s)) (max 0 (a₃ - s)) _ _ _ _ _ _
    hr2 hbound hT' heq'
  exact Kruskal.StageE8LiftAssemble.lift_trimmed_assembled hs ih hT hsum heq h1s hsar hs23 he' hker hNY hT' heq' hE

theorem core_step {r : ℕ} (ih : ∀ r' < r, Gen r') : Core r := by
  intro κ₁ κ₂ κ₃ a₁ a₂ a₃ M₁ M₂ M₃ N₁ N₂ N₃ hsum h12 h23 ha₂ hT heq
  rcases StageD12.exists_index_set_full hT hsum h12 h23 ha₂ heq with hsm | hsm | hsm
  · exact core_mode1 ih hT hsum heq hsm
  · exact StageENormalize.EssentiallyEqual.swap12
      (core_mode1 ih (StageE7.IsType.swap12 hT) (by omega) (StageENormalize.triple_swap12 heq) hsm)
  · exact StageENormalize.EssentiallyEqual.swap13
      (core_mode1 ih (StageE7.IsType.swap13 hT) (by omega) (StageENormalize.triple_swap13 heq) hsm)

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
        (gen_sorted core hr h21 h13 (by omega) (StageE7.IsType.swap12 hT)
          (StageENormalize.triple_swap12 heq))
    -- order 1 ≤ 3 ≤ 2
    | exact StageENormalize.EssentiallyEqual.swap23
        (gen_sorted core hr h13 h32 (by omega) (StageE7.IsType.swap23 hT)
          (StageENormalize.triple_swap23 heq))
    -- order 3 ≤ 2 ≤ 1
    | exact StageENormalize.EssentiallyEqual.swap13
        (gen_sorted core hr h32 h21 (by omega) (StageE7.IsType.swap13 hT)
          (StageENormalize.triple_swap13 heq))
    -- order 2 ≤ 3 ≤ 1
    | exact StageENormalize.EssentiallyEqual.swap12
        (StageENormalize.EssentiallyEqual.swap23
          (gen_sorted core hr h23 h31 (by omega) (StageE7.IsType.swap23 (StageE7.IsType.swap12 hT))
            (StageENormalize.triple_swap23 (StageENormalize.triple_swap12 heq))))
    -- order 3 ≤ 1 ≤ 2
    | exact StageENormalize.EssentiallyEqual.swap13
        (StageENormalize.EssentiallyEqual.swap23
          (gen_sorted core hr h31 h12 (by omega) (StageE7.IsType.swap23 (StageE7.IsType.swap13 hT))
            (StageENormalize.triple_swap23 (StageENormalize.triple_swap13 heq))))

/-! ## The induction -/

theorem core_and_gen : ∀ r : ℕ, Core r ∧ Gen r := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    have core_r : Core r := core_step (fun r' h => (ih r' h).2)
    have gen_r : Gen r := gen_step core_r
    exact ⟨core_r, gen_r⟩

/-! ## The top-level statement -/

/-- Theorem 3, resting only on `StageE8LiftAssemble.deleted_block_match`. -/
theorem kruskal_general {κ₁ κ₂ κ₃ r a₁ a₂ a₃ : ℕ} (hr : 2 ≤ r)
    (M₁ : Matrix (Fin κ₁) (Fin r) ℂ) (M₂ : Matrix (Fin κ₂) (Fin r) ℂ)
    (M₃ : Matrix (Fin κ₃) (Fin r) ℂ) (N₁ : Matrix (Fin κ₁) (Fin r) ℂ)
    (N₂ : Matrix (Fin κ₂) (Fin r) ℂ) (N₃ : Matrix (Fin κ₃) (Fin r) ℂ)
    (hT : IsType M₁ M₂ M₃ a₁ a₂ a₃) (hsum : a₁ + a₂ + a₃ ≤ r - 2)
    (heq : Kruskal.triple M₁ M₂ M₃ = Kruskal.triple N₁ N₂ N₃) :
    EssentiallyEqual M₁ M₂ M₃ N₁ N₂ N₃ :=
  (core_and_gen r).2 κ₁ κ₂ κ₃ a₁ a₂ a₃ M₁ M₂ M₃ N₁ N₂ N₃ hr hsum hT heq

end Kruskal.StageE8Final
