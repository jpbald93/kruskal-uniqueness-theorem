/-
Stage EM2 (john): the mode-2 and mode-3 reductions, by factor swap.

BLOCKER NOTE: the brief prescribes `import Kruskal.StageE6Reduce` and the use of
`Kruskal.StageE6.reduce_mode1`; at the time of writing neither the module nor the
declaration exists in the project. To keep this file compiling (with no proof holes)
the mode-1 reduction is stated here verbatim as the proposition `Mode1Reduction`, and
the mode-2 / mode-3 reductions are proved *from* it:

* `reduce_mode2_of (h1 : Mode1Reduction) : Mode2Reduction`
* `reduce_mode3_of (h1 : Mode1Reduction) : Mode3Reduction`

Once Stage E6 lands, the brief's `reduce_mode2` / `reduce_mode3` are

  theorem reduce_mode2 ... := reduce_mode2_of (fun .. => StageE6.reduce_mode1 ..) ...

(see the report for the exact one-liners).

Contents:
* `IsType.swap12/23/13` — `IsType` under factor permutations.
* `Mode1Reduction`, `Mode2Reduction`, `Mode3Reduction` — the three statements.
* `reduce_mode2_of`, `reduce_mode3_of` — modes 2 and 3 from mode 1.
-/
import Kruskal.StageENormalize
import Kruskal.Act
import Kruskal.IndexSet

open Matrix BigOperators

namespace Kruskal.StageE6Mode23

open Kruskal

/-! ## Deliverable 1 — `IsType` under factor swaps -/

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

/-! ## The three reduction statements -/

/-- Verbatim statement of `StageE6.reduce_mode1` (brief, "Names you will use"). -/
def Mode1Reduction : Prop :=
  ∀ {κ₁ κ₂ κ₃ r a₁ a₂ a₃ : ℕ} {M₁ N₁ : Matrix (Fin κ₁) (Fin r) ℂ}
    {M₂ N₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ N₃ : Matrix (Fin κ₃) (Fin r) ℂ},
    IsType M₁ M₂ M₃ a₁ a₂ a₃ → a₁ + a₂ + a₃ = r - 2 →
    Kruskal.triple M₁ M₂ M₃ = Kruskal.triple N₁ N₂ N₃ →
    Kruskal.StageD.SpanMatch M₁ N₁ a₁ →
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
      a₁ + max 0 (a₂ - s) + max 0 (a₃ - s) ≤ (r - s) - 2

/-- Deliverable 2 statement (brief, verbatim). -/
def Mode2Reduction : Prop :=
  ∀ {κ₁ κ₂ κ₃ r a₁ a₂ a₃ : ℕ} {M₁ N₁ : Matrix (Fin κ₁) (Fin r) ℂ}
    {M₂ N₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ N₃ : Matrix (Fin κ₃) (Fin r) ℂ},
    IsType M₁ M₂ M₃ a₁ a₂ a₃ → a₁ + a₂ + a₃ = r - 2 →
    Kruskal.triple M₁ M₂ M₃ = Kruskal.triple N₁ N₂ N₃ →
    Kruskal.StageD.SpanMatch M₂ N₂ a₂ →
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
      max 0 (a₁ - s) + a₂ + max 0 (a₃ - s) ≤ (r - s) - 2

/-- Deliverable 3 statement. -/
def Mode3Reduction : Prop :=
  ∀ {κ₁ κ₂ κ₃ r a₁ a₂ a₃ : ℕ} {M₁ N₁ : Matrix (Fin κ₁) (Fin r) ℂ}
    {M₂ N₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ N₃ : Matrix (Fin κ₃) (Fin r) ℂ},
    IsType M₁ M₂ M₃ a₁ a₂ a₃ → a₁ + a₂ + a₃ = r - 2 →
    Kruskal.triple M₁ M₂ M₃ = Kruskal.triple N₁ N₂ N₃ →
    Kruskal.StageD.SpanMatch M₃ N₃ a₃ →
    ∃ (s : ℕ) (hs : s ≤ r) (ρ : Equiv.Perm (Fin r)) (P₃ : Matrix (Fin κ₃) (Fin κ₃) ℂ)
      (e' : Fin (r - s) → Fin r),
      1 ≤ s ∧ s + a₃ ≤ r ∧ s ≤ a₁ + a₂ ∧ Function.Injective e' ∧
      IsType (Kruskal.deleteFirstCols s hs (Kruskal.compCols ρ M₁))
             (Kruskal.deleteFirstCols s hs (Kruskal.compCols ρ M₂))
             (Kruskal.deleteFirstCols s hs (Kruskal.mulRow P₃ (Kruskal.compCols ρ M₃)))
             (max 0 (a₁ - s)) (max 0 (a₂ - s)) a₃ ∧
      Kruskal.triple (Kruskal.deleteFirstCols s hs (Kruskal.compCols ρ M₁))
          (Kruskal.deleteFirstCols s hs (Kruskal.compCols ρ M₂))
          (Kruskal.deleteFirstCols s hs (Kruskal.mulRow P₃ (Kruskal.compCols ρ M₃)))
        = Kruskal.triple (Kruskal.compCols e' (Kruskal.compCols ρ N₁))
          (Kruskal.compCols e' (Kruskal.compCols ρ N₂))
          (Kruskal.compCols e' (Kruskal.mulRow P₃ (Kruskal.compCols ρ N₃))) ∧
      max 0 (a₁ - s) + max 0 (a₂ - s) + a₃ ≤ (r - s) - 2

/-! ## Deliverable 2 — mode 2 from mode 1 (swap factors 1 and 2) -/

theorem reduce_mode2_of (h1 : Mode1Reduction) : Mode2Reduction := by
  intro κ₁ κ₂ κ₃ r a₁ a₂ a₃ M₁ N₁ M₂ N₂ M₃ N₃ hT hsum heq hsm
  have hsum' : a₂ + a₁ + a₃ = r - 2 := by omega
  obtain ⟨s, hs, ρ, P, e', h1s, hsa, hsb, he', hT', heq', hb⟩ :=
    h1 (IsType.swap12 hT) hsum' (Kruskal.StageENormalize.triple_swap12 heq) hsm
  refine ⟨s, hs, ρ, P, e', h1s, hsa, by omega, he', IsType.swap12 hT',
    Kruskal.StageENormalize.triple_swap12 heq', ?_⟩
  generalize max 0 (a₁ - s) = x at hb ⊢
  generalize max 0 (a₃ - s) = y at hb ⊢
  omega

/-! ## Deliverable 3 — mode 3 from mode 1 (swap factors 1 and 3) -/

theorem reduce_mode3_of (h1 : Mode1Reduction) : Mode3Reduction := by
  intro κ₁ κ₂ κ₃ r a₁ a₂ a₃ M₁ N₁ M₂ N₂ M₃ N₃ hT hsum heq hsm
  have hsum' : a₃ + a₂ + a₁ = r - 2 := by omega
  obtain ⟨s, hs, ρ, P, e', h1s, hsa, hsb, he', hT', heq', hb⟩ :=
    h1 (IsType.swap13 hT) hsum' (Kruskal.StageENormalize.triple_swap13 heq) hsm
  refine ⟨s, hs, ρ, P, e', h1s, hsa, by omega, he', IsType.swap13 hT',
    Kruskal.StageENormalize.triple_swap13 heq', ?_⟩
  generalize max 0 (a₁ - s) = x at hb ⊢
  generalize max 0 (a₂ - s) = y at hb ⊢
  omega

end Kruskal.StageE6Mode23
