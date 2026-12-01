import Kruskal.StageE6Reduce
import Kruskal.StageENormalize

/-!
# Stage EL4 — the data the lift consumes

Data extraction / bookkeeping for `StageE7.lift_trimmed`.

* `mulRow_col_eq_zero_of_lt` — Deliverable 1.
* Deliverable 2 as stated in the brief (`notMem_range_of_lt`, only `Function.Injective e'`) is
  **false**: an injective `e'` may hit the first block. Counterexample:
  `not_notMem_range_of_lt_general` (`s = 1`, `r = 2`, `e' 0 = 0`, `i = 0`).
  True versions: `notMem_range_of_lt` (with `Set.range e' = Set.range (shiftEmb s r hs)`) and
  `notMem_range_of_lt'` (with `∀ j, s ≤ e' j`).
* `tail_match` — Deliverable 3.

Not imported by `Kruskal.lean`.
-/

noncomputable section

open Matrix BigOperators

namespace Kruskal.StageE8LiftData

open Kruskal

/-! ## Deliverable 1 -/

/-- Columns in the first block of `M₁` lie in the kernel of `P₁`, hence vanish after `mulRow`. -/
theorem mulRow_col_eq_zero_of_lt {κ₁ r s : ℕ} (_hs : s ≤ r)
    {P₁ : Matrix (Fin κ₁) (Fin κ₁) ℂ} {M₁ : Matrix (Fin κ₁) (Fin r) ℂ}
    (hker : ∀ v : Fin κ₁ → ℂ, P₁ *ᵥ v = 0 ↔
      v ∈ Submodule.span ℂ (M₁.col '' (StageE2.firstBlock s r : Set (Fin r))))
    {i : Fin r} (hi : (i : ℕ) < s) : (Kruskal.mulRow P₁ M₁).col i = 0 := by
  have hmem : M₁.col i ∈ Submodule.span ℂ (M₁.col '' (StageE2.firstBlock s r : Set (Fin r))) :=
    Submodule.subset_span ⟨i, by simpa using StageE2.mem_firstBlock.mpr hi, rfl⟩
  rw [mulRow_col]
  exact (hker _).mpr hmem

/-! ## Deliverable 2 — correction -/

/-- The brief's statement is false: injectivity alone does not keep `e'` off the first block. -/
theorem not_notMem_range_of_lt_general :
    ¬ (∀ (r s : ℕ) (_hs : s ≤ r) (e' : Fin (r - s) → Fin r), Function.Injective e' →
        ∀ (i : Fin r), (i : ℕ) < s → ∀ j : Fin (r - s), e' j ≠ i) := by
  intro h
  have := h 2 1 (by omega) (fun _ => 0) (fun a b _ => Fin.ext (by have := a.isLt; have := b.isLt; omega)) 0 (by decide) 0
  exact this rfl

/-- True version: `e'` has the same range as `shiftEmb` (the complement of the first block). -/
theorem notMem_range_of_lt {r s : ℕ} (hs : s ≤ r) {e' : Fin (r - s) → Fin r}
    (hrange : Set.range e' = Set.range (shiftEmb s r hs)) {i : Fin r} (hi : (i : ℕ) < s) :
    ∀ j : Fin (r - s), e' j ≠ i := by
  intro j hj
  have hmem : i ∈ Set.range (shiftEmb s r hs) := hrange ▸ ⟨j, hj⟩
  rw [← StageE2.firstBlock_eq_range hs] at hmem
  exact hmem (by simpa using StageE2.mem_firstBlock.mpr hi)

/-- True version, pointwise form: every value of `e'` is `≥ s`. -/
theorem notMem_range_of_lt' {r s : ℕ} {e' : Fin (r - s) → Fin r}
    (hge : ∀ j, s ≤ (e' j : ℕ)) {i : Fin r} (hi : (i : ℕ) < s) :
    ∀ j : Fin (r - s), e' j ≠ i := by
  intro j hj
  have := hge j
  rw [hj] at this
  omega

/-! ## Deliverable 3 — correction

The brief's literal `tail_match` has `compCols ρ N₁` (no `mulRow P₁`) on the left of the mode-1
clause. That is false: `hE` only sees `mulRow P₁ (compCols ρ N₁)`. Counterexample (`κ = r = 1`,
`s = 0`, `ρ = 1`, `e' = id`, `P₁ = 0`, all matrices `= 1`): `hE` holds trivially (both mode-1
sides are `0`), but the mode-1 clause would say `1 = 0 * D₁ 0`. -/

theorem not_tail_match_literal :
    ¬ (∀ (P₁ M₁ M₂ M₃ N₁ N₂ N₃ : Matrix (Fin 1) (Fin 1) ℂ),
      EssentiallyEqual
        (deleteFirstCols 0 (by omega) (Kruskal.mulRow P₁ (Kruskal.compCols (Equiv.refl _) M₁)))
        (deleteFirstCols 0 (by omega) (Kruskal.compCols (Equiv.refl _) M₂))
        (deleteFirstCols 0 (by omega) (Kruskal.compCols (Equiv.refl _) M₃))
        (Kruskal.compCols (fun i : Fin (1 - 0) => (⟨i, by omega⟩ : Fin 1))
          (Kruskal.mulRow P₁ (Kruskal.compCols (Equiv.refl _) N₁)))
        (Kruskal.compCols (fun i : Fin (1 - 0) => (⟨i, by omega⟩ : Fin 1))
          (Kruskal.compCols (Equiv.refl _) N₂))
        (Kruskal.compCols (fun i : Fin (1 - 0) => (⟨i, by omega⟩ : Fin 1))
          (Kruskal.compCols (Equiv.refl _) N₃)) →
      ∃ (σh : Equiv.Perm (Fin (1 - 0))) (D₁ : Fin (1 - 0) → ℂ),
        ∀ (j : Fin 1) (i : Fin (1 - 0)),
          (Kruskal.compCols (Equiv.refl _) N₁) j (⟨σh i, by omega⟩ : Fin 1)
            = (Kruskal.mulRow P₁ (Kruskal.compCols (Equiv.refl _) M₁)) j
                (shiftEmb 0 1 (by omega) i) * D₁ i) := by
  intro h
  set O : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ => 1 with hO
  obtain ⟨σh, D₁, hD⟩ := h 0 O O O O O O
    ⟨Equiv.refl _, fun _ => 1, fun _ => 1, fun _ => 1, fun _ => one_ne_zero,
      fun _ => one_ne_zero, fun _ => one_ne_zero, fun _ => by ring,
      fun _ _ => by simp [mulRow, compCols, deleteFirstCols],
      fun _ _ => by simp [O, compCols, deleteFirstCols],
      fun _ _ => by simp [O, compCols, deleteFirstCols]⟩
  have := hD 0 ⟨0, by omega⟩
  simp [O, mulRow, compCols] at this

/-! ## Deliverable 3 — true version (mode-1 clause carries `mulRow P₁` on the `N₁` side) -/

/-- `hE`, unfolded into an explicit tail correspondence in the *top-level* matrices. -/
theorem tail_match {κ₁ κ₂ κ₃ r s : ℕ} (hs : s ≤ r) {ρ : Equiv.Perm (Fin r)}
    {P₁ : Matrix (Fin κ₁) (Fin κ₁) ℂ}
    {M₁ : Matrix (Fin κ₁) (Fin r) ℂ} {M₂ : Matrix (Fin κ₂) (Fin r) ℂ}
    {M₃ : Matrix (Fin κ₃) (Fin r) ℂ} {N₁ : Matrix (Fin κ₁) (Fin r) ℂ}
    {N₂ : Matrix (Fin κ₂) (Fin r) ℂ} {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (e' : Fin (r - s) → Fin r)
    (hE : EssentiallyEqual
      (deleteFirstCols s hs (Kruskal.mulRow P₁ (Kruskal.compCols ρ M₁)))
      (deleteFirstCols s hs (Kruskal.compCols ρ M₂))
      (deleteFirstCols s hs (Kruskal.compCols ρ M₃))
      (Kruskal.compCols e' (Kruskal.mulRow P₁ (Kruskal.compCols ρ N₁)))
      (Kruskal.compCols e' (Kruskal.compCols ρ N₂))
      (Kruskal.compCols e' (Kruskal.compCols ρ N₃))) :
    ∃ (σh : Equiv.Perm (Fin (r - s))) (D₁ D₂ D₃ : Fin (r - s) → ℂ),
      (∀ i, D₁ i ≠ 0) ∧ (∀ i, D₂ i ≠ 0) ∧ (∀ i, D₃ i ≠ 0) ∧
      (∀ i, D₁ i * D₂ i * D₃ i = 1) ∧
      (∀ (j : Fin κ₁) (i : Fin (r - s)),
        (Kruskal.mulRow P₁ (Kruskal.compCols ρ N₁)) j (e' (σh i))
          = (Kruskal.mulRow P₁ (Kruskal.compCols ρ M₁)) j (shiftEmb s r hs i) * D₁ i) ∧
      (∀ (k : Fin κ₂) (i : Fin (r - s)),
        (Kruskal.compCols ρ N₂) k (e' (σh i)) = (Kruskal.compCols ρ M₂) k (shiftEmb s r hs i) * D₂ i) ∧
      (∀ (l : Fin κ₃) (i : Fin (r - s)),
        (Kruskal.compCols ρ N₃) l (e' (σh i)) = (Kruskal.compCols ρ M₃) l (shiftEmb s r hs i) * D₃ i) := by
  obtain ⟨σ, D₁, D₂, D₃, h1, h2, h3, hprod, hN₁, hN₂, hN₃⟩ := hE
  exact ⟨σ, D₁, D₂, D₃, h1, h2, h3, hprod, fun j i => hN₁ j i, fun k i => hN₂ k i,
    fun l i => hN₃ l i⟩

/-! ## Optional — transported through `ρ` to the raw matrices (modes 2, 3 raw; mode 1 keeps `P₁`) -/

theorem tail_match_raw {κ₁ κ₂ κ₃ r s : ℕ} (hs : s ≤ r) {ρ : Equiv.Perm (Fin r)}
    {P₁ : Matrix (Fin κ₁) (Fin κ₁) ℂ}
    {M₁ : Matrix (Fin κ₁) (Fin r) ℂ} {M₂ : Matrix (Fin κ₂) (Fin r) ℂ}
    {M₃ : Matrix (Fin κ₃) (Fin r) ℂ} {N₁ : Matrix (Fin κ₁) (Fin r) ℂ}
    {N₂ : Matrix (Fin κ₂) (Fin r) ℂ} {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (e' : Fin (r - s) → Fin r)
    (hE : EssentiallyEqual
      (deleteFirstCols s hs (Kruskal.mulRow P₁ (Kruskal.compCols ρ M₁)))
      (deleteFirstCols s hs (Kruskal.compCols ρ M₂))
      (deleteFirstCols s hs (Kruskal.compCols ρ M₃))
      (Kruskal.compCols e' (Kruskal.mulRow P₁ (Kruskal.compCols ρ N₁)))
      (Kruskal.compCols e' (Kruskal.compCols ρ N₂))
      (Kruskal.compCols e' (Kruskal.compCols ρ N₃))) :
    ∃ (σh : Equiv.Perm (Fin (r - s))) (D₁ D₂ D₃ : Fin (r - s) → ℂ),
      (∀ i, D₁ i ≠ 0) ∧ (∀ i, D₂ i ≠ 0) ∧ (∀ i, D₃ i ≠ 0) ∧
      (∀ i, D₁ i * D₂ i * D₃ i = 1) ∧
      (∀ (j : Fin κ₁) (i : Fin (r - s)),
        (Kruskal.mulRow P₁ N₁) j (ρ (e' (σh i)))
          = (Kruskal.mulRow P₁ M₁) j (ρ (shiftEmb s r hs i)) * D₁ i) ∧
      (∀ (k : Fin κ₂) (i : Fin (r - s)),
        N₂ k (ρ (e' (σh i))) = M₂ k (ρ (shiftEmb s r hs i)) * D₂ i) ∧
      (∀ (l : Fin κ₃) (i : Fin (r - s)),
        N₃ l (ρ (e' (σh i))) = M₃ l (ρ (shiftEmb s r hs i)) * D₃ i) := by
  obtain ⟨σ, D₁, D₂, D₃, h1, h2, h3, hprod, hN₁, hN₂, hN₃⟩ := tail_match hs e' hE
  refine ⟨σ, D₁, D₂, D₃, h1, h2, h3, hprod, fun j i => ?_, hN₂, hN₃⟩
  have := hN₁ j i
  simpa [mulRow, compCols, Matrix.mul_apply] using this

end Kruskal.StageE8LiftData
