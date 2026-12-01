import Kruskal.IndexSetProj2
import Kruskal.Relabel
import Kruskal.IndexSet

/-!
# Stage E5 — the projection `Π` and the two column maps for the `ΠM₁` reduction

Rhodes, lines 199–212: after reordering so that `J = [s]`, take `Π` with nullspace
`span M₁([s])`; the first `s` columns of `ΠM₁` vanish, and the columns of `ΠN₁` indexed by
the (relabelled) `σ J` vanish.  We produce the explicit data: a relabelling `ρ`, a matrix
`P₁`, and an injection `e' : Fin (r - s) → Fin r` whose range contains every non-killed
column on the `N` side.

Note on the witness `ρ`: `(compCols ρ M).col i = M.col (ρ i)`, so the permutation `ρ₀`
of `exists_perm_image_eq_firstBlock` (with `J.image ρ₀ = firstBlock`) is used as
`ρ := ρ₀.symm`.
Not imported by `Kruskal.lean`.
-/

noncomputable section

open Matrix BigOperators

namespace Kruskal.StageE5

open Kruskal

/-! ## Deliverable 1 — small permutation/card facts -/

theorem image_image_apply {r : ℕ} (J : Finset (Fin r)) (ρ : Equiv.Perm (Fin r)) :
    (J.image ρ).image ρ.symm = J := by
  classical
  rw [Finset.image_image]
  simp

theorem card_image_perm {r : ℕ} (J : Finset (Fin r)) (ρ : Equiv.Perm (Fin r)) :
    (J.image ρ).card = J.card :=
  Finset.card_image_of_injective _ ρ.injective

/-- If `ν` sends exactly `Z` below `s`, then any `i` that is *not* of the form
`ν.symm ⟨s + k, _⟩` lies in `Z`. -/
theorem mem_of_not_mem_range_shift {s r : ℕ} (hs : s ≤ r) (ν : Equiv.Perm (Fin r))
    {Z : Finset (Fin r)} (hν : ∀ j : Fin r, (j ∈ Z ↔ (ν j : ℕ) < s)) (i : Fin r)
    (hi : ∀ k : Fin (r - s), ν.symm (shiftEmb s r hs k) ≠ i) : i ∈ Z := by
  rw [hν]
  by_contra h
  rw [not_lt] at h
  apply hi ⟨(ν i : ℕ) - s, by have := (ν i).2; omega⟩
  rw [Equiv.symm_apply_eq]
  apply Fin.ext
  simp only [shiftEmb]
  omega

/-- Contrapositive form: the elements `ν.symm ⟨s + k, _⟩` lie outside `Z`. -/
theorem symm_shiftEmb_notMem {s r : ℕ} (hs : s ≤ r) (ν : Equiv.Perm (Fin r))
    {Z : Finset (Fin r)} (hν : ∀ j : Fin r, (j ∈ Z ↔ (ν j : ℕ) < s)) (k : Fin (r - s)) :
    ν.symm (shiftEmb s r hs k) ∉ Z := by
  rw [hν]
  simp [shiftEmb]

/-! ## Deliverable 2 — the projection data -/

theorem exists_projection_mode1 {κ₁ r a₁ : ℕ}
    {M₁ N₁ : Matrix (Fin κ₁) (Fin r) ℂ}
    (hsm : Kruskal.StageD.SpanMatch M₁ N₁ a₁) :
    ∃ (s : ℕ) (hs : s ≤ r) (ρ : Equiv.Perm (Fin r)) (P₁ : Matrix (Fin κ₁) (Fin κ₁) ℂ)
      (e' : Fin (r - s) → Fin r),
      1 ≤ s ∧ s + a₁ ≤ r ∧ Function.Injective e' ∧
      (∀ v : Fin κ₁ → ℂ, P₁ *ᵥ v = 0 ↔ v ∈ Submodule.span ℂ
          ((Kruskal.compCols ρ M₁).col '' (StageE2.firstBlock s r : Set (Fin r)))) ∧
      (∀ i : Fin r, (∀ j : Fin (r - s), e' j ≠ i) →
          (Kruskal.mulRow P₁ (Kruskal.compCols ρ N₁)).col i = 0) := by
  classical
  obtain ⟨J, σ, hJ1, hJle, hspan⟩ := hsm
  set s := J.card with hsdef
  have hsr : s + a₁ ≤ r := by omega
  have hs : s ≤ r := by omega
  obtain ⟨ρ₀, hρimg, -⟩ := StageE2.exists_perm_image_eq_firstBlock J s rfl
  -- step 3: the relabelled first block spans the same space as `M₁(J)`
  have hM : Submodule.span ℂ ((compCols ρ₀.symm M₁).col ''
      (StageE2.firstBlock s r : Set (Fin r))) = Submodule.span ℂ (M₁.col '' (J : Set (Fin r))) := by
    rw [← hρimg]; exact StageE2.span_compCols_image ρ₀ M₁ J
  obtain ⟨P₁, hP₁⟩ :=
    StageD5.exists_matrix_ker_span_cols (compCols ρ₀.symm M₁) (StageE2.firstBlock s r)
  -- step 5: the `N`-side zero set, relabelled
  set ZN : Finset (Fin r) := (J.image σ).image ρ₀ with hZN
  have hZNc : ZN.card = s := by
    rw [hZN, card_image_perm, card_image_perm]
  obtain ⟨ν, -, hν⟩ := StageE2.exists_perm_image_eq_firstBlock ZN s hZNc
  refine ⟨s, hs, ρ₀.symm, P₁, fun k => ν.symm (shiftEmb s r hs k), hJ1, hsr, ?_, hP₁, ?_⟩
  · intro a b hab
    exact shiftEmb_injective s r hs (ν.symm.injective hab)
  · intro i hi
    have hiZ : i ∈ ZN := mem_of_not_mem_range_shift hs ν hν i hi
    rw [hZN, Finset.mem_image] at hiZ
    obtain ⟨y, hy, rfl⟩ := hiZ
    rw [Finset.mem_image] at hy
    obtain ⟨j, hj, rfl⟩ := hy
    rw [mulRow_col, compCols_col, Equiv.symm_apply_apply]
    refine (hP₁ _).2 ?_
    rw [hM, hspan]
    exact Submodule.subset_span ⟨σ j, ⟨j, Finset.mem_coe.2 hj, rfl⟩, rfl⟩

/-- Optional: mode 2. The mode-1 theorem is generic in the row dimension, so this is the
same statement with `M₂ N₂ a₂` names. -/
theorem exists_projection_mode2 {κ₂ r a₂ : ℕ}
    {M₂ N₂ : Matrix (Fin κ₂) (Fin r) ℂ}
    (hsm : Kruskal.StageD.SpanMatch M₂ N₂ a₂) :
    ∃ (s : ℕ) (hs : s ≤ r) (ρ : Equiv.Perm (Fin r)) (P₂ : Matrix (Fin κ₂) (Fin κ₂) ℂ)
      (e' : Fin (r - s) → Fin r),
      1 ≤ s ∧ s + a₂ ≤ r ∧ Function.Injective e' ∧
      (∀ v : Fin κ₂ → ℂ, P₂ *ᵥ v = 0 ↔ v ∈ Submodule.span ℂ
          ((Kruskal.compCols ρ M₂).col '' (StageE2.firstBlock s r : Set (Fin r)))) ∧
      (∀ i : Fin r, (∀ j : Fin (r - s), e' j ≠ i) →
          (Kruskal.mulRow P₂ (Kruskal.compCols ρ N₂)).col i = 0) :=
  exists_projection_mode1 hsm

end Kruskal.StageE5
