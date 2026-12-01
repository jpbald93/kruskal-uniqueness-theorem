/-
Stage EN1 (john): relabelling and factor symmetry for the Kruskal induction.

* `IsType.mono` — type monotonicity in the defect parameters.
* `triple_swap12/23/13` — the hypothesis `triple M = triple N` under factor permutations.
* `EssentiallyEqual.swap12/23/13` — the conclusion under factor permutations
  (the product condition `D₁ D₂ D₃ = 1` is symmetric in the three scalars).
* `EssentiallyEqual.compCols`, `EssentiallyEqual.compCols_iff` — the conclusion under a
  common column relabelling `ρ`.
* `EssentiallyEqual.refl`.
-/
import Kruskal.Reduction

open Matrix BigOperators

namespace Kruskal.StageENormalize

open Kruskal

/-! ## Deliverable 1 — type monotonicity -/

theorem IsType.mono {κ₁ κ₂ κ₃ r a₁ a₂ a₃ a₁' a₂' a₃' : ℕ}
    {M₁ : Matrix (Fin κ₁) (Fin r) ℂ} {M₂ : Matrix (Fin κ₂) (Fin r) ℂ}
    {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (h : IsType M₁ M₂ M₃ a₁ a₂ a₃) (h1 : a₁ ≤ a₁') (h2 : a₂ ≤ a₂') (h3 : a₃ ≤ a₃') :
    IsType M₁ M₂ M₃ a₁' a₂' a₃' := by
  obtain ⟨k1, k2, k3⟩ := h
  exact ⟨KRank.mono k1 (by omega) (by omega), KRank.mono k2 (by omega) (by omega),
    KRank.mono k3 (by omega) (by omega)⟩

/-! ## Deliverable 2 — the triple product under a factor permutation -/

section TripleSwap

variable {κ₁ κ₂ κ₃ r : ℕ} {M₁ : Matrix (Fin κ₁) (Fin r) ℂ} {M₂ : Matrix (Fin κ₂) (Fin r) ℂ}
    {M₃ : Matrix (Fin κ₃) (Fin r) ℂ} {N₁ : Matrix (Fin κ₁) (Fin r) ℂ}
    {N₂ : Matrix (Fin κ₂) (Fin r) ℂ} {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}

theorem triple_swap12 (heq : Kruskal.triple M₁ M₂ M₃ = Kruskal.triple N₁ N₂ N₃) :
    Kruskal.triple M₂ M₁ M₃ = Kruskal.triple N₂ N₁ N₃ := by
  funext k j l
  have h := congrFun (congrFun (congrFun heq j) k) l
  simp only [Kruskal.triple] at h ⊢
  calc ∑ i, M₂ k i * M₁ j i * M₃ l i = ∑ i, M₁ j i * M₂ k i * M₃ l i :=
        Finset.sum_congr rfl (fun i _ => by ring)
    _ = ∑ i, N₁ j i * N₂ k i * N₃ l i := h
    _ = ∑ i, N₂ k i * N₁ j i * N₃ l i := Finset.sum_congr rfl (fun i _ => by ring)

theorem triple_swap23 (heq : Kruskal.triple M₁ M₂ M₃ = Kruskal.triple N₁ N₂ N₃) :
    Kruskal.triple M₁ M₃ M₂ = Kruskal.triple N₁ N₃ N₂ := by
  funext j l k
  have h := congrFun (congrFun (congrFun heq j) k) l
  simp only [Kruskal.triple] at h ⊢
  calc ∑ i, M₁ j i * M₃ l i * M₂ k i = ∑ i, M₁ j i * M₂ k i * M₃ l i :=
        Finset.sum_congr rfl (fun i _ => by ring)
    _ = ∑ i, N₁ j i * N₂ k i * N₃ l i := h
    _ = ∑ i, N₁ j i * N₃ l i * N₂ k i := Finset.sum_congr rfl (fun i _ => by ring)

theorem triple_swap13 (heq : Kruskal.triple M₁ M₂ M₃ = Kruskal.triple N₁ N₂ N₃) :
    Kruskal.triple M₃ M₂ M₁ = Kruskal.triple N₃ N₂ N₁ := by
  funext l k j
  have h := congrFun (congrFun (congrFun heq j) k) l
  simp only [Kruskal.triple] at h ⊢
  calc ∑ i, M₃ l i * M₂ k i * M₁ j i = ∑ i, M₁ j i * M₂ k i * M₃ l i :=
        Finset.sum_congr rfl (fun i _ => by ring)
    _ = ∑ i, N₁ j i * N₂ k i * N₃ l i := h
    _ = ∑ i, N₃ l i * N₂ k i * N₁ j i := Finset.sum_congr rfl (fun i _ => by ring)

end TripleSwap

/-! ## Deliverable 3 — `EssentiallyEqual` under a factor permutation

The product condition `D₁ i * D₂ i * D₃ i = 1` is symmetric in the three scalars, so the
same witnesses (scalars taken in the swapped order) work. -/

section EESwap

variable {κ₁ κ₂ κ₃ r : ℕ} {M₁ : Matrix (Fin κ₁) (Fin r) ℂ} {M₂ : Matrix (Fin κ₂) (Fin r) ℂ}
    {M₃ : Matrix (Fin κ₃) (Fin r) ℂ} {N₁ : Matrix (Fin κ₁) (Fin r) ℂ}
    {N₂ : Matrix (Fin κ₂) (Fin r) ℂ} {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}

theorem EssentiallyEqual.swap12 (h : EssentiallyEqual M₁ M₂ M₃ N₁ N₂ N₃) :
    EssentiallyEqual M₂ M₁ M₃ N₂ N₁ N₃ := by
  obtain ⟨σ, D₁, D₂, D₃, h1, h2, h3, hp, e1, e2, e3⟩ := h
  refine ⟨σ, D₂, D₁, D₃, h2, h1, h3, fun i => ?_, e2, e1, e3⟩
  rw [← hp i]; ring

theorem EssentiallyEqual.swap23 (h : EssentiallyEqual M₁ M₂ M₃ N₁ N₂ N₃) :
    EssentiallyEqual M₁ M₃ M₂ N₁ N₃ N₂ := by
  obtain ⟨σ, D₁, D₂, D₃, h1, h2, h3, hp, e1, e2, e3⟩ := h
  refine ⟨σ, D₁, D₃, D₂, h1, h3, h2, fun i => ?_, e1, e3, e2⟩
  rw [← hp i]; ring

theorem EssentiallyEqual.swap13 (h : EssentiallyEqual M₁ M₂ M₃ N₁ N₂ N₃) :
    EssentiallyEqual M₃ M₂ M₁ N₃ N₂ N₁ := by
  obtain ⟨σ, D₁, D₂, D₃, h1, h2, h3, hp, e1, e2, e3⟩ := h
  refine ⟨σ, D₃, D₂, D₁, h3, h2, h1, fun i => ?_, e3, e2, e1⟩
  rw [← hp i]; ring

/-- Reflexivity: identity permutation, all scalars `1`. -/
theorem EssentiallyEqual.refl : EssentiallyEqual M₁ M₂ M₃ M₁ M₂ M₃ :=
  ⟨Equiv.refl _, fun _ => 1, fun _ => 1, fun _ => 1, fun _ => one_ne_zero,
    fun _ => one_ne_zero, fun _ => one_ne_zero, fun _ => by ring,
    fun _ _ => by simp, fun _ _ => by simp, fun _ _ => by simp⟩

end EESwap

/-! ## Deliverable 4 — `EssentiallyEqual` under a common column relabelling -/

@[simp] theorem compCols_symm_compCols {κ r : ℕ} (ρ : Equiv.Perm (Fin r))
    (M : Matrix (Fin κ) (Fin r) ℂ) :
    Kruskal.compCols ρ.symm (Kruskal.compCols ρ M) = M := by
  funext j i
  simp [Kruskal.compCols]

section EECompCols

variable {κ₁ κ₂ κ₃ r : ℕ} {M₁ : Matrix (Fin κ₁) (Fin r) ℂ} {M₂ : Matrix (Fin κ₂) (Fin r) ℂ}
    {M₃ : Matrix (Fin κ₃) (Fin r) ℂ} {N₁ : Matrix (Fin κ₁) (Fin r) ℂ}
    {N₂ : Matrix (Fin κ₂) (Fin r) ℂ} {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}

theorem EssentiallyEqual.compCols (ρ : Equiv.Perm (Fin r))
    (h : EssentiallyEqual M₁ M₂ M₃ N₁ N₂ N₃) :
    EssentiallyEqual (Kruskal.compCols ρ M₁) (Kruskal.compCols ρ M₂) (Kruskal.compCols ρ M₃)
      (Kruskal.compCols ρ N₁) (Kruskal.compCols ρ N₂) (Kruskal.compCols ρ N₃) := by
  obtain ⟨σ, D₁, D₂, D₃, h1, h2, h3, hp, e1, e2, e3⟩ := h
  refine ⟨ρ.trans (σ.trans ρ.symm), fun i => D₁ (ρ i), fun i => D₂ (ρ i),
    fun i => D₃ (ρ i), fun i => h1 _, fun i => h2 _, fun i => h3 _, fun i => hp _,
    fun j i => ?_, fun k i => ?_, fun l i => ?_⟩
  · simp only [Kruskal.compCols, Equiv.trans_apply, Equiv.apply_symm_apply]; exact e1 j (ρ i)
  · simp only [Kruskal.compCols, Equiv.trans_apply, Equiv.apply_symm_apply]; exact e2 k (ρ i)
  · simp only [Kruskal.compCols, Equiv.trans_apply, Equiv.apply_symm_apply]; exact e3 l (ρ i)

theorem EssentiallyEqual.compCols_iff (ρ : Equiv.Perm (Fin r)) :
    EssentiallyEqual (Kruskal.compCols ρ M₁) (Kruskal.compCols ρ M₂) (Kruskal.compCols ρ M₃)
      (Kruskal.compCols ρ N₁) (Kruskal.compCols ρ N₂) (Kruskal.compCols ρ N₃)
      ↔ EssentiallyEqual M₁ M₂ M₃ N₁ N₂ N₃ := by
  constructor
  · intro h
    have := EssentiallyEqual.compCols ρ.symm h
    simpa only [compCols_symm_compCols] using this
  · exact EssentiallyEqual.compCols ρ

end EECompCols

end Kruskal.StageENormalize
