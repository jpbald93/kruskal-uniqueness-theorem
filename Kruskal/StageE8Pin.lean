import Kruskal.Defs
import Kruskal.StageE8Par
import Kruskal.Action
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Stage EL9 — the pinning lemma ("as m₃ⱼ = n₃ⱼ")

If two triples have the same triple product and agree (up to a common permutation `σ` and per-column
scalars with product `1`) on every column but `j`, then the `j`-th rank-one slices agree up to a single
nonzero scalar, and hence (K-rank ≥ 2) the `j`-th columns of the second and third factors are
proportional.

Corrections to the brief's statement (both necessary, see the report for counterexamples):
* `hK₁ : KRank M₁ 1` — the `j`-th column of `M₁` must be nonzero;
* `hr : 1 < r` — `KRank · 2` is vacuous when `r < 2`.
The hypotheses `hd₂`, `hd₃` are not used (the cancellation only needs `hprod`); they are kept so the
signature matches the brief.
-/

noncomputable section

open Matrix BigOperators

namespace Kruskal.StageE8Pin

open Kruskal Kruskal.StageE8Par

/-- A column of a `KRank M 1` matrix is nonzero. -/
theorem col_ne_zero_of_krank_one {κ r : ℕ} {M : Matrix (Fin κ) (Fin r) ℂ} (hM : KRank M 1)
    (j : Fin r) : M.col j ≠ 0 := by
  classical
  have hli := hM {j} (Finset.card_singleton j)
  exact hli.ne_zero (⟨j, by simp⟩ : ({j} : Finset (Fin r)))

/-- A nonzero column has a nonzero entry. -/
theorem exists_entry_ne_zero {κ r : ℕ} {M : Matrix (Fin κ) (Fin r) ℂ} {j : Fin r}
    (h : M.col j ≠ 0) : ∃ x, M x j ≠ 0 := by
  by_contra hcon
  push Not at hcon
  exact h (funext fun x => by simp [Matrix.col_apply, hcon x])

/-- The core cancellation: off the index `j` everything cancels because `d₁ i * d₂ i * d₃ i = 1`. -/
theorem diag_eq_of_off_diagonal {κ₁ κ₂ κ₃ r : ℕ}
    {M₁ : Matrix (Fin κ₁) (Fin r) ℂ} {M₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {N₂ : Matrix (Fin κ₂) (Fin r) ℂ} {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (heq : Kruskal.triple M₁ M₂ M₃ = Kruskal.triple N₁ N₂ N₃)
    (σ : Equiv.Perm (Fin r)) (j : Fin r)
    (d₁ d₂ d₃ : Fin r → ℂ)
    (hprod : ∀ i, i ≠ j → d₁ i * d₂ i * d₃ i = 1)
    (h₁ : ∀ (x : Fin κ₁) (i : Fin r), i ≠ j → N₁ x (σ i) = M₁ x i * d₁ i)
    (h₂ : ∀ (k : Fin κ₂) (i : Fin r), i ≠ j → N₂ k (σ i) = M₂ k i * d₂ i)
    (h₃ : ∀ (l : Fin κ₃) (i : Fin r), i ≠ j → N₃ l (σ i) = M₃ l i * d₃ i)
    (x : Fin κ₁) (k : Fin κ₂) (l : Fin κ₃) :
    M₁ x j * (M₂ k j * M₃ l j) = N₁ x (σ j) * (N₂ k (σ j) * N₃ l (σ j)) := by
  classical
  have hs := congrFun (congrFun (congrFun heq x) k) l
  simp only [Kruskal.triple] at hs
  rw [← Equiv.sum_comp σ (fun i => N₁ x i * N₂ k i * N₃ l i)] at hs
  rw [Fintype.sum_eq_add_sum_compl j, Fintype.sum_eq_add_sum_compl j] at hs
  have hoff : ∑ i ∈ ({j} : Finset (Fin r))ᶜ, M₁ x i * M₂ k i * M₃ l i
      = ∑ i ∈ ({j} : Finset (Fin r))ᶜ, N₁ x (σ i) * N₂ k (σ i) * N₃ l (σ i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hij : i ≠ j := by simpa using hi
    rw [h₁ x i hij, h₂ k i hij, h₃ l i hij]
    linear_combination (-(M₁ x i * M₂ k i * M₃ l i)) * hprod i hij
  rw [hoff] at hs
  have := add_right_cancel hs
  linear_combination this

/-- Deliverable 1 (corrected: adds `hK₁ : KRank M₁ 1` and `hr : 1 < r`). -/
theorem slice_eq_of_off_diagonal {κ₁ κ₂ κ₃ r : ℕ}
    {M₁ : Matrix (Fin κ₁) (Fin r) ℂ} {M₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {N₂ : Matrix (Fin κ₂) (Fin r) ℂ} {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (heq : Kruskal.triple M₁ M₂ M₃ = Kruskal.triple N₁ N₂ N₃)
    (σ : Equiv.Perm (Fin r)) (j : Fin r)
    (d₁ d₂ d₃ : Fin r → ℂ)
    (_hd₂ : ∀ i, i ≠ j → d₂ i ≠ 0) (_hd₃ : ∀ i, i ≠ j → d₃ i ≠ 0)
    (hprod : ∀ i, i ≠ j → d₁ i * d₂ i * d₃ i = 1)
    (h₁ : ∀ (x : Fin κ₁) (i : Fin r), i ≠ j → N₁ x (σ i) = M₁ x i * d₁ i)
    (h₂ : ∀ (k : Fin κ₂) (i : Fin r), i ≠ j → N₂ k (σ i) = M₂ k i * d₂ i)
    (h₃ : ∀ (l : Fin κ₃) (i : Fin r), i ≠ j → N₃ l (σ i) = M₃ l i * d₃ i)
    (hK₁ : KRank M₁ 1) (hK₂ : KRank M₂ 2) (hK₃ : KRank M₃ 2) (hr : 1 < r) :
    ∃ e : ℂ, e ≠ 0 ∧ ∀ (k : Fin κ₂) (l : Fin κ₃), N₂ k (σ j) * N₃ l (σ j) = e * (M₂ k j * M₃ l j) := by
  classical
  -- another index `j' ≠ j`
  obtain ⟨j', hj'⟩ : ∃ j' : Fin r, j' ≠ j := by
    by_contra hcon
    push Not at hcon
    have h0 := hcon ⟨0, by omega⟩
    have h1 := hcon ⟨1, hr⟩
    have : (⟨0, by omega⟩ : Fin r) = ⟨1, hr⟩ := h0.trans h1.symm
    simp [Fin.ext_iff] at this
  obtain ⟨x₀, hx₀⟩ := exists_entry_ne_zero (col_ne_zero_of_krank_one hK₁ j)
  obtain ⟨k₀, hk₀⟩ := exists_entry_ne_zero (col_ne_zero_of_krank_two hK₂ hj'.symm)
  obtain ⟨l₀, hl₀⟩ := exists_entry_ne_zero (col_ne_zero_of_krank_two hK₃ hj'.symm)
  have hD := diag_eq_of_off_diagonal heq σ j d₁ d₂ d₃ hprod h₁ h₂ h₃ x₀
  have hc : N₁ x₀ (σ j) ≠ 0 := by
    intro h0
    have := hD k₀ l₀
    rw [h0, zero_mul] at this
    exact mul_ne_zero hx₀ (mul_ne_zero hk₀ hl₀) this
  refine ⟨M₁ x₀ j / N₁ x₀ (σ j), div_ne_zero hx₀ hc, fun k l => ?_⟩
  have := hD k l
  field_simp
  linear_combination -this

/-- Deliverable 2: the `j`-th columns of `M₂`/`N₂` and of `M₃`/`N₃` are proportional. -/
theorem last_column_proportional {κ₁ κ₂ κ₃ r : ℕ}
    {M₁ : Matrix (Fin κ₁) (Fin r) ℂ} {M₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {N₂ : Matrix (Fin κ₂) (Fin r) ℂ} {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (heq : Kruskal.triple M₁ M₂ M₃ = Kruskal.triple N₁ N₂ N₃)
    (σ : Equiv.Perm (Fin r)) (j : Fin r)
    (d₁ d₂ d₃ : Fin r → ℂ)
    (hd₂ : ∀ i, i ≠ j → d₂ i ≠ 0) (hd₃ : ∀ i, i ≠ j → d₃ i ≠ 0)
    (hprod : ∀ i, i ≠ j → d₁ i * d₂ i * d₃ i = 1)
    (h₁ : ∀ (x : Fin κ₁) (i : Fin r), i ≠ j → N₁ x (σ i) = M₁ x i * d₁ i)
    (h₂ : ∀ (k : Fin κ₂) (i : Fin r), i ≠ j → N₂ k (σ i) = M₂ k i * d₂ i)
    (h₃ : ∀ (l : Fin κ₃) (i : Fin r), i ≠ j → N₃ l (σ i) = M₃ l i * d₃ i)
    (hK₁ : KRank M₁ 1) (hK₂ : KRank M₂ 2) (hK₃ : KRank M₃ 2) (hr : 1 < r) :
    (∃ a : ℂ, a ≠ 0 ∧ ∀ k, N₂ k (σ j) = M₂ k j * a) ∧
      (∃ b : ℂ, b ≠ 0 ∧ ∀ l, N₃ l (σ j) = M₃ l j * b) := by
  classical
  obtain ⟨e, he, hs⟩ := slice_eq_of_off_diagonal heq σ j d₁ d₂ d₃ hd₂ hd₃ hprod h₁ h₂ h₃
    hK₁ hK₂ hK₃ hr
  obtain ⟨j', hj'⟩ : ∃ j' : Fin r, j' ≠ j := by
    by_contra hcon
    push Not at hcon
    have h0 := hcon ⟨0, by omega⟩
    have h1 := hcon ⟨1, hr⟩
    have : (⟨0, by omega⟩ : Fin r) = ⟨1, hr⟩ := h0.trans h1.symm
    simp [Fin.ext_iff] at this
  obtain ⟨k₀, hk₀⟩ := exists_entry_ne_zero (col_ne_zero_of_krank_two hK₂ hj'.symm)
  obtain ⟨l₀, hl₀⟩ := exists_entry_ne_zero (col_ne_zero_of_krank_two hK₃ hj'.symm)
  have hN₃ : N₃ l₀ (σ j) ≠ 0 := by
    intro h0
    have := hs k₀ l₀
    rw [h0, mul_zero] at this
    exact mul_ne_zero he (mul_ne_zero hk₀ hl₀) this.symm
  have hN₂ : N₂ k₀ (σ j) ≠ 0 := by
    intro h0
    have := hs k₀ l₀
    rw [h0, zero_mul] at this
    exact mul_ne_zero he (mul_ne_zero hk₀ hl₀) this.symm
  refine ⟨⟨e * M₃ l₀ j / N₃ l₀ (σ j), div_ne_zero (mul_ne_zero he hl₀) hN₃, fun k => ?_⟩,
    ⟨e * M₂ k₀ j / N₂ k₀ (σ j), div_ne_zero (mul_ne_zero he hk₀) hN₂, fun l => ?_⟩⟩
  · have := hs k l₀
    field_simp
    linear_combination this
  · have := hs k₀ l
    field_simp
    linear_combination this

end Kruskal.StageE8Pin
