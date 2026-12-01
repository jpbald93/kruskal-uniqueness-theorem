import Kruskal.StageE8Pin
import Kruskal.StageE8Par
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Stage H — a match on all columns but one is a match on all of them

Correction to the brief's statement (both hypotheses are necessary; counterexamples in
`REPORT_STAGE_H_JACK.md`), identical to the corrections already carried by `StageE8Pin`:
* `hK₁ : KRank M₁ 1` — the `j`-th column of `M₁` must be nonzero;
* `hr : 1 < r` — `KRank · 2` is vacuous when `r < 2`.
-/

noncomputable section

open Matrix BigOperators

namespace Kruskal.StageE8CruxCore

open Kruskal Kruskal.StageE8Par Kruskal.StageE8Pin

/-- A correspondence on every column but `j`, plus the tensor equality, is a full `EssentiallyEqual`:
the missing column is forced (K-rank ≥ 2 on two factors), with the scalars' product closed up at `j`.
(Corrected: adds `hK₁ : KRank M₁ 1` and `hr : 1 < r`.) -/
theorem essentiallyEqual_of_all_but_one {κ₁ κ₂ κ₃ r : ℕ}
    {M₁ : Matrix (Fin κ₁) (Fin r) ℂ} {M₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {N₂ : Matrix (Fin κ₂) (Fin r) ℂ} {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (heq : Kruskal.triple M₁ M₂ M₃ = Kruskal.triple N₁ N₂ N₃)
    (σ : Equiv.Perm (Fin r)) (j : Fin r) (d₁ d₂ d₃ : Fin r → ℂ)
    (hd₁ : ∀ i, i ≠ j → d₁ i ≠ 0) (hd₂ : ∀ i, i ≠ j → d₂ i ≠ 0) (hd₃ : ∀ i, i ≠ j → d₃ i ≠ 0)
    (hprod : ∀ i, i ≠ j → d₁ i * d₂ i * d₃ i = 1)
    (h₁ : ∀ (x : Fin κ₁) (i : Fin r), i ≠ j → N₁ x (σ i) = M₁ x i * d₁ i)
    (h₂ : ∀ (k : Fin κ₂) (i : Fin r), i ≠ j → N₂ k (σ i) = M₂ k i * d₂ i)
    (h₃ : ∀ (l : Fin κ₃) (i : Fin r), i ≠ j → N₃ l (σ i) = M₃ l i * d₃ i)
    (hK₁ : KRank M₁ 1) (hK₂ : KRank M₂ 2) (hK₃ : KRank M₃ 2) (hr : 1 < r) :
    EssentiallyEqual M₁ M₂ M₃ N₁ N₂ N₃ := by
  classical
  obtain ⟨⟨a, ha, hN₂⟩, ⟨b, hb, hN₃⟩⟩ := last_column_proportional heq σ j d₁ d₂ d₃ hd₂ hd₃ hprod
    h₁ h₂ h₃ hK₁ hK₂ hK₃ hr
  obtain ⟨j', hj'⟩ : ∃ j' : Fin r, j' ≠ j := by
    by_contra hcon
    push Not at hcon
    have h0 := hcon ⟨0, by omega⟩
    have h1 := hcon ⟨1, hr⟩
    have : (⟨0, by omega⟩ : Fin r) = ⟨1, hr⟩ := h0.trans h1.symm
    simp [Fin.ext_iff] at this
  obtain ⟨k₀, hk₀⟩ := exists_entry_ne_zero (col_ne_zero_of_krank_two hK₂ hj'.symm)
  obtain ⟨l₀, hl₀⟩ := exists_entry_ne_zero (col_ne_zero_of_krank_two hK₃ hj'.symm)
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  -- mode-1 equation at `j`
  have hN₁ : ∀ x, N₁ x (σ j) = M₁ x j * (1 / (a * b)) := by
    intro x
    have hD := diag_eq_of_off_diagonal heq σ j d₁ d₂ d₃ hprod h₁ h₂ h₃ x k₀ l₀
    rw [hN₂ k₀, hN₃ l₀] at hD
    have hm : M₂ k₀ j * M₃ l₀ j ≠ 0 := mul_ne_zero hk₀ hl₀
    have key : (N₁ x (σ j) * (a * b) - M₁ x j) * (M₂ k₀ j * M₃ l₀ j) = 0 := by
      linear_combination -hD
    have key' : N₁ x (σ j) * (a * b) = M₁ x j := by
      have := (mul_eq_zero.mp key).resolve_right hm
      linear_combination this
    field_simp
    linear_combination key'
  refine ⟨σ, Function.update d₁ j (1 / (a * b)), Function.update d₂ j a, Function.update d₃ j b,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hij : i = j
    · subst hij; simp [ha, hb]
    · simpa [Function.update_of_ne hij] using hd₁ i hij
  · intro i
    by_cases hij : i = j
    · subst hij; simpa using ha
    · simpa [Function.update_of_ne hij] using hd₂ i hij
  · intro i
    by_cases hij : i = j
    · subst hij; simpa using hb
    · simpa [Function.update_of_ne hij] using hd₃ i hij
  · intro i
    by_cases hij : i = j
    · subst hij
      simp only [Function.update_self]
      field_simp
    · simp only [Function.update_of_ne hij]
      exact hprod i hij
  · intro x i
    by_cases hij : i = j
    · subst hij; simpa using hN₁ x
    · simpa [Function.update_of_ne hij] using h₁ x i hij
  · intro k i
    by_cases hij : i = j
    · subst hij; simpa using hN₂ k
    · simpa [Function.update_of_ne hij] using h₂ k i hij
  · intro l i
    by_cases hij : i = j
    · subst hij; simpa using hN₃ l
    · simpa [Function.update_of_ne hij] using h₃ l i hij

end Kruskal.StageE8CruxCore
