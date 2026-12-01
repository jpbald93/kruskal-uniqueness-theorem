/-
Paper K — layer 10: definition bridges.

Ties the four locally defined notions of `Kruskal/Defs.lean` (`triple`, `KRank`, `IsType`,
`EssentiallyEqual`) and the numeric reading of the hypothesis to standard Mathlib notions
(rank-one tensors, matrix products, linear independence of a single vector, monotonicity).
No existing definition or theorem is changed; this module only imports `Kruskal.Defs`.
-/
import Kruskal.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

noncomputable section

open Matrix BigOperators

namespace Kruskal.Bridge

variable {κ₁ κ₂ κ₃ κ r : ℕ}

/-! ### 1. `triple` is a sum of `r` rank-one tensors -/

/-- The rank-one tensor `u ⊗ v ⊗ w`. -/
def rankOne (u : Fin κ₁ → ℂ) (v : Fin κ₂ → ℂ) (w : Fin κ₃ → ℂ) :
    Fin κ₁ → Fin κ₂ → Fin κ₃ → ℂ :=
  fun j k l => u j * v k * w l

@[simp] theorem rankOne_apply (u : Fin κ₁ → ℂ) (v : Fin κ₂ → ℂ) (w : Fin κ₃ → ℂ)
    (j : Fin κ₁) (k : Fin κ₂) (l : Fin κ₃) : rankOne u v w j k l = u j * v k * w l := rfl

/-- The paper's gloss: `[M₁, M₂, M₃]` is the sum over `i` of the rank-one tensors built from the
`i`-th columns. -/
theorem triple_eq_sum_rankOne (M₁ : Matrix (Fin κ₁) (Fin r) ℂ) (M₂ : Matrix (Fin κ₂) (Fin r) ℂ)
    (M₃ : Matrix (Fin κ₃) (Fin r) ℂ) :
    triple M₁ M₂ M₃ =
      fun j k l => ∑ i, rankOne (fun j => M₁ j i) (fun k => M₂ k i) (fun l => M₃ l i) j k l :=
  rfl

/-- The same identity written as an equality of tensors: `triple` is the (pointwise) sum of the
rank-one tensors `M₁.col i ⊗ M₂.col i ⊗ M₃.col i`. -/
theorem triple_eq_sum_rankOne_col (M₁ : Matrix (Fin κ₁) (Fin r) ℂ)
    (M₂ : Matrix (Fin κ₂) (Fin r) ℂ) (M₃ : Matrix (Fin κ₃) (Fin r) ℂ) :
    triple M₁ M₂ M₃ = ∑ i, rankOne (M₁.col i) (M₂.col i) (M₃.col i) := by
  funext j k l
  simp [triple, rankOne, Finset.sum_apply]

/-! ### 2. Each `l`-slice is a matrix product -/

/-- The `l`-th frontal slice of `[M₁, M₂, M₃]` is `M₁ · diag(row l of M₃) · M₂ᵀ`. -/
theorem triple_slice_eq_mul (M₁ : Matrix (Fin κ₁) (Fin r) ℂ) (M₂ : Matrix (Fin κ₂) (Fin r) ℂ)
    (M₃ : Matrix (Fin κ₃) (Fin r) ℂ) (l : Fin κ₃) :
    (Matrix.of fun j k => triple M₁ M₂ M₃ j k l) =
      M₁ * Matrix.diagonal (fun i => M₃ l i) * M₂ᵀ := by
  ext j k
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply, triple, Matrix.mul_diagonal, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- The slice identity in the brief's literal form (functions rather than `Matrix.of`; the two
are definitionally the same since `Matrix m n α` unfolds to `m → n → α`). -/
theorem triple_slice_eq_mul' (M₁ : Matrix (Fin κ₁) (Fin r) ℂ) (M₂ : Matrix (Fin κ₂) (Fin r) ℂ)
    (M₃ : Matrix (Fin κ₃) (Fin r) ℂ) (l : Fin κ₃) :
    (fun j k => triple M₁ M₂ M₃ j k l) = M₁ * Matrix.diagonal (fun i => M₃ l i) * M₂ᵀ :=
  triple_slice_eq_mul M₁ M₂ M₃ l

/-! ### 3. Essential equality gives the same tensor -/

/-- If `N` is essentially equal to `M` (common column permutation, per-column scalings with
product `1`), the two triple products coincide. -/
theorem essentiallyEqual_triple_eq {M₁ : Matrix (Fin κ₁) (Fin r) ℂ}
    {M₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {N₂ : Matrix (Fin κ₂) (Fin r) ℂ}
    {N₃ : Matrix (Fin κ₃) (Fin r) ℂ} (h : EssentiallyEqual M₁ M₂ M₃ N₁ N₂ N₃) :
    triple N₁ N₂ N₃ = triple M₁ M₂ M₃ := by
  obtain ⟨σ, D₁, D₂, D₃, -, -, -, hD, h₁, h₂, h₃⟩ := h
  funext j k l
  simp only [triple]
  rw [← Equiv.sum_comp σ (fun i => N₁ j i * N₂ k i * N₃ l i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [h₁, h₂, h₃]
  calc M₁ j i * D₁ i * (M₂ k i * D₂ i) * (M₃ l i * D₃ i)
      = M₁ j i * M₂ k i * M₃ l i * (D₁ i * D₂ i * D₃ i) := by ring
    _ = M₁ j i * M₂ k i * M₃ l i := by rw [hD i, mul_one]

/-- Essential equality is reflexive (`σ = 1`, all scalings `1`). -/
theorem essentiallyEqual_refl (M₁ : Matrix (Fin κ₁) (Fin r) ℂ) (M₂ : Matrix (Fin κ₂) (Fin r) ℂ)
    (M₃ : Matrix (Fin κ₃) (Fin r) ℂ) : EssentiallyEqual M₁ M₂ M₃ M₁ M₂ M₃ :=
  ⟨1, fun _ => 1, fun _ => 1, fun _ => 1, fun _ => one_ne_zero, fun _ => one_ne_zero,
    fun _ => one_ne_zero, fun _ => by norm_num, fun _ _ => by simp, fun _ _ => by simp,
    fun _ _ => by simp⟩

/-! ### 4. K-rank `≥ 1` means "no zero column" -/

theorem krank_one_iff (M : Matrix (Fin κ) (Fin r) ℂ) :
    KRank M 1 ↔ ∀ i : Fin r, M.col i ≠ 0 := by
  constructor
  · intro h i
    have hli := h {i} (Finset.card_singleton i)
    let : Unique ({i} : Finset (Fin r)) :=
      ⟨⟨⟨i, Finset.mem_singleton_self i⟩⟩, fun x => Subtype.ext (Finset.mem_singleton.1 x.2)⟩
    exact (linearIndependent_unique_iff (R := ℂ)).1 hli
  · intro h S hS
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hS
    let : Unique ({i} : Finset (Fin r)) :=
      ⟨⟨⟨i, Finset.mem_singleton_self i⟩⟩, fun x => Subtype.ext (Finset.mem_singleton.1 x.2)⟩
    rw [linearIndependent_unique_iff]
    exact h _

/-! ### 5. The two forms of the hypothesis -/

/-- `a₁ + a₂ + a₃ ≤ r − 2` (Rhodes) is Kruskal's `I₁ + I₂ + I₃ ≥ 2r + 2` with `Iᵢ = r − aᵢ`. -/
theorem isType_sum_iff {a₁ a₂ a₃ r : ℕ} (hr : 2 ≤ r) (h₁ : a₁ ≤ r) (h₂ : a₂ ≤ r) (h₃ : a₃ ≤ r) :
    a₁ + a₂ + a₃ ≤ r - 2 ↔ 2 * r + 2 ≤ (r - a₁) + (r - a₂) + (r - a₃) := by
  omega

/-! ### 6. Monotonicity of the K-rank -/

/-- `KRank M k → KRank M k'` for `k' ≤ k ≤ r`. The extra hypothesis `k ≤ r` is necessary:
for `k > r` the predicate `KRank M k` is vacuously true (no `k`-subsets of `Fin r`), see
`krank_mono_needs_le` below. -/
theorem krank_mono {M : Matrix (Fin κ) (Fin r) ℂ} {k k' : ℕ} (hkk' : k' ≤ k) (hkr : k ≤ r)
    (h : KRank M k) : KRank M k' := by
  intro S hS
  obtain ⟨T, hST, -, hT⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ S)
    (n := k) (by omega) (by simpa using hkr)
  have hli := h T hT
  exact hli.comp (fun i : S => (⟨i.1, hST i.2⟩ : T)) fun a b hab => by
    apply Subtype.ext
    simpa using congrArg Subtype.val hab

/-- Witness that the brief's form of `krank_mono` (without `k ≤ r`) is false: the zero `1 × 1`
matrix has `KRank 0 2` (vacuously) but not `KRank 0 1`. -/
theorem krank_mono_needs_le :
    ¬ (∀ (M : Matrix (Fin 1) (Fin 1) ℂ) (k k' : ℕ), k' ≤ k → KRank M k → KRank M k') := by
  intro H
  have h2 : KRank (0 : Matrix (Fin 1) (Fin 1) ℂ) 2 := by
    intro S hS
    have := S.card_le_univ
    simp at this
    omega
  have h1 := H 0 2 1 (by norm_num) h2
  exact ((krank_one_iff _).1 h1 0) (by funext a; simp)

end Kruskal.Bridge

end
