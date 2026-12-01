/-
Paper K — Kruskal's uniqueness theorem for three-way tensors.

Shared interface. Definitions only: the triple product, the Kruskal rank,
Rhodes' "type (r; a1, a2, a3)" and the conclusion "essentially equal".
Both machines work against these names; do not redefine them.
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

noncomputable section

open Matrix BigOperators

namespace Kruskal

variable {κ₁ κ₂ κ₃ κ r : ℕ}

/-- The `r`-term triple product `[M₁, M₂, M₃]`: entry `(j,k,l)` is
`∑ i, M₁ j i * M₂ k i * M₃ l i`. Columns of each `Mᵢ` are indexed by `Fin r`. -/
def triple (M₁ : Matrix (Fin κ₁) (Fin r) ℂ) (M₂ : Matrix (Fin κ₂) (Fin r) ℂ)
    (M₃ : Matrix (Fin κ₃) (Fin r) ℂ) : Fin κ₁ → Fin κ₂ → Fin κ₃ → ℂ :=
  fun j k l => ∑ i, M₁ j i * M₂ k i * M₃ l i

/-- The Kruskal rank of `M` is **at least** `k`: every `k` columns of `M` are
linearly independent. -/
def KRank (M : Matrix (Fin κ) (Fin r) ℂ) (k : ℕ) : Prop :=
  ∀ S : Finset (Fin r), S.card = k → LinearIndependent ℂ (fun i : S => M.col (i : Fin r))

/-- `(M₁, M₂, M₃)` is of type `(r; a₁, a₂, a₃)`: each `Mᵢ` has `r` columns and
K-rank at least `r - aᵢ`. -/
def IsType (M₁ : Matrix (Fin κ₁) (Fin r) ℂ) (M₂ : Matrix (Fin κ₂) (Fin r) ℂ)
    (M₃ : Matrix (Fin κ₃) (Fin r) ℂ) (a₁ a₂ a₃ : ℕ) : Prop :=
  KRank M₁ (r - a₁) ∧ KRank M₂ (r - a₂) ∧ KRank M₃ (r - a₃)

/-- `Nᵢ = Mᵢ Dᵢ P`: the two triples differ by one common permutation of the
columns and invertible per-column scalars whose product is `1`. -/
def EssentiallyEqual (M₁ : Matrix (Fin κ₁) (Fin r) ℂ) (M₂ : Matrix (Fin κ₂) (Fin r) ℂ)
    (M₃ : Matrix (Fin κ₃) (Fin r) ℂ) (N₁ : Matrix (Fin κ₁) (Fin r) ℂ)
    (N₂ : Matrix (Fin κ₂) (Fin r) ℂ) (N₃ : Matrix (Fin κ₃) (Fin r) ℂ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin r)) (D₁ D₂ D₃ : Fin r → ℂ),
    (∀ i, D₁ i ≠ 0) ∧ (∀ i, D₂ i ≠ 0) ∧ (∀ i, D₃ i ≠ 0) ∧
      (∀ i, D₁ i * D₂ i * D₃ i = 1) ∧
      (∀ (j : Fin κ₁) (i : Fin r), N₁ j (σ i) = M₁ j i * D₁ i) ∧
      (∀ (k : Fin κ₂) (i : Fin r), N₂ k (σ i) = M₂ k i * D₂ i) ∧
      (∀ (l : Fin κ₃) (i : Fin r), N₃ l (σ i) = M₃ l i * D₃ i)

@[simp] theorem triple_apply (M₁ : Matrix (Fin κ₁) (Fin r) ℂ) (M₂ : Matrix (Fin κ₂) (Fin r) ℂ)
    (M₃ : Matrix (Fin κ₃) (Fin r) ℂ) (j : Fin κ₁) (k : Fin κ₂) (l : Fin κ₃) :
    triple M₁ M₂ M₃ j k l = ∑ i, M₁ j i * M₂ k i * M₃ l i := rfl

end Kruskal

end
