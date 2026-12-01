/-
BRIEF K1aux — contraction / column-restriction bookkeeping for Rhodes Theorem 3.
Depends only on `Kruskal.Defs`.
-/
import Kruskal.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset

noncomputable section

open Matrix BigOperators

namespace Kruskal

/-! ## Part 1 — contracting the triple with a vector -/

/-- Contract the first mode of a triple product against `w`. -/
def contract₁ {κ₁ κ₂ κ₃ : ℕ} (w : Fin κ₁ → ℂ)
    (T : Fin κ₁ → Fin κ₂ → Fin κ₃ → ℂ) : Fin κ₂ → Fin κ₃ → ℂ :=
  fun k l => ∑ j, w j * T j k l

/-- `w ⬝ M` : the row vector obtained by contracting the rows of `M` with `w`. -/
def matVec {κ r : ℕ} (w : Fin κ → ℂ) (M : Matrix (Fin κ) (Fin r) ℂ) : Fin r → ℂ :=
  fun i => ∑ j, w j * M j i

section Part1

variable {κ₁ κ₂ κ₃ κ r : ℕ}

/-- Item 1: the sum swap, as an equality of functions. -/
theorem contract₁_triple (w : Fin κ₁ → ℂ) (M₁ : Matrix (Fin κ₁) (Fin r) ℂ)
    (M₂ : Matrix (Fin κ₂) (Fin r) ℂ) (M₃ : Matrix (Fin κ₃) (Fin r) ℂ) :
    contract₁ w (triple M₁ M₂ M₃) = fun k l => ∑ i, matVec w M₁ i * M₂ k i * M₃ l i := by
  funext k l
  simp only [contract₁, matVec, triple_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Item 2: the pointwise form of item 1. -/
theorem contract₁_triple_eq (w : Fin κ₁ → ℂ) (M₁ : Matrix (Fin κ₁) (Fin r) ℂ)
    (M₂ : Matrix (Fin κ₂) (Fin r) ℂ) (M₃ : Matrix (Fin κ₃) (Fin r) ℂ) :
    ∀ k l, contract₁ w (triple M₁ M₂ M₃) k l = ∑ i, matVec w M₁ i * M₂ k i * M₃ l i := by
  intro k l
  rw [contract₁_triple]

/-- Item 3. -/
theorem contract₁_congr (w : Fin κ₁ → ℂ) {T S : Fin κ₁ → Fin κ₂ → Fin κ₃ → ℂ}
    (h : ∀ j k l, T j k l = S j k l) : contract₁ w T = contract₁ w S := by
  funext k l
  simp only [contract₁, h]

/-- Item 4a: additivity in `w`. -/
theorem contract₁_add (w v : Fin κ₁ → ℂ) (T : Fin κ₁ → Fin κ₂ → Fin κ₃ → ℂ) :
    contract₁ (w + v) T = contract₁ w T + contract₁ v T := by
  funext k l
  simp only [contract₁, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Item 4b: homogeneity in `w`. -/
theorem contract₁_smul (c : ℂ) (w : Fin κ₁ → ℂ) (T : Fin κ₁ → Fin κ₂ → Fin κ₃ → ℂ) :
    contract₁ (c • w) T = c • contract₁ w T := by
  funext k l
  simp only [contract₁, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- Item 5. -/
theorem contract₁_triple_eq_of_triple_eq {M₁ N₁ : Matrix (Fin κ₁) (Fin r) ℂ}
    {M₂ N₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (h : triple M₁ M₂ M₃ = triple N₁ N₂ N₃) (w : Fin κ₁ → ℂ) :
    contract₁ w (triple M₁ M₂ M₃) = contract₁ w (triple N₁ N₂ N₃) := by
  rw [h]

/-- Item 6 (the true, unconditional form): `matVec w M = 0` iff every column of `M`
is annihilated by `w`. The tempting form `matVec w M = 0 ↔ w = 0` is false in general
(take `M = 0`, `w ≠ 0`); it needs linearly independent rows, see
`matVec_eq_zero_iff_of_linearIndependent`. -/
theorem matVec_eq_zero_iff (w : Fin κ → ℂ) (M : Matrix (Fin κ) (Fin r) ℂ) :
    matVec w M = 0 ↔ ∀ i, ∑ j, w j * M j i = 0 := by
  constructor
  · intro h i; exact congrFun h i
  · intro h; funext i; exact h i

/-- Item 6 (corrected "↔ w = 0" form): with linearly independent rows. -/
theorem matVec_eq_zero_iff_of_linearIndependent (w : Fin κ → ℂ)
    (M : Matrix (Fin κ) (Fin r) ℂ) (hM : LinearIndependent ℂ M.row) :
    matVec w M = 0 ↔ w = 0 := by
  constructor
  · intro h
    have key : ∑ j, w j • M.row j = 0 := by
      funext i
      simpa [Finset.sum_apply, Matrix.row, matVec] using congrFun h i
    funext j
    exact Fintype.linearIndependent_iff.mp hM w key j
  · rintro rfl
    funext i
    simp [matVec]

end Part1

/-! ## Part 2 — restricting the columns -/

/-- Keep only the columns selected by `e`. -/
def compCols {κ r m : ℕ} (e : Fin m → Fin r) (M : Matrix (Fin κ) (Fin r) ℂ) :
    Matrix (Fin κ) (Fin m) ℂ := fun j i => M j (e i)

section Part2

variable {κ₁ κ₂ κ₃ κ r m : ℕ}

/-- Item 7. -/
theorem triple_compCols (e : Fin m → Fin r) (M₁ : Matrix (Fin κ₁) (Fin r) ℂ)
    (M₂ : Matrix (Fin κ₂) (Fin r) ℂ) (M₃ : Matrix (Fin κ₃) (Fin r) ℂ) :
    triple (compCols e M₁) (compCols e M₂) (compCols e M₃)
      = fun j k l => ∑ i : Fin m, M₁ j (e i) * M₂ k (e i) * M₃ l (e i) := rfl

/-- Item 8 (correct direction): `compCols e` is injective on matrices when `e` is
*surjective* (not injective: e.g. `m = 0` kills all information). -/
theorem compCols_injective {e : Fin m → Fin r} (he : Function.Surjective e) :
    Function.Injective (compCols (κ := κ) e) := by
  intro M N h
  funext j i
  obtain ⟨i', rfl⟩ := he i
  exact congrFun (congrFun h j) i'

/-- Item 8, pointwise form. -/
theorem eq_of_compCols_eq {e : Fin m → Fin r} (he : Function.Surjective e)
    {M N : Matrix (Fin κ) (Fin r) ℂ} (h : ∀ j i, M j (e i) = N j (e i)) :
    ∀ j i, M j i = N j i := by
  intro j i
  obtain ⟨i', rfl⟩ := he i
  exact h j i'

@[simp] theorem compCols_col (e : Fin m → Fin r) (M : Matrix (Fin κ) (Fin r) ℂ) (i : Fin m) :
    (compCols e M).col i = M.col (e i) := rfl

/-- Item 9. -/
theorem KRank.compCols {e : Fin m → Fin r} (he : Function.Injective e)
    {M : Matrix (Fin κ) (Fin r) ℂ} {k : ℕ} (hM : KRank M k) :
    KRank (Kruskal.compCols e M) k := by
  intro S hS
  let emb : Fin m ↪ Fin r := ⟨e, he⟩
  have hli := hM (S.map emb) (by rw [Finset.card_map, hS])
  let f : S → (S.map emb) := fun i => ⟨e i, Finset.mem_map_of_mem emb i.2⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    exact he (congrArg Subtype.val hab)
  exact hli.comp f hf

/-- Monotonicity of K-rank: if every `k` columns are independent and `k ≤ r`, then every
`k' ≤ k` columns are independent. -/
theorem KRank.mono {M : Matrix (Fin κ) (Fin r) ℂ} {k k' : ℕ} (hM : KRank M k)
    (hk' : k' ≤ k) (hk : k ≤ r) : KRank M k' := by
  intro S hS
  obtain ⟨U, hSU, -, hU⟩ :=
    Finset.exists_subsuperset_card_eq (Finset.subset_univ S) (hS ▸ hk')
      (by simpa using hk)
  have hli := hM U hU
  let f : S → U := fun i => ⟨i.1, hSU i.2⟩
  have hf : Function.Injective f := by
    intro a b hab
    have h' := congrArg Subtype.val hab
    exact Subtype.ext h'
  exact hli.comp f hf

/-- Restricting to `m` injectively chosen columns: `KRank M (r - a)` gives
`KRank (compCols e M) (m - a)`. -/
theorem KRank.compCols_sub {e : Fin m → Fin r} (he : Function.Injective e)
    {M : Matrix (Fin κ) (Fin r) ℂ} {a : ℕ} (hM : KRank M (r - a)) :
    KRank (Kruskal.compCols e M) (m - a) := by
  have hmr : m ≤ r := by simpa using Fintype.card_le_of_injective e he
  exact KRank.compCols he (KRank.mono hM (Nat.sub_le_sub_right hmr a) (Nat.sub_le r a))

/-- Item 10. -/
theorem IsType.compCols {e : Fin m → Fin r} (he : Function.Injective e)
    {M₁ : Matrix (Fin κ₁) (Fin r) ℂ} {M₂ : Matrix (Fin κ₂) (Fin r) ℂ}
    {M₃ : Matrix (Fin κ₃) (Fin r) ℂ} {a₁ a₂ a₃ : ℕ} (h : IsType M₁ M₂ M₃ a₁ a₂ a₃) :
    IsType (Kruskal.compCols e M₁) (Kruskal.compCols e M₂) (Kruskal.compCols e M₃)
      a₁ a₂ a₃ :=
  ⟨KRank.compCols_sub he h.1, KRank.compCols_sub he h.2.1, KRank.compCols_sub he h.2.2⟩

end Part2

/-! ## Part 3 — deleting the first `s` columns -/

/-- Item 11: `i ↦ s + i`. -/
def shiftEmb (s r : ℕ) (h : s ≤ r) : Fin (r - s) → Fin r :=
  fun i => ⟨s + i, by omega⟩

/-- Item 12. -/
theorem shiftEmb_injective (s r : ℕ) (h : s ≤ r) : Function.Injective (shiftEmb s r h) := by
  intro a b hab
  have := congrArg Fin.val hab
  simp only [shiftEmb] at this
  exact Fin.ext (by omega)

/-- Item 13. -/
def deleteFirstCols {κ r : ℕ} (s : ℕ) (h : s ≤ r) (M : Matrix (Fin κ) (Fin r) ℂ) :
    Matrix (Fin κ) (Fin (r - s)) ℂ :=
  compCols (shiftEmb s r h) M

section Part3

variable {κ₁ κ₂ κ₃ κ r : ℕ}

/-- Item 14. -/
theorem deleteFirstCols_triple (s : ℕ) (h : s ≤ r) (M₁ : Matrix (Fin κ₁) (Fin r) ℂ)
    (M₂ : Matrix (Fin κ₂) (Fin r) ℂ) (M₃ : Matrix (Fin κ₃) (Fin r) ℂ) :
    ∀ j k l, triple (deleteFirstCols s h M₁) (deleteFirstCols s h M₂)
        (deleteFirstCols s h M₃) j k l
      = ∑ i : Fin (r - s), M₁ j ⟨s + i, by omega⟩ * M₂ k ⟨s + i, by omega⟩
          * M₃ l ⟨s + i, by omega⟩ := fun _ _ _ => rfl

/-- Item 15a. -/
theorem KRank.deleteFirstCols (s : ℕ) (h : s ≤ r) {M : Matrix (Fin κ) (Fin r) ℂ} {k : ℕ}
    (hM : KRank M k) : KRank (Kruskal.deleteFirstCols s h M) k :=
  KRank.compCols (shiftEmb_injective s r h) hM

/-- Item 15b. Type `(r; a₁,a₂,a₃)` restricts to type `(r - s; a₁,a₂,a₃)`. -/
theorem IsType.deleteFirstCols (s : ℕ) (h : s ≤ r)
    {M₁ : Matrix (Fin κ₁) (Fin r) ℂ} {M₂ : Matrix (Fin κ₂) (Fin r) ℂ}
    {M₃ : Matrix (Fin κ₃) (Fin r) ℂ} {a₁ a₂ a₃ : ℕ} (hT : IsType M₁ M₂ M₃ a₁ a₂ a₃) :
    IsType (Kruskal.deleteFirstCols s h M₁) (Kruskal.deleteFirstCols s h M₂)
      (Kruskal.deleteFirstCols s h M₃) a₁ a₂ a₃ :=
  IsType.compCols (shiftEmb_injective s r h) hT

end Part3

end Kruskal

end
