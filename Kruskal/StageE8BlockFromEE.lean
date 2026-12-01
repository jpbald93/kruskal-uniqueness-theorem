import Kruskal.StageE8LiftAssemble

/-!
# Stage K (john) — from ρ-frame `EssentiallyEqual` to the deleted-block conclusion

* `col_eq_scalar_of_krank_one` — a nonzero column cancels: `M.col p * a = M.col p * b ⇒ a = b`.
* `scalars_zero_of_krank_two` — two distinct columns of a K-rank-2 matrix cannot be proportional
  with nonzero coefficients.
* `tail_index_eq` — the uniqueness step: `e' (σ̂ i) = σ (shiftEmb i)`.
* `deleted_block_of_frame_ee` — the conclusion `(A) ∧ (B)` of
  `StageE8LiftAssemble.deleted_block_match`, verbatim, from the tail data plus the ρ-frame
  `EssentiallyEqual`.

Correction w.r.t. the brief: `KRank M₂ 2` alone is not enough; the scalar transfer also needs the
tail columns of `M₂` and `M₃` to be nonzero (`KRank M₂ 1`, `KRank M₃ 1`); for `r ≤ 1`,
`KRank M₂ 2` is vacuous.  See `REPORT_STAGE_K_JOHN.md` for the counterexample.  Both are
available at the call site from `IsType` and `hsum` (`r - aₐ ≥ 2`).
-/

noncomputable section

open Matrix BigOperators

namespace Kruskal.StageE8BlockFromEE

open Kruskal

/-- A column of a `KRank 1` matrix is nonzero, so it cancels. -/
theorem col_eq_scalar_of_krank_one {κ r : ℕ} {M : Matrix (Fin κ) (Fin r) ℂ} (hM : KRank M 1)
    (p : Fin r) {a b : ℂ} (h : ∀ k, M k p * a = M k p * b) : a = b := by
  classical
  have hli := hM {p} (Finset.card_singleton p)
  have hne : M.col p ≠ 0 := by
    have := hli.ne_zero ⟨p, Finset.mem_singleton_self p⟩
    simpa using this
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
  have hk' : M k p ≠ 0 := by simpa [Matrix.col] using hk
  exact mul_left_cancel₀ hk' (h k)

/-- Two distinct columns of a `KRank 2` matrix are linearly independent. -/
theorem scalars_zero_of_krank_two {κ r : ℕ} {M : Matrix (Fin κ) (Fin r) ℂ} (hM : KRank M 2)
    {p q : Fin r} (hpq : p ≠ q) {a b : ℂ} (h : ∀ k, M k p * a = M k q * b) : a = 0 ∧ b = 0 := by
  classical
  have hli := hM {p, q} (Finset.card_pair hpq)
  have hli' : LinearIndepOn ℂ M.col (({p, q} : Finset (Fin r)) : Set (Fin r)) := hli
  rw [Finset.coe_pair, LinearIndepOn.pair_iff _ hpq] at hli'
  have key := hli' a (-b) (by
    funext k
    have := h k
    show a * M k p + -b * M k q = 0
    rw [neg_mul, mul_comm a, mul_comm b, this]
    ring)
  exact ⟨key.1, neg_eq_zero.mp key.2⟩

/-- **Uniqueness on the tail**: the tail correspondence `e' ∘ σ̂` coincides with `σ ∘ shiftEmb`. -/
theorem tail_index_eq {κ₂ r s : ℕ} (hs : s ≤ r) {e' : Fin (r - s) → Fin r}
    {A B : Matrix (Fin κ₂) (Fin r) ℂ} (hK : KRank A 2)
    («σ̂» : Equiv.Perm (Fin (r - s))) (D : Fin (r - s) → ℂ) (hD : ∀ i, D i ≠ 0)
    (htail : ∀ (k : Fin κ₂) (i : Fin (r - s)), B k (e' («σ̂» i)) = A k (shiftEmb s r hs i) * D i)
    (σ : Equiv.Perm (Fin r)) (E : Fin r → ℂ)
    (hσ : ∀ (k : Fin κ₂) (i : Fin r), B k (σ i) = A k i * E i) (i : Fin (r - s)) :
    e' («σ̂» i) = σ (shiftEmb s r hs i) ∧
      (∀ k, A k (shiftEmb s r hs i) * E (shiftEmb s r hs i) = A k (shiftEmb s r hs i) * D i) := by
  set q := σ.symm (e' («σ̂» i)) with hq
  have hσq : σ q = e' («σ̂» i) := by simp [hq]
  have hprop : ∀ k, A k q * E q = A k (shiftEmb s r hs i) * D i := by
    intro k
    rw [← hσ k q, hσq, htail k i]
  by_cases hqi : q = shiftEmb s r hs i
  · refine ⟨by rw [← hσq, hqi], ?_⟩
    intro k
    have := hprop k
    rwa [hqi] at this
  · exact absurd (scalars_zero_of_krank_two hK hqi hprop).2 (hD i)

/-- **Stage K.** The conclusion of `StageE8LiftAssemble.deleted_block_match`, verbatim, from the
tail data and the ρ-frame `EssentiallyEqual`.  (`he'` is not needed: injectivity of `e'` on the
tail is a consequence.) -/
theorem deleted_block_of_frame_ee {κ₁ κ₂ κ₃ r s : ℕ} (hs : s ≤ r)
    {ρ : Equiv.Perm (Fin r)} {e' : Fin (r - s) → Fin r}
    {M₁ : Matrix (Fin κ₁) (Fin r) ℂ} {M₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {N₂ : Matrix (Fin κ₂) (Fin r) ℂ} {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (hK₂ : KRank M₂ 2) (hK₂₁ : KRank M₂ 1) (hK₃₁ : KRank M₃ 1)
    («σ̂» : Equiv.Perm (Fin (r - s))) (D₁ D₂ D₃ : Fin (r - s) → ℂ)
    (_hD₁ : ∀ i, D₁ i ≠ 0) (hD₂ : ∀ i, D₂ i ≠ 0) (hD₃ : ∀ i, D₃ i ≠ 0)
    (hprod : ∀ i, D₁ i * D₂ i * D₃ i = 1)
    (htail₂ : ∀ (k : Fin κ₂) (i : Fin (r - s)),
      (Kruskal.compCols ρ N₂) k (e' («σ̂» i)) = (Kruskal.compCols ρ M₂) k (shiftEmb s r hs i) * D₂ i)
    (htail₃ : ∀ (l : Fin κ₃) (i : Fin (r - s)),
      (Kruskal.compCols ρ N₃) l (e' («σ̂» i)) = (Kruskal.compCols ρ M₃) l (shiftEmb s r hs i) * D₃ i)
    (hEE : EssentiallyEqual (Kruskal.compCols ρ M₁) (Kruskal.compCols ρ M₂) (Kruskal.compCols ρ M₃)
      (Kruskal.compCols ρ N₁) (Kruskal.compCols ρ N₂) (Kruskal.compCols ρ N₃)) :
    (∀ (j : Fin κ₁) (i : Fin (r - s)),
      (Kruskal.compCols ρ N₁) j (e' («σ̂» i)) = (Kruskal.compCols ρ M₁) j (shiftEmb s r hs i) * D₁ i) ∧
    ∃ (τ : Fin s → Fin r) (c₁ c₂ c₃ : Fin s → ℂ),
      Function.Injective τ ∧ (∀ (i : Fin s) (j : Fin (r - s)), τ i ≠ e' j) ∧
      (∀ i, c₁ i ≠ 0) ∧ (∀ i, c₂ i ≠ 0) ∧ (∀ i, c₃ i ≠ 0) ∧
      (∀ i, c₁ i * c₂ i * c₃ i = 1) ∧
      (∀ (j : Fin κ₁) (i : Fin s), (Kruskal.compCols ρ N₁) j (τ i)
        = (Kruskal.compCols ρ M₁) j ⟨i, by omega⟩ * c₁ i) ∧
      (∀ (k : Fin κ₂) (i : Fin s), (Kruskal.compCols ρ N₂) k (τ i)
        = (Kruskal.compCols ρ M₂) k ⟨i, by omega⟩ * c₂ i) ∧
      (∀ (l : Fin κ₃) (i : Fin s), (Kruskal.compCols ρ N₃) l (τ i)
        = (Kruskal.compCols ρ M₃) l ⟨i, by omega⟩ * c₃ i) := by
  obtain ⟨σ, E₁, E₂, E₃, hE₁, hE₂, hE₃, hEp, h₁, h₂, h₃⟩ := hEE
  have hK₂' : KRank (Kruskal.compCols ρ M₂) 2 := KRank.compCols ρ.injective hK₂
  have hK₂₁' : KRank (Kruskal.compCols ρ M₂) 1 := KRank.compCols ρ.injective hK₂₁
  have hK₃₁' : KRank (Kruskal.compCols ρ M₃) 1 := KRank.compCols ρ.injective hK₃₁
  -- uniqueness on the tail (mode 2), and the scalar transfer on modes 2 and 3
  have hidx : ∀ i, e' («σ̂» i) = σ (shiftEmb s r hs i) := fun i =>
    (tail_index_eq hs hK₂' «σ̂» D₂ hD₂ htail₂ σ E₂ h₂ i).1
  have hE₂D : ∀ i, E₂ (shiftEmb s r hs i) = D₂ i := fun i =>
    col_eq_scalar_of_krank_one hK₂₁' _ (tail_index_eq hs hK₂' «σ̂» D₂ hD₂ htail₂ σ E₂ h₂ i).2
  have hE₃D : ∀ i, E₃ (shiftEmb s r hs i) = D₃ i := by
    intro i
    apply col_eq_scalar_of_krank_one hK₃₁' (shiftEmb s r hs i)
    intro l
    rw [← h₃ l, ← hidx i, htail₃ l i]
  have hE₁D : ∀ i, E₁ (shiftEmb s r hs i) = D₁ i := by
    intro i
    have hp1 := hEp (shiftEmb s r hs i)
    rw [hE₂D, hE₃D] at hp1
    have h23 : D₂ i * D₃ i ≠ 0 := mul_ne_zero (hD₂ i) (hD₃ i)
    have : E₁ (shiftEmb s r hs i) * (D₂ i * D₃ i) = D₁ i * (D₂ i * D₃ i) := by
      rw [← mul_assoc, hp1, ← mul_assoc, hprod i]
    exact mul_right_cancel₀ h23 this
  refine ⟨?_, fun i => σ ⟨i, by omega⟩, fun i => E₁ ⟨i, by omega⟩, fun i => E₂ ⟨i, by omega⟩,
    fun i => E₃ ⟨i, by omega⟩, ?_, ?_, fun i => hE₁ _, fun i => hE₂ _, fun i => hE₃ _,
    fun i => hEp _, fun j i => h₁ j _, fun k i => h₂ k _, fun l i => h₃ l _⟩
  · -- (A): the raw mode-1 tail
    intro j i
    rw [hidx i, h₁ j, hE₁D i]
  · -- τ injective
    intro a b hab
    have := σ.injective hab
    exact Fin.ext (by simpa using congrArg Fin.val this)
  · -- τ disjoint from the tail
    intro i j hij
    have hj : e' j = σ (shiftEmb s r hs («σ̂».symm j)) := by
      rw [← hidx, Equiv.apply_symm_apply]
    rw [hj] at hij
    have := congrArg Fin.val (σ.injective hij)
    simp only [shiftEmb] at this
    omega

/-! ## Call-site form: the K-rank hypotheses from `IsType` and `hsum` -/

/-- `KRank M (r - a)` gives `KRank M k` whenever `k ≤ r - a`, or vacuously when `r < k`. -/
theorem krank_of_le {κ r a k : ℕ} {M : Matrix (Fin κ) (Fin r) ℂ} (hM : KRank M (r - a))
    (hk : k ≤ r - a ∨ r < k) : KRank M k := by
  rcases hk with hk | hk
  · exact KRank.mono hM hk (Nat.sub_le r a)
  · intro S hS
    have := S.card_le_univ
    simp only [Fintype.card_fin] at this
    omega

/-- `deleted_block_of_frame_ee` with the K-rank hypotheses replaced by `deleted_block_match`'s own
binders `hT`, `hsum`. -/
theorem deleted_block_of_frame_ee' {κ₁ κ₂ κ₃ r s a₁ a₂ a₃ : ℕ} (hs : s ≤ r)
    {ρ : Equiv.Perm (Fin r)} {e' : Fin (r - s) → Fin r}
    {M₁ : Matrix (Fin κ₁) (Fin r) ℂ} {M₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {N₂ : Matrix (Fin κ₂) (Fin r) ℂ} {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (hT : IsType M₁ M₂ M₃ a₁ a₂ a₃) (hsum : a₁ + a₂ + a₃ = r - 2)
    («σ̂» : Equiv.Perm (Fin (r - s))) (D₁ D₂ D₃ : Fin (r - s) → ℂ)
    (hD₁ : ∀ i, D₁ i ≠ 0) (hD₂ : ∀ i, D₂ i ≠ 0) (hD₃ : ∀ i, D₃ i ≠ 0)
    (hprod : ∀ i, D₁ i * D₂ i * D₃ i = 1)
    (htail₂ : ∀ (k : Fin κ₂) (i : Fin (r - s)),
      (Kruskal.compCols ρ N₂) k (e' («σ̂» i)) = (Kruskal.compCols ρ M₂) k (shiftEmb s r hs i) * D₂ i)
    (htail₃ : ∀ (l : Fin κ₃) (i : Fin (r - s)),
      (Kruskal.compCols ρ N₃) l (e' («σ̂» i)) = (Kruskal.compCols ρ M₃) l (shiftEmb s r hs i) * D₃ i)
    (hEE : EssentiallyEqual (Kruskal.compCols ρ M₁) (Kruskal.compCols ρ M₂) (Kruskal.compCols ρ M₃)
      (Kruskal.compCols ρ N₁) (Kruskal.compCols ρ N₂) (Kruskal.compCols ρ N₃)) :
    (∀ (j : Fin κ₁) (i : Fin (r - s)),
      (Kruskal.compCols ρ N₁) j (e' («σ̂» i)) = (Kruskal.compCols ρ M₁) j (shiftEmb s r hs i) * D₁ i) ∧
    ∃ (τ : Fin s → Fin r) (c₁ c₂ c₃ : Fin s → ℂ),
      Function.Injective τ ∧ (∀ (i : Fin s) (j : Fin (r - s)), τ i ≠ e' j) ∧
      (∀ i, c₁ i ≠ 0) ∧ (∀ i, c₂ i ≠ 0) ∧ (∀ i, c₃ i ≠ 0) ∧
      (∀ i, c₁ i * c₂ i * c₃ i = 1) ∧
      (∀ (j : Fin κ₁) (i : Fin s), (Kruskal.compCols ρ N₁) j (τ i)
        = (Kruskal.compCols ρ M₁) j ⟨i, by omega⟩ * c₁ i) ∧
      (∀ (k : Fin κ₂) (i : Fin s), (Kruskal.compCols ρ N₂) k (τ i)
        = (Kruskal.compCols ρ M₂) k ⟨i, by omega⟩ * c₂ i) ∧
      (∀ (l : Fin κ₃) (i : Fin s), (Kruskal.compCols ρ N₃) l (τ i)
        = (Kruskal.compCols ρ M₃) l ⟨i, by omega⟩ * c₃ i) :=
  deleted_block_of_frame_ee hs (krank_of_le hT.2.1 (by omega)) (krank_of_le hT.2.1 (by omega))
    (krank_of_le hT.2.2 (by omega)) «σ̂» D₁ D₂ D₃ hD₁ hD₂ hD₃ hprod htail₂ htail₃ hEE

/-! ## Why `KRank M₂ 2` alone is not enough -/

/-- The statement with only `KRank M₂ 2` (the brief's minimal hypothesis), conclusion (A) only. -/
def OnlyKRankTwo : Prop :=
  ∀ {κ₁ κ₂ κ₃ r s : ℕ} (hs : s ≤ r) {ρ : Equiv.Perm (Fin r)} {e' : Fin (r - s) → Fin r}
    {M₁ : Matrix (Fin κ₁) (Fin r) ℂ} {M₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {N₂ : Matrix (Fin κ₂) (Fin r) ℂ} {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (_hK₂ : KRank M₂ 2) (_he' : Function.Injective e')
    («σ̂» : Equiv.Perm (Fin (r - s))) (D₁ D₂ D₃ : Fin (r - s) → ℂ)
    (_hD₁ : ∀ i, D₁ i ≠ 0) (_hD₂ : ∀ i, D₂ i ≠ 0) (_hD₃ : ∀ i, D₃ i ≠ 0)
    (_hprod : ∀ i, D₁ i * D₂ i * D₃ i = 1)
    (_htail₂ : ∀ (k : Fin κ₂) (i : Fin (r - s)),
      (Kruskal.compCols ρ N₂) k (e' («σ̂» i)) = (Kruskal.compCols ρ M₂) k (shiftEmb s r hs i) * D₂ i)
    (_htail₃ : ∀ (l : Fin κ₃) (i : Fin (r - s)),
      (Kruskal.compCols ρ N₃) l (e' («σ̂» i)) = (Kruskal.compCols ρ M₃) l (shiftEmb s r hs i) * D₃ i)
    (_hEE : EssentiallyEqual (Kruskal.compCols ρ M₁) (Kruskal.compCols ρ M₂) (Kruskal.compCols ρ M₃)
      (Kruskal.compCols ρ N₁) (Kruskal.compCols ρ N₂) (Kruskal.compCols ρ N₃)),
    ∀ (j : Fin κ₁) (i : Fin (r - s)),
      (Kruskal.compCols ρ N₁) j (e' («σ̂» i)) = (Kruskal.compCols ρ M₁) j (shiftEmb s r hs i) * D₁ i

/-- Counterexample: `r = 1`, `s = 0`, `κ = 1`, `M = N = ([1],[0],[1])`, `D = (2, 1/2, 1)`.
`KRank M₂ 2` is vacuous (one column), `M₂ = 0` makes `htail₂` hold for any `D₂`, and `hEE`
holds with `σ = 1`, scalars `1`; but (A) says `1 = 1 * 2`. -/
theorem not_onlyKRankTwo : ¬ OnlyKRankTwo := by
  intro H
  have hK : KRank (0 : Matrix (Fin 1) (Fin 1) ℂ) 2 := by
    intro S hS
    have := S.card_le_univ
    simp only [Fintype.card_fin] at this
    omega
  have hEE : EssentiallyEqual
      (Kruskal.compCols (1 : Equiv.Perm (Fin 1)) (1 : Matrix (Fin 1) (Fin 1) ℂ))
      (Kruskal.compCols (1 : Equiv.Perm (Fin 1)) (0 : Matrix (Fin 1) (Fin 1) ℂ))
      (Kruskal.compCols (1 : Equiv.Perm (Fin 1)) (1 : Matrix (Fin 1) (Fin 1) ℂ))
      (Kruskal.compCols (1 : Equiv.Perm (Fin 1)) (1 : Matrix (Fin 1) (Fin 1) ℂ))
      (Kruskal.compCols (1 : Equiv.Perm (Fin 1)) (0 : Matrix (Fin 1) (Fin 1) ℂ))
      (Kruskal.compCols (1 : Equiv.Perm (Fin 1)) (1 : Matrix (Fin 1) (Fin 1) ℂ)) :=
    ⟨1, fun _ => 1, fun _ => 1, fun _ => 1, fun _ => one_ne_zero, fun _ => one_ne_zero,
      fun _ => one_ne_zero, fun _ => by norm_num, fun _ _ => by simp, fun _ _ => by simp,
      fun _ _ => by simp⟩
  have h := @H 1 1 1 1 0 (by norm_num) 1 (fun i => ⟨i, by omega⟩) 1 0 1 1 0 1 hK
    (fun a b _ => Fin.ext (by have := a.isLt; have := b.isLt; omega)) 1
    (fun _ => 2) (fun _ => 1 / 2) (fun _ => 1)
    (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => one_ne_zero) (fun _ => by norm_num)
    (fun k i => by simp [Kruskal.compCols])
    (fun l i => by
      have hi : i = ⟨0, by norm_num⟩ := Fin.ext (by have := i.isLt; omega)
      subst hi
      simp [Kruskal.compCols, shiftEmb, Matrix.one_apply])
    hEE 0 ⟨0, by norm_num⟩
  simp [Kruskal.compCols, shiftEmb, Matrix.one_apply] at h

#print axioms deleted_block_of_frame_ee
#print axioms deleted_block_of_frame_ee'
#print axioms not_onlyKRankTwo

end Kruskal.StageE8BlockFromEE
