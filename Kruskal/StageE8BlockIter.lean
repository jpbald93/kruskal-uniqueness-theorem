import Kruskal.StageE8BlockFromEE
import Kruskal.StageE8LiftAssemble

/-!
# Stage M (john) — the iteration over `s`: one deleted column at a time

Everything happens in a fixed ρ-frame, written with general matrices `A = compCols ρ M`,
`B = compCols ρ N` (the verbatim forms below instantiate them).

* `BlockMatch t E A B` — the (B)-shape for the first `t` columns of `A`, matched into `B`,
  avoiding the columns `E : Fin m → Fin r` (any `m`).  (B) of `deleted_block_match` is
  `BlockMatch s e' (compCols ρ M) (compCols ρ N)`.
* `Seed t E A B` — one matched column triple for column `⟨t, _⟩` (the brief's seed); the nonzero
  conditions are not asked for (they follow from `c₁ c₂ c₃ = 1`).
* `blockMatch_zero`, `blockMatch_succ` — `t = 0`, and `t → t + 1` via `Fin.snoc`/`Fin.lastCases`;
  injectivity of the extended `τ` is **derived** from `KRank A₂ 2` (the seed cannot mention the
  existential `τ`).
* `blockMatch_mono` — transport of the avoidance set.
* `deleted_block_succ` — **Deliverable 1**, in `deleted_block_match`'s verbatim shape at `s + 1`.
* `deleted_block_succ_of_frame` — the `s → s + 1` index bookkeeping across *instances*: the literal
  `s`-conclusion plus the `s`-tail yields the literal `(s+1)`-conclusion and `(s+1)`-tail for the
  restricted tail; the seed is the tail clause at index `0` (`shiftEmb s r ⟨0⟩ = ⟨s⟩`).  Needs
  `s < r` (at `s = r` there is no tail column to promote).
* `deleted_block_of_seeds`, `deleted_block_match_of_seeds` — **Deliverable 2**: (A) passed through,
  (B) from `s` seeds, by iterating `blockMatch_succ`.
* `seed_avoids_tail`, `deleted_block_match_of_raw_seeds` — the seeds' disjointness clause is
  derivable from `htail₂` + `KRank M₂ 2`; the remaining obligation is `s` bare matched triples.
* `StepWithoutKRank`, `not_stepWithoutKRank` — correction: the step with the brief's seed shape
  and no K-rank hypothesis is false (the seed may reuse an already matched column).

Not imported by `Kruskal.lean`.
-/

noncomputable section

open Matrix BigOperators

namespace Kruskal.StageE8BlockIter

open Kruskal

/-! ## The block predicate and the seed -/

/-- The first `t` columns of `A` are matched (injectively, avoiding `E`) to columns of `B`. -/
def BlockMatch {κ₁ κ₂ κ₃ r m : ℕ} (t : ℕ) (ht : t ≤ r) (E : Fin m → Fin r)
    (A₁ : Matrix (Fin κ₁) (Fin r) ℂ) (A₂ : Matrix (Fin κ₂) (Fin r) ℂ) (A₃ : Matrix (Fin κ₃) (Fin r) ℂ)
    (B₁ : Matrix (Fin κ₁) (Fin r) ℂ) (B₂ : Matrix (Fin κ₂) (Fin r) ℂ) (B₃ : Matrix (Fin κ₃) (Fin r) ℂ) :
    Prop :=
  ∃ (τ : Fin t → Fin r) (c₁ c₂ c₃ : Fin t → ℂ),
    Function.Injective τ ∧ (∀ (i : Fin t) (j : Fin m), τ i ≠ E j) ∧
    (∀ i, c₁ i ≠ 0) ∧ (∀ i, c₂ i ≠ 0) ∧ (∀ i, c₃ i ≠ 0) ∧
    (∀ i, c₁ i * c₂ i * c₃ i = 1) ∧
    (∀ (j : Fin κ₁) (i : Fin t), B₁ j (τ i) = A₁ j ⟨i, lt_of_lt_of_le i.isLt ht⟩ * c₁ i) ∧
    (∀ (k : Fin κ₂) (i : Fin t), B₂ k (τ i) = A₂ k ⟨i, lt_of_lt_of_le i.isLt ht⟩ * c₂ i) ∧
    (∀ (l : Fin κ₃) (i : Fin t), B₃ l (τ i) = A₃ l ⟨i, lt_of_lt_of_le i.isLt ht⟩ * c₃ i)

/-- The seed for column `⟨t, _⟩`: one matched column triple, avoiding `E`. -/
def Seed {κ₁ κ₂ κ₃ r m : ℕ} (t : ℕ) (ht : t < r) (E : Fin m → Fin r)
    (A₁ : Matrix (Fin κ₁) (Fin r) ℂ) (A₂ : Matrix (Fin κ₂) (Fin r) ℂ) (A₃ : Matrix (Fin κ₃) (Fin r) ℂ)
    (B₁ : Matrix (Fin κ₁) (Fin r) ℂ) (B₂ : Matrix (Fin κ₂) (Fin r) ℂ) (B₃ : Matrix (Fin κ₃) (Fin r) ℂ) :
    Prop :=
  ∃ (p : Fin r), (∀ j : Fin m, p ≠ E j) ∧ ∃ (d₁ d₂ d₃ : ℂ), d₁ * d₂ * d₃ = 1 ∧
    (∀ j : Fin κ₁, B₁ j p = A₁ j ⟨t, ht⟩ * d₁) ∧
    (∀ k : Fin κ₂, B₂ k p = A₂ k ⟨t, ht⟩ * d₂) ∧
    (∀ l : Fin κ₃, B₃ l p = A₃ l ⟨t, ht⟩ * d₃)

section Iter

variable {κ₁ κ₂ κ₃ r m : ℕ} {E : Fin m → Fin r}
  {A₁ : Matrix (Fin κ₁) (Fin r) ℂ} {A₂ : Matrix (Fin κ₂) (Fin r) ℂ} {A₃ : Matrix (Fin κ₃) (Fin r) ℂ}
  {B₁ : Matrix (Fin κ₁) (Fin r) ℂ} {B₂ : Matrix (Fin κ₂) (Fin r) ℂ} {B₃ : Matrix (Fin κ₃) (Fin r) ℂ}

theorem blockMatch_zero : BlockMatch 0 (Nat.zero_le r) E A₁ A₂ A₃ B₁ B₂ B₃ :=
  ⟨Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun a => a.elim0, fun a => a.elim0,
    fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0,
    fun _ a => a.elim0, fun _ a => a.elim0, fun _ a => a.elim0⟩

/-- Shrinking the avoided set. -/
theorem blockMatch_mono {m' : ℕ} {E' : Fin m' → Fin r} (hE : ∀ j', ∃ j, E' j' = E j)
    {t : ℕ} {ht : t ≤ r} (h : BlockMatch t ht E A₁ A₂ A₃ B₁ B₂ B₃) :
    BlockMatch t ht E' A₁ A₂ A₃ B₁ B₂ B₃ := by
  obtain ⟨τ, c₁, c₂, c₃, hτ, hdisj, rest⟩ := h
  refine ⟨τ, c₁, c₂, c₃, hτ, ?_, rest⟩
  intro i j' hij
  obtain ⟨j, hj⟩ := hE j'
  exact hdisj i j (hij.trans hj)

/-- **The step** `t → t + 1`, one deleted column at a time.  Injectivity of the extended `τ`
comes from `KRank A₂ 2`: the seed column cannot coincide with an already matched one, since
`A₂` would then have two proportional distinct columns. -/
theorem blockMatch_succ (hK₂ : KRank A₂ 2) {t : ℕ} (ht : t < r)
    (h : BlockMatch t ht.le E A₁ A₂ A₃ B₁ B₂ B₃) (seed : Seed t ht E A₁ A₂ A₃ B₁ B₂ B₃) :
    BlockMatch (t + 1) ht E A₁ A₂ A₃ B₁ B₂ B₃ := by
  obtain ⟨τ, c₁, c₂, c₃, hτ, hdisj, hc₁, hc₂, hc₃, hcp, hb₁, hb₂, hb₃⟩ := h
  obtain ⟨p, hpE, d₁, d₂, d₃, hdp, hp₁, hp₂, hp₃⟩ := seed
  have hd₂ : d₂ ≠ 0 := by
    intro h0; rw [h0] at hdp; simp at hdp
  -- the seed column is new
  have hnew : ∀ i : Fin t, τ i ≠ p := by
    intro i hi
    have hne : (⟨i, lt_of_lt_of_le i.isLt ht.le⟩ : Fin r) ≠ ⟨t, ht⟩ := by
      intro h'; have := congrArg Fin.val h'; simp at this; omega
    have := StageE8BlockFromEE.scalars_zero_of_krank_two hK₂ hne (a := c₂ i) (b := d₂)
      (fun k => by rw [← hb₂ k i, ← hp₂ k, hi])
    exact hc₂ i this.1
  refine ⟨Fin.snoc (α := fun _ => Fin r) τ p, Fin.snoc (α := fun _ => ℂ) c₁ d₁,
    Fin.snoc (α := fun _ => ℂ) c₂ d₂, Fin.snoc (α := fun _ => ℂ) c₃ d₃, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro a b hab
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => rfl
      | cast b =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
        exact absurd hab.symm (hnew b)
    | cast a =>
      induction b using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
        exact absurd hab (hnew a)
      | cast b =>
        simp only [Fin.snoc_castSucc] at hab
        rw [hτ hab]
  · intro i j
    induction i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using hpE j
    | cast i => simpa only [Fin.snoc_castSucc] using hdisj i j
  · intro i
    induction i using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last]
      intro h0; rw [h0] at hdp; simp at hdp
    | cast i => simpa only [Fin.snoc_castSucc] using hc₁ i
  · intro i
    induction i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using hd₂
    | cast i => simpa only [Fin.snoc_castSucc] using hc₂ i
  · intro i
    induction i using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last]
      intro h0; rw [h0] at hdp; simp at hdp
    | cast i => simpa only [Fin.snoc_castSucc] using hc₃ i
  · intro i
    induction i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using hdp
    | cast i => simpa only [Fin.snoc_castSucc] using hcp i
  · intro j i
    induction i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last, Fin.val_last] using hp₁ j
    | cast i => simpa only [Fin.snoc_castSucc, Fin.val_castSucc] using hb₁ j i
  · intro k i
    induction i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last, Fin.val_last] using hp₂ k
    | cast i => simpa only [Fin.snoc_castSucc, Fin.val_castSucc] using hb₂ k i
  · intro l i
    induction i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last, Fin.val_last] using hp₃ l
    | cast i => simpa only [Fin.snoc_castSucc, Fin.val_castSucc] using hb₃ l i

/-- Iterating the step: `t` seeds give `BlockMatch t`. -/
theorem blockMatch_of_seeds (hK₂ : KRank A₂ 2) {s : ℕ} (hs : s ≤ r)
    (seeds : ∀ i : Fin s, Seed i (lt_of_lt_of_le i.isLt hs) E A₁ A₂ A₃ B₁ B₂ B₃) :
    BlockMatch s hs E A₁ A₂ A₃ B₁ B₂ B₃ := by
  suffices H : ∀ t (ht : t ≤ s), BlockMatch t (ht.trans hs) E A₁ A₂ A₃ B₁ B₂ B₃ from H s le_rfl
  intro t
  induction t with
  | zero => intro _; exact blockMatch_zero
  | succ t ih =>
    intro ht
    exact blockMatch_succ hK₂ (by omega) (ih (by omega)) (seeds ⟨t, by omega⟩)

end Iter

/-! ## Why the step needs `KRank A₂ 2` (or a seed that avoids `range τ`) -/

/-- The step with the brief's seed shape and no K-rank hypothesis. -/
def StepWithoutKRank : Prop :=
  ∀ {κ₁ κ₂ κ₃ r m : ℕ} {E : Fin m → Fin r}
    {A₁ : Matrix (Fin κ₁) (Fin r) ℂ} {A₂ : Matrix (Fin κ₂) (Fin r) ℂ} {A₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {B₁ : Matrix (Fin κ₁) (Fin r) ℂ} {B₂ : Matrix (Fin κ₂) (Fin r) ℂ} {B₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {t : ℕ} (ht : t < r),
    BlockMatch t ht.le E A₁ A₂ A₃ B₁ B₂ B₃ → Seed t ht E A₁ A₂ A₃ B₁ B₂ B₃ →
    BlockMatch (t + 1) ht E A₁ A₂ A₃ B₁ B₂ B₃

/-- Counterexample: `r = 2`, `t = 1`, `κ = 1`, `m = 0`, `A = [1 1]`, `B = [1 0]` on all modes.
Column `0` is matched to `0`, and the seed for column `1` is again `p = 0` (legitimate: the two
columns of `A` coincide); but no injective `τ : Fin 2 → Fin 2` can hit the zero column of `B`. -/
theorem not_stepWithoutKRank : ¬ StepWithoutKRank := by
  intro H
  let A : Matrix (Fin 1) (Fin 2) ℂ := fun _ _ => 1
  let B : Matrix (Fin 1) (Fin 2) ℂ := fun _ i => if i = 0 then 1 else 0
  have h1 : BlockMatch 1 (by norm_num) (Fin.elim0 : Fin 0 → Fin 2) A A A B B B :=
    ⟨fun _ => 0, fun _ => 1, fun _ => 1, fun _ => 1, fun a b _ => Subsingleton.elim a b,
      fun _ j => j.elim0, fun _ => one_ne_zero, fun _ => one_ne_zero, fun _ => one_ne_zero,
      fun _ => by norm_num, fun _ _ => by simp [A, B], fun _ _ => by simp [A, B],
      fun _ _ => by simp [A, B]⟩
  have hseed : Seed 1 (by norm_num) (Fin.elim0 : Fin 0 → Fin 2) A A A B B B :=
    ⟨0, fun j => j.elim0, 1, 1, 1, by norm_num, fun _ => by simp [A, B], fun _ => by simp [A, B],
      fun _ => by simp [A, B]⟩
  obtain ⟨τ, _, c₂, _, hτ, _, _, hc₂, _, _, _, hb₂, _⟩ :=
    H (t := 1) (r := 2) (by norm_num) h1 hseed
  -- some `τ i` is the zero column `1`
  have : ∃ i, τ i = 1 := by
    by_contra hno
    push Not at hno
    have h0 : ∀ i, τ i = 0 := fun i => by
      have := hno i
      rcases Fin.exists_fin_two.mp ⟨τ i, rfl⟩ with h | h <;> simp_all
    exact absurd (hτ ((h0 0).trans (h0 1).symm)) (by decide)
  obtain ⟨i, hi⟩ := this
  have := hb₂ 0 i
  rw [hi] at this
  simp [A, B] at this
  exact hc₂ i this.symm

/-! ## Deliverable 1 — the step in `deleted_block_match`'s verbatim shape -/

/-- **Deliverable 1.**  The `s + 1` case of `deleted_block_match`'s conclusion `(A) ∧ (B)` from

* `hprev`: the `s`-case conclusion in the `(s+1)`-frame — the raw mode-1 tail `(A)` for the
  `(s+1)`-tail, and the columns `0, …, s-1` already matched, avoiding the `(s+1)`-tail `e'`;
* `seed`: one matched triple for column `⟨s, _⟩`, avoiding `e'`, with `c₁ c₂ c₃ = 1`;
* `hK₂ : KRank M₂ 2` (for injectivity of the extended `τ`; at the call site from `hT`, `hsum`). -/
theorem deleted_block_succ {κ₁ κ₂ κ₃ r s : ℕ} (hs : s + 1 ≤ r)
    {ρ : Equiv.Perm (Fin r)} {e' : Fin (r - (s + 1)) → Fin r}
    {M₁ : Matrix (Fin κ₁) (Fin r) ℂ} {M₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {N₂ : Matrix (Fin κ₂) (Fin r) ℂ} {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (hK₂ : KRank M₂ 2)
    («σ̂» : Equiv.Perm (Fin (r - (s + 1)))) (D₁ : Fin (r - (s + 1)) → ℂ)
    (hprev :
      (∀ (j : Fin κ₁) (i : Fin (r - (s + 1))),
        (Kruskal.compCols ρ N₁) j (e' («σ̂» i))
          = (Kruskal.compCols ρ M₁) j (shiftEmb (s + 1) r hs i) * D₁ i) ∧
      ∃ (τ : Fin s → Fin r) (c₁ c₂ c₃ : Fin s → ℂ),
        Function.Injective τ ∧ (∀ (i : Fin s) (j : Fin (r - (s + 1))), τ i ≠ e' j) ∧
        (∀ i, c₁ i ≠ 0) ∧ (∀ i, c₂ i ≠ 0) ∧ (∀ i, c₃ i ≠ 0) ∧
        (∀ i, c₁ i * c₂ i * c₃ i = 1) ∧
        (∀ (j : Fin κ₁) (i : Fin s), (Kruskal.compCols ρ N₁) j (τ i)
          = (Kruskal.compCols ρ M₁) j ⟨i, by omega⟩ * c₁ i) ∧
        (∀ (k : Fin κ₂) (i : Fin s), (Kruskal.compCols ρ N₂) k (τ i)
          = (Kruskal.compCols ρ M₂) k ⟨i, by omega⟩ * c₂ i) ∧
        (∀ (l : Fin κ₃) (i : Fin s), (Kruskal.compCols ρ N₃) l (τ i)
          = (Kruskal.compCols ρ M₃) l ⟨i, by omega⟩ * c₃ i))
    (seed : ∃ (m : Fin r), (∀ j : Fin (r - (s + 1)), m ≠ e' j) ∧
      ∃ (c₁seed c₂seed c₃seed : ℂ), c₁seed * c₂seed * c₃seed = 1 ∧
        (∀ j : Fin κ₁, (Kruskal.compCols ρ N₁) j m = (Kruskal.compCols ρ M₁) j ⟨s, hs⟩ * c₁seed) ∧
        (∀ k : Fin κ₂, (Kruskal.compCols ρ N₂) k m = (Kruskal.compCols ρ M₂) k ⟨s, hs⟩ * c₂seed) ∧
        (∀ l : Fin κ₃, (Kruskal.compCols ρ N₃) l m = (Kruskal.compCols ρ M₃) l ⟨s, hs⟩ * c₃seed)) :
    (∀ (j : Fin κ₁) (i : Fin (r - (s + 1))),
      (Kruskal.compCols ρ N₁) j (e' («σ̂» i))
        = (Kruskal.compCols ρ M₁) j (shiftEmb (s + 1) r hs i) * D₁ i) ∧
    ∃ (τ : Fin (s + 1) → Fin r) (c₁ c₂ c₃ : Fin (s + 1) → ℂ),
      Function.Injective τ ∧ (∀ (i : Fin (s + 1)) (j : Fin (r - (s + 1))), τ i ≠ e' j) ∧
      (∀ i, c₁ i ≠ 0) ∧ (∀ i, c₂ i ≠ 0) ∧ (∀ i, c₃ i ≠ 0) ∧
      (∀ i, c₁ i * c₂ i * c₃ i = 1) ∧
      (∀ (j : Fin κ₁) (i : Fin (s + 1)), (Kruskal.compCols ρ N₁) j (τ i)
        = (Kruskal.compCols ρ M₁) j ⟨i, by omega⟩ * c₁ i) ∧
      (∀ (k : Fin κ₂) (i : Fin (s + 1)), (Kruskal.compCols ρ N₂) k (τ i)
        = (Kruskal.compCols ρ M₂) k ⟨i, by omega⟩ * c₂ i) ∧
      (∀ (l : Fin κ₃) (i : Fin (s + 1)), (Kruskal.compCols ρ N₃) l (τ i)
        = (Kruskal.compCols ρ M₃) l ⟨i, by omega⟩ * c₃ i) :=
  ⟨hprev.1, blockMatch_succ (KRank.compCols ρ.injective hK₂) hs hprev.2 seed⟩

/-! ## The `s → s + 1` bookkeeping across instances -/

/-- **Index bookkeeping across instances** (`s < r` needed: at `s = r` there is no tail column).
The literal `s`-conclusion of `deleted_block_match`, together with the `s`-tail, yields the literal
`(s+1)`-conclusion and `(s+1)`-tail for the restricted tail `e'' i = e' (σ̂ ⟨i + 1⟩)`,
`σ̂'' = 1`, `D''ₐ i = Dₐ ⟨i + 1⟩`.  The seed for column `⟨s⟩` is the old tail clause at index
`0`, since `shiftEmb s r hs ⟨0⟩ = ⟨s⟩`; disjointness of the seed from `e''` is injectivity of
`e' ∘ σ̂`. -/
theorem deleted_block_succ_of_frame {κ₁ κ₂ κ₃ r s : ℕ} (hs : s ≤ r) (hsr : s < r)
    {ρ : Equiv.Perm (Fin r)} {e' : Fin (r - s) → Fin r}
    {M₁ : Matrix (Fin κ₁) (Fin r) ℂ} {M₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {N₂ : Matrix (Fin κ₂) (Fin r) ℂ} {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (hK₂ : KRank M₂ 2) (he' : Function.Injective e')
    («σ̂» : Equiv.Perm (Fin (r - s))) (D₁ D₂ D₃ : Fin (r - s) → ℂ)
    (hprod : ∀ i, D₁ i * D₂ i * D₃ i = 1)
    (htail₂ : ∀ (k : Fin κ₂) (i : Fin (r - s)),
      (Kruskal.compCols ρ N₂) k (e' («σ̂» i)) = (Kruskal.compCols ρ M₂) k (shiftEmb s r hs i) * D₂ i)
    (htail₃ : ∀ (l : Fin κ₃) (i : Fin (r - s)),
      (Kruskal.compCols ρ N₃) l (e' («σ̂» i)) = (Kruskal.compCols ρ M₃) l (shiftEmb s r hs i) * D₃ i)
    (hconc :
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
          = (Kruskal.compCols ρ M₃) l ⟨i, by omega⟩ * c₃ i)) :
    let hs' : s + 1 ≤ r := hsr
    let e'' : Fin (r - (s + 1)) → Fin r := fun i => e' («σ̂» ⟨i + 1, by omega⟩)
    let D₁'' : Fin (r - (s + 1)) → ℂ := fun i => D₁ ⟨i + 1, by omega⟩
    let D₂'' : Fin (r - (s + 1)) → ℂ := fun i => D₂ ⟨i + 1, by omega⟩
    let D₃'' : Fin (r - (s + 1)) → ℂ := fun i => D₃ ⟨i + 1, by omega⟩
    Function.Injective e'' ∧
    (∀ (k : Fin κ₂) (i : Fin (r - (s + 1))),
      (Kruskal.compCols ρ N₂) k (e'' (Equiv.refl _ i))
        = (Kruskal.compCols ρ M₂) k (shiftEmb (s + 1) r hs' i) * D₂'' i) ∧
    (∀ (l : Fin κ₃) (i : Fin (r - (s + 1))),
      (Kruskal.compCols ρ N₃) l (e'' (Equiv.refl _ i))
        = (Kruskal.compCols ρ M₃) l (shiftEmb (s + 1) r hs' i) * D₃'' i) ∧
    (∀ (j : Fin κ₁) (i : Fin (r - (s + 1))),
      (Kruskal.compCols ρ N₁) j (e'' (Equiv.refl _ i))
        = (Kruskal.compCols ρ M₁) j (shiftEmb (s + 1) r hs' i) * D₁'' i) ∧
    ∃ (τ : Fin (s + 1) → Fin r) (c₁ c₂ c₃ : Fin (s + 1) → ℂ),
      Function.Injective τ ∧ (∀ (i : Fin (s + 1)) (j : Fin (r - (s + 1))), τ i ≠ e'' j) ∧
      (∀ i, c₁ i ≠ 0) ∧ (∀ i, c₂ i ≠ 0) ∧ (∀ i, c₃ i ≠ 0) ∧
      (∀ i, c₁ i * c₂ i * c₃ i = 1) ∧
      (∀ (j : Fin κ₁) (i : Fin (s + 1)), (Kruskal.compCols ρ N₁) j (τ i)
        = (Kruskal.compCols ρ M₁) j ⟨i, by omega⟩ * c₁ i) ∧
      (∀ (k : Fin κ₂) (i : Fin (s + 1)), (Kruskal.compCols ρ N₂) k (τ i)
        = (Kruskal.compCols ρ M₂) k ⟨i, by omega⟩ * c₂ i) ∧
      (∀ (l : Fin κ₃) (i : Fin (s + 1)), (Kruskal.compCols ρ N₃) l (τ i)
        = (Kruskal.compCols ρ M₃) l ⟨i, by omega⟩ * c₃ i) := by
  intro hs' e'' D₁'' D₂'' D₃''
  obtain ⟨ht₁, hB⟩ := hconc
  -- `shiftEmb` at `s` vs `s + 1`
  have hsh : ∀ i : Fin (r - (s + 1)),
      shiftEmb s r hs ⟨i + 1, by omega⟩ = shiftEmb (s + 1) r hs' i := by
    intro i; apply Fin.ext; simp only [shiftEmb]; omega
  have hsh0 : shiftEmb s r hs ⟨0, by omega⟩ = ⟨s, hs'⟩ := by
    apply Fin.ext; simp only [shiftEmb]; omega
  have hinj : Function.Injective (fun i => e' («σ̂» i)) := he'.comp «σ̂».injective
  have he'' : Function.Injective e'' := by
    intro a b hab
    have := congrArg Fin.val (hinj hab)
    exact Fin.ext (by simpa using this)
  refine ⟨he'', ?_, ?_, ?_, ?_⟩
  · intro k i
    simp only [Equiv.refl_apply, e'', D₂'', ← hsh i]
    exact htail₂ k _
  · intro l i
    simp only [Equiv.refl_apply, e'', D₃'', ← hsh i]
    exact htail₃ l _
  · intro j i
    simp only [Equiv.refl_apply, e'', D₁'', ← hsh i]
    exact ht₁ j _
  · -- the block of size `s` avoids the smaller tail; the seed is the old tail clause at `0`
    have hprev : BlockMatch s hs e'' (Kruskal.compCols ρ M₁) (Kruskal.compCols ρ M₂)
        (Kruskal.compCols ρ M₃) (Kruskal.compCols ρ N₁) (Kruskal.compCols ρ N₂)
        (Kruskal.compCols ρ N₃) :=
      blockMatch_mono (E := e') (fun j => ⟨_, rfl⟩) hB
    have seed : Seed s hs' e'' (Kruskal.compCols ρ M₁) (Kruskal.compCols ρ M₂)
        (Kruskal.compCols ρ M₃) (Kruskal.compCols ρ N₁) (Kruskal.compCols ρ N₂)
        (Kruskal.compCols ρ N₃) := by
      refine ⟨e' («σ̂» ⟨0, by omega⟩), ?_, D₁ ⟨0, by omega⟩, D₂ ⟨0, by omega⟩, D₃ ⟨0, by omega⟩,
        hprod _, ?_, ?_, ?_⟩
      · intro j hj
        have := congrArg Fin.val (hinj hj)
        simp at this
      · intro j; rw [← hsh0]; exact ht₁ j _
      · intro k; rw [← hsh0]; exact htail₂ k _
      · intro l; rw [← hsh0]; exact htail₃ l _
    exact blockMatch_succ (KRank.compCols ρ.injective hK₂) hs' hprev seed

/-! ## Deliverable 2 — (B) from `s` seeds -/

/-- **Deliverable 2.**  `deleted_block_match`'s conclusion from (A) (passed through: jack's raw
mode-1 tail) and `s` seed triples, one per deleted column `⟨i, _⟩`, each avoiding `e'`, by
iterating `blockMatch_succ`. -/
theorem deleted_block_of_seeds {κ₁ κ₂ κ₃ r s : ℕ} (hs : s ≤ r)
    {ρ : Equiv.Perm (Fin r)} {e' : Fin (r - s) → Fin r}
    {M₁ : Matrix (Fin κ₁) (Fin r) ℂ} {M₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {N₂ : Matrix (Fin κ₂) (Fin r) ℂ} {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (hK₂ : KRank M₂ 2)
    («σ̂» : Equiv.Perm (Fin (r - s))) (D₁ : Fin (r - s) → ℂ)
    (htail₁ : ∀ (j : Fin κ₁) (i : Fin (r - s)),
      (Kruskal.compCols ρ N₁) j (e' («σ̂» i)) = (Kruskal.compCols ρ M₁) j (shiftEmb s r hs i) * D₁ i)
    (seeds : ∀ i : Fin s, ∃ (m : Fin r), (∀ j : Fin (r - s), m ≠ e' j) ∧
      ∃ (c₁ c₂ c₃ : ℂ), c₁ * c₂ * c₃ = 1 ∧
        (∀ j : Fin κ₁, (Kruskal.compCols ρ N₁) j m = (Kruskal.compCols ρ M₁) j ⟨i, by omega⟩ * c₁) ∧
        (∀ k : Fin κ₂, (Kruskal.compCols ρ N₂) k m = (Kruskal.compCols ρ M₂) k ⟨i, by omega⟩ * c₂) ∧
        (∀ l : Fin κ₃, (Kruskal.compCols ρ N₃) l m = (Kruskal.compCols ρ M₃) l ⟨i, by omega⟩ * c₃)) :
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
  ⟨htail₁, blockMatch_of_seeds (KRank.compCols ρ.injective hK₂) hs seeds⟩

/-- **Deliverable 2, call-site form**: `deleted_block_match`'s binders (`hT`, `hsum` supply
`KRank M₂ 2`), plus the two remaining obligations — the raw mode-1 tail `htail₁` (Stage L) and the
`s` seeds.  The other binders of `deleted_block_match` are not needed by this reduction. -/
theorem deleted_block_match_of_seeds {κ₁ κ₂ κ₃ r s a₁ a₂ a₃ : ℕ} (hs : s ≤ r)
    {ρ : Equiv.Perm (Fin r)} {e' : Fin (r - s) → Fin r}
    {M₁ : Matrix (Fin κ₁) (Fin r) ℂ} {M₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {N₂ : Matrix (Fin κ₂) (Fin r) ℂ} {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (hT : IsType M₁ M₂ M₃ a₁ a₂ a₃) (hsum : a₁ + a₂ + a₃ = r - 2)
    («σ̂» : Equiv.Perm (Fin (r - s))) (D₁ : Fin (r - s) → ℂ)
    (htail₁ : ∀ (j : Fin κ₁) (i : Fin (r - s)),
      (Kruskal.compCols ρ N₁) j (e' («σ̂» i)) = (Kruskal.compCols ρ M₁) j (shiftEmb s r hs i) * D₁ i)
    (seeds : ∀ i : Fin s, ∃ (m : Fin r), (∀ j : Fin (r - s), m ≠ e' j) ∧
      ∃ (c₁ c₂ c₃ : ℂ), c₁ * c₂ * c₃ = 1 ∧
        (∀ j : Fin κ₁, (Kruskal.compCols ρ N₁) j m = (Kruskal.compCols ρ M₁) j ⟨i, by omega⟩ * c₁) ∧
        (∀ k : Fin κ₂, (Kruskal.compCols ρ N₂) k m = (Kruskal.compCols ρ M₂) k ⟨i, by omega⟩ * c₂) ∧
        (∀ l : Fin κ₃, (Kruskal.compCols ρ N₃) l m = (Kruskal.compCols ρ M₃) l ⟨i, by omega⟩ * c₃)) :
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
  deleted_block_of_seeds hs (StageE8BlockFromEE.krank_of_le hT.2.1 (by omega)) «σ̂» D₁ htail₁ seeds

/-! ## Seeds need no disjointness clause: it follows from the mode-2 tail -/

/-- A matched column for a first-block index `t < s` automatically avoids the tail `e'`:
otherwise `A₂` would have the two distinct columns `⟨t⟩` and `shiftEmb i` proportional. -/
theorem seed_avoids_tail {κ₂ r s : ℕ} (hs : s ≤ r) {e' : Fin (r - s) → Fin r}
    {A₂ B₂ : Matrix (Fin κ₂) (Fin r) ℂ} (hK₂ : KRank A₂ 2)
    («σ̂» : Equiv.Perm (Fin (r - s))) (D₂ : Fin (r - s) → ℂ)
    (htail₂ : ∀ (k : Fin κ₂) (i : Fin (r - s)), B₂ k (e' («σ̂» i)) = A₂ k (shiftEmb s r hs i) * D₂ i)
    {t : ℕ} (hts : t < s) {p : Fin r} {d₂ : ℂ} (hd₂ : d₂ ≠ 0)
    (hp₂ : ∀ k, B₂ k p = A₂ k ⟨t, by omega⟩ * d₂) : ∀ j, p ≠ e' j := by
  intro j hj
  have hne : (⟨t, by omega⟩ : Fin r) ≠ shiftEmb s r hs («σ̂».symm j) := by
    intro h; have := congrArg Fin.val h; simp only [shiftEmb] at this; omega
  have := StageE8BlockFromEE.scalars_zero_of_krank_two hK₂ hne (a := d₂) (b := D₂ («σ̂».symm j))
    (fun k => by rw [← hp₂ k, ← htail₂ k, Equiv.apply_symm_apply, hj])
  exact hd₂ this.1

/-- **Deliverable 2, final form.**  `deleted_block_match`'s binders (only `hT`, `hsum`, `hD₂`,
`htail₂` are used) plus the two remaining obligations:
* `htail₁` — the raw mode-1 tail (A) (Stage L);
* `seeds` — for each deleted column `⟨i⟩`, `i < s`, *some* column `m` of `compCols ρ N` matching it
  on all three modes with `c₁ c₂ c₃ = 1`.  No disjointness from `e'`, no injectivity: both are
  derived (`seed_avoids_tail`, `blockMatch_succ`). -/
theorem deleted_block_match_of_raw_seeds {κ₁ κ₂ κ₃ r s a₁ a₂ a₃ : ℕ} (hs : s ≤ r)
    {ρ : Equiv.Perm (Fin r)} {e' : Fin (r - s) → Fin r}
    {M₁ : Matrix (Fin κ₁) (Fin r) ℂ} {M₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {N₂ : Matrix (Fin κ₂) (Fin r) ℂ} {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (hT : IsType M₁ M₂ M₃ a₁ a₂ a₃) (hsum : a₁ + a₂ + a₃ = r - 2)
    («σ̂» : Equiv.Perm (Fin (r - s))) (D₁ D₂ : Fin (r - s) → ℂ)
    (htail₂ : ∀ (k : Fin κ₂) (i : Fin (r - s)),
      (Kruskal.compCols ρ N₂) k (e' («σ̂» i)) = (Kruskal.compCols ρ M₂) k (shiftEmb s r hs i) * D₂ i)
    (htail₁ : ∀ (j : Fin κ₁) (i : Fin (r - s)),
      (Kruskal.compCols ρ N₁) j (e' («σ̂» i)) = (Kruskal.compCols ρ M₁) j (shiftEmb s r hs i) * D₁ i)
    (seeds : ∀ i : Fin s, ∃ (m : Fin r) (c₁ c₂ c₃ : ℂ), c₁ * c₂ * c₃ = 1 ∧
        (∀ j : Fin κ₁, (Kruskal.compCols ρ N₁) j m = (Kruskal.compCols ρ M₁) j ⟨i, by omega⟩ * c₁) ∧
        (∀ k : Fin κ₂, (Kruskal.compCols ρ N₂) k m = (Kruskal.compCols ρ M₂) k ⟨i, by omega⟩ * c₂) ∧
        (∀ l : Fin κ₃, (Kruskal.compCols ρ N₃) l m = (Kruskal.compCols ρ M₃) l ⟨i, by omega⟩ * c₃)) :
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
  have hK₂ : KRank M₂ 2 := StageE8BlockFromEE.krank_of_le hT.2.1 (by omega)
  refine deleted_block_match_of_seeds hs hT hsum «σ̂» D₁ htail₁ (fun i => ?_)
  obtain ⟨m, c₁, c₂, c₃, hc, h₁, h₂, h₃⟩ := seeds i
  have hc₂ : c₂ ≠ 0 := by intro h0; rw [h0] at hc; simp at hc
  exact ⟨m, seed_avoids_tail hs (KRank.compCols ρ.injective hK₂) «σ̂» D₂ htail₂ i.isLt hc₂ h₂,
    c₁, c₂, c₃, hc, h₁, h₂, h₃⟩

#print axioms seed_avoids_tail
#print axioms deleted_block_match_of_raw_seeds
#print axioms blockMatch_succ
#print axioms blockMatch_of_seeds
#print axioms deleted_block_succ
#print axioms deleted_block_succ_of_frame
#print axioms deleted_block_of_seeds
#print axioms deleted_block_match_of_seeds
#print axioms not_stepWithoutKRank

end Kruskal.StageE8BlockIter
