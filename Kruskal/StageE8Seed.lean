import Kruskal.StageE8BlockIter
import Kruskal.StageE8Singleton
import Kruskal.StageE8Mode2Raw

/-!
# Stage N (john) — seeds from `ih`

Frame choice.  The singleton frame is the one *already present* in `deleted_block_match`'s data:
the tail column `t₀ = ⟨0⟩` of the given reduction.  `htail₂` at `t₀` says
`(compCols ρ N₂).col (e' (σ̂ t₀)) = D₂ t₀ • (compCols ρ M₂).col (shiftEmb t₀)`, i.e. a mode-2
singleton span match `J = {shiftEmb t₀}` with `σ = swap (shiftEmb t₀) (e' (σ̂ t₀))`.  Feeding this to
Stage J's `StageE8Mode2Raw.essentiallyEqual_of_bridge_hyps` (the mode-2 singleton reduction
`singleton_mode2_reduction`, `ih (r-1)` on the reduced instance of type `(a₁-1, a₂, a₃-1)`, the
transport back through `compCols`/`ρ`, and the kill of the kernel correction on mode 2) gives the
ρ-frame `EssentiallyEqual` at size `r`.  Every deleted column `⟨i⟩` then has its seed, *raw on all
three modes* (no "up to the projection" weakening is needed: Stage J removed it).

* `ee_of_singleton_tail` — one column pair matched on modes 2 and 3 (nonzero scalars) + `ih` ⇒
  `EssentiallyEqual` at size `r`.  Case split: mode 2 if `1 ≤ a₂`, `1 ≤ a₁ + a₃`; mode 3 (by
  `swap23`) if `1 ≤ a₃`, `1 ≤ a₁ + a₂`; otherwise two of the `aᵢ` vanish and Corollary 2 applies.
* `frame_ee_of_gen` — the ρ-frame `EssentiallyEqual` in `deleted_block_match`'s setting (`2 ≤ r`).
* `seed_of_gen` — **Deliverable 1**, one seed for one deleted column `i : Fin s`.
* `deleted_block_of_gen` — **Deliverable 2**: (A) + the seeds ⇒ the conclusion, by
  `deleted_block_match_of_raw_seeds`.
* `mode1_tail_of_gen`, `deleted_block_match_closed` — bonus: (A) is also a consequence, so
  `deleted_block_match`'s full conclusion holds from its own binders, for every `s` (the case
  `r ≤ 1`, where `s = 0`, is the rank-one computation `mode1_tail_small`).

Not imported by `Kruskal.lean`.
-/

noncomputable section

open Matrix BigOperators

namespace Kruskal.StageE8Seed

open Kruskal

/-! ## `EssentiallyEqual` from one matched column pair + `ih` -/

/-- One column pair `p ↦ q` matched on modes 2 and 3 with nonzero scalars, plus the induction
hypothesis, gives `EssentiallyEqual` at size `r`. -/
theorem ee_of_singleton_tail {κ₁ κ₂ κ₃ r a₁ a₂ a₃ : ℕ}
    {A₁ : Matrix (Fin κ₁) (Fin r) ℂ} {A₂ : Matrix (Fin κ₂) (Fin r) ℂ} {A₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {B₁ : Matrix (Fin κ₁) (Fin r) ℂ} {B₂ : Matrix (Fin κ₂) (Fin r) ℂ} {B₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (ih : ∀ r' < r, StageE7.Gen r') (hr : 2 ≤ r)
    (hT : IsType A₁ A₂ A₃ a₁ a₂ a₃) (hsum : a₁ + a₂ + a₃ = r - 2)
    (heq : Kruskal.triple A₁ A₂ A₃ = Kruskal.triple B₁ B₂ B₃)
    (p q : Fin r) (d₂ d₃ : ℂ) (hd₂ : d₂ ≠ 0) (hd₃ : d₃ ≠ 0)
    (h₂ : ∀ k, B₂ k q = A₂ k p * d₂) (h₃ : ∀ l, B₃ l q = A₃ l p * d₃) :
    EssentiallyEqual A₁ A₂ A₃ B₁ B₂ B₃ := by
  have hσ : (Equiv.swap p q) p = q := Equiv.swap_apply_left p q
  by_cases c2 : 1 ≤ a₂ ∧ 1 ≤ a₁ + a₃
  · have hsp := StageE8Singleton.span_singleton_of_smul hd₂ h₂
    exact StageE8Mode2Raw.essentiallyEqual_of_bridge_hyps ih hT hsum.le c2.1 heq p
      (Equiv.swap p q) (by omega) (by rw [hσ]; exact hsp)
  by_cases c3 : 1 ≤ a₃ ∧ 1 ≤ a₁ + a₂
  · have hsp := StageE8Singleton.span_singleton_of_smul hd₃ h₃
    exact StageENormalize.EssentiallyEqual.swap23
      (StageE8Mode2Raw.essentiallyEqual_of_bridge_hyps ih (StageE7.IsType.swap23 hT) (by omega)
        c3.1 (StageENormalize.triple_swap23 heq) p (Equiv.swap p q) (by omega)
        (by rw [hσ]; exact hsp))
  -- two of the `aᵢ` vanish: Corollary 2
  have h2z : (a₁ = 0 ∧ a₂ = 0) ∨ (a₁ = 0 ∧ a₃ = 0) ∨ (a₂ = 0 ∧ a₃ = 0) := by omega
  rcases h2z with ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h2, h3⟩
  · exact corollary2_proof hr _ _ _ _ _ _
      (StageENormalize.IsType.mono hT (by omega) (by omega) (by omega)) heq
  · exact StageENormalize.EssentiallyEqual.swap23 (corollary2_proof hr _ _ _ _ _ _
      (StageENormalize.IsType.mono (StageE7.IsType.swap23 hT) (by omega) (by omega) (by omega))
      (StageENormalize.triple_swap23 heq))
  · exact StageENormalize.EssentiallyEqual.swap13 (corollary2_proof hr _ _ _ _ _ _
      (StageENormalize.IsType.mono (StageE7.IsType.swap13 hT) (by omega) (by omega) (by omega))
      (StageENormalize.triple_swap13 heq))

/-! ## The ρ-frame `EssentiallyEqual` in `deleted_block_match`'s setting -/

/-- The frame: tail column `t₀ = ⟨0⟩`, matched on modes 2 and 3 by `htail₂`, `htail₃`. -/
theorem frame_ee_of_gen {κ₁ κ₂ κ₃ r s a₁ a₂ a₃ : ℕ} (hs : s ≤ r)
    {ρ : Equiv.Perm (Fin r)} {e' : Fin (r - s) → Fin r}
    {M₁ : Matrix (Fin κ₁) (Fin r) ℂ} {M₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {N₂ : Matrix (Fin κ₂) (Fin r) ℂ} {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (hT : IsType M₁ M₂ M₃ a₁ a₂ a₃) (hsum : a₁ + a₂ + a₃ = r - 2)
    (heq : Kruskal.triple M₁ M₂ M₃ = Kruskal.triple N₁ N₂ N₃)
    (ih : ∀ r' < r, StageE7.Gen r') (hs23 : s ≤ a₂ + a₃) (hr : 2 ≤ r)
    («σ̂» : Equiv.Perm (Fin (r - s))) (D₂ D₃ : Fin (r - s) → ℂ)
    (hD₂ : ∀ i, D₂ i ≠ 0) (hD₃ : ∀ i, D₃ i ≠ 0)
    (htail₂ : ∀ (k : Fin κ₂) (i : Fin (r - s)),
      (Kruskal.compCols ρ N₂) k (e' («σ̂» i)) = (Kruskal.compCols ρ M₂) k (shiftEmb s r hs i) * D₂ i)
    (htail₃ : ∀ (l : Fin κ₃) (i : Fin (r - s)),
      (Kruskal.compCols ρ N₃) l (e' («σ̂» i)) = (Kruskal.compCols ρ M₃) l (shiftEmb s r hs i) * D₃ i) :
    EssentiallyEqual (Kruskal.compCols ρ M₁) (Kruskal.compCols ρ M₂) (Kruskal.compCols ρ M₃)
      (Kruskal.compCols ρ N₁) (Kruskal.compCols ρ N₂) (Kruskal.compCols ρ N₃) := by
  have t₀ : Fin (r - s) := ⟨0, by omega⟩
  exact ee_of_singleton_tail ih hr (IsType.compCols ρ.injective hT) hsum
    (StageE2.triple_compCols_perm ρ heq) (shiftEmb s r hs t₀) (e' («σ̂» t₀)) (D₂ t₀) (D₃ t₀)
    (hD₂ t₀) (hD₃ t₀) (fun k => htail₂ k t₀) (fun l => htail₃ l t₀)

/-! ## Deliverable 1 — one seed for one deleted column -/

/-- **Deliverable 1.**  In `deleted_block_match`'s setting, the deleted column `⟨i⟩` (`i : Fin s`)
of `compCols ρ M` has a matched column `m` of `compCols ρ N` on all three modes (raw), with
`c₁ c₂ c₃ = 1`.  Frame: the tail column `⟨0⟩` of the given reduction (no extra frame data). -/
theorem seed_of_gen {κ₁ κ₂ κ₃ r s a₁ a₂ a₃ : ℕ} (hs : s ≤ r)
    {ρ : Equiv.Perm (Fin r)} {P₁ : Matrix (Fin κ₁) (Fin κ₁) ℂ} {e' : Fin (r - s) → Fin r}
    {M₁ : Matrix (Fin κ₁) (Fin r) ℂ} {M₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {N₂ : Matrix (Fin κ₂) (Fin r) ℂ} {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (hT : IsType M₁ M₂ M₃ a₁ a₂ a₃) (hsum : a₁ + a₂ + a₃ = r - 2)
    (heq : Kruskal.triple M₁ M₂ M₃ = Kruskal.triple N₁ N₂ N₃)
    (ih : ∀ r' < r, StageE7.Gen r') (hs23 : s ≤ a₂ + a₃) (_he' : Function.Injective e')
    (_hker : ∀ v : Fin κ₁ → ℂ, P₁ *ᵥ v = 0 ↔ v ∈ Submodule.span ℂ
      ((Kruskal.compCols ρ M₁).col '' (StageE2.firstBlock s r : Set (Fin r))))
    (_hNY : ∀ i : Fin r, (∀ j : Fin (r - s), e' j ≠ i) →
      (Kruskal.mulRow P₁ (Kruskal.compCols ρ N₁)).col i = 0)
    («σ̂» : Equiv.Perm (Fin (r - s))) (D₁ D₂ D₃ : Fin (r - s) → ℂ)
    (hD₁ : ∀ i, D₁ i ≠ 0) (hD₂ : ∀ i, D₂ i ≠ 0) (hD₃ : ∀ i, D₃ i ≠ 0)
    (hprod : ∀ i, D₁ i * D₂ i * D₃ i = 1)
    (htail₂ : ∀ (k : Fin κ₂) (i : Fin (r - s)),
      (Kruskal.compCols ρ N₂) k (e' («σ̂» i)) = (Kruskal.compCols ρ M₂) k (shiftEmb s r hs i) * D₂ i)
    (htail₃ : ∀ (l : Fin κ₃) (i : Fin (r - s)),
      (Kruskal.compCols ρ N₃) l (e' («σ̂» i)) = (Kruskal.compCols ρ M₃) l (shiftEmb s r hs i) * D₃ i)
    (i : Fin s) :
    ∃ (m : Fin r) (c₁ c₂ c₃ : ℂ), c₁ * c₂ * c₃ = 1 ∧
      (∀ j : Fin κ₁, (Kruskal.compCols ρ N₁) j m = (Kruskal.compCols ρ M₁) j ⟨i, by omega⟩ * c₁) ∧
      (∀ k : Fin κ₂, (Kruskal.compCols ρ N₂) k m = (Kruskal.compCols ρ M₂) k ⟨i, by omega⟩ * c₂) ∧
      (∀ l : Fin κ₃, (Kruskal.compCols ρ N₃) l m = (Kruskal.compCols ρ M₃) l ⟨i, by omega⟩ * c₃) := by
  have hr : 2 ≤ r := by have := i.isLt; omega
  have hEE := frame_ee_of_gen hs hT hsum heq ih hs23 hr «σ̂» D₂ D₃ hD₂ hD₃ htail₂ htail₃
  obtain ⟨-, τ, c₁, c₂, c₃, -, -, -, -, -, hcp, h₁, h₂, h₃⟩ :=
    StageE8BlockFromEE.deleted_block_of_frame_ee' hs hT hsum «σ̂» D₁ D₂ D₃ hD₁ hD₂ hD₃ hprod
      htail₂ htail₃ hEE
  exact ⟨τ i, c₁ i, c₂ i, c₃ i, hcp i, fun j => h₁ j i, fun k => h₂ k i, fun l => h₃ l i⟩

/-! ## Deliverable 2 — (A) + the seeds ⇒ the conclusion -/

/-- **Deliverable 2.**  `deleted_block_match`'s conclusion from (A) (`htail₁`) and the seeds of
Deliverable 1, by one application of `deleted_block_match_of_raw_seeds`. -/
theorem deleted_block_of_gen {κ₁ κ₂ κ₃ r s a₁ a₂ a₃ : ℕ} (hs : s ≤ r)
    {ρ : Equiv.Perm (Fin r)} {P₁ : Matrix (Fin κ₁) (Fin κ₁) ℂ} {e' : Fin (r - s) → Fin r}
    {M₁ : Matrix (Fin κ₁) (Fin r) ℂ} {M₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {N₂ : Matrix (Fin κ₂) (Fin r) ℂ} {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (hT : IsType M₁ M₂ M₃ a₁ a₂ a₃) (hsum : a₁ + a₂ + a₃ = r - 2)
    (heq : Kruskal.triple M₁ M₂ M₃ = Kruskal.triple N₁ N₂ N₃)
    (ih : ∀ r' < r, StageE7.Gen r') (hs23 : s ≤ a₂ + a₃) (he' : Function.Injective e')
    (hker : ∀ v : Fin κ₁ → ℂ, P₁ *ᵥ v = 0 ↔ v ∈ Submodule.span ℂ
      ((Kruskal.compCols ρ M₁).col '' (StageE2.firstBlock s r : Set (Fin r))))
    (hNY : ∀ i : Fin r, (∀ j : Fin (r - s), e' j ≠ i) →
      (Kruskal.mulRow P₁ (Kruskal.compCols ρ N₁)).col i = 0)
    («σ̂» : Equiv.Perm (Fin (r - s))) (D₁ D₂ D₃ : Fin (r - s) → ℂ)
    (hD₁ : ∀ i, D₁ i ≠ 0) (hD₂ : ∀ i, D₂ i ≠ 0) (hD₃ : ∀ i, D₃ i ≠ 0)
    (hprod : ∀ i, D₁ i * D₂ i * D₃ i = 1)
    (htail₂ : ∀ (k : Fin κ₂) (i : Fin (r - s)),
      (Kruskal.compCols ρ N₂) k (e' («σ̂» i)) = (Kruskal.compCols ρ M₂) k (shiftEmb s r hs i) * D₂ i)
    (htail₃ : ∀ (l : Fin κ₃) (i : Fin (r - s)),
      (Kruskal.compCols ρ N₃) l (e' («σ̂» i)) = (Kruskal.compCols ρ M₃) l (shiftEmb s r hs i) * D₃ i)
    (htail₁ : ∀ (j : Fin κ₁) (i : Fin (r - s)),
      (Kruskal.compCols ρ N₁) j (e' («σ̂» i)) = (Kruskal.compCols ρ M₁) j (shiftEmb s r hs i) * D₁ i) :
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
  StageE8BlockIter.deleted_block_match_of_raw_seeds hs hT hsum «σ̂» D₁ D₂ htail₂ htail₁
    (seed_of_gen hs hT hsum heq ih hs23 he' hker hNY «σ̂» D₁ D₂ D₃ hD₁ hD₂ hD₃ hprod htail₂ htail₃)

/-! ## Bonus — (A) too: `deleted_block_match` closed -/

/-- (A) when `r ≤ 1` (then `s = 0`): the rank-one computation. -/
theorem mode1_tail_small {κ₁ κ₂ κ₃ r s a₁ a₂ a₃ : ℕ} (hs : s ≤ r)
    {ρ : Equiv.Perm (Fin r)} {e' : Fin (r - s) → Fin r}
    {M₁ : Matrix (Fin κ₁) (Fin r) ℂ} {M₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {N₂ : Matrix (Fin κ₂) (Fin r) ℂ} {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (hT : IsType M₁ M₂ M₃ a₁ a₂ a₃) (hsum : a₁ + a₂ + a₃ = r - 2)
    (heq : Kruskal.triple M₁ M₂ M₃ = Kruskal.triple N₁ N₂ N₃) (hr : r ≤ 1)
    («σ̂» : Equiv.Perm (Fin (r - s))) (D₁ D₂ D₃ : Fin (r - s) → ℂ)
    (hprod : ∀ i, D₁ i * D₂ i * D₃ i = 1)
    (htail₂ : ∀ (k : Fin κ₂) (i : Fin (r - s)),
      (Kruskal.compCols ρ N₂) k (e' («σ̂» i)) = (Kruskal.compCols ρ M₂) k (shiftEmb s r hs i) * D₂ i)
    (htail₃ : ∀ (l : Fin κ₃) (i : Fin (r - s)),
      (Kruskal.compCols ρ N₃) l (e' («σ̂» i)) = (Kruskal.compCols ρ M₃) l (shiftEmb s r hs i) * D₃ i) :
    ∀ (j : Fin κ₁) (i : Fin (r - s)),
      (Kruskal.compCols ρ N₁) j (e' («σ̂» i)) = (Kruskal.compCols ρ M₁) j (shiftEmb s r hs i) * D₁ i := by
  intro j i
  obtain ⟨y, hy⟩ : ∃ y, shiftEmb s r hs i = y := ⟨_, rfl⟩
  have hxy : e' («σ̂» i) = y := Fin.ext (by have := (e' («σ̂» i)).isLt; have := y.isLt; omega)
  have hall : ∀ z : Fin r, z = y := fun z => Fin.ext (by have := z.isLt; have := y.isLt; omega)
  have hr1 : 1 ≤ r - a₂ := by have := y.isLt; omega
  have hr3 : 1 ≤ r - a₃ := by have := y.isLt; omega
  have hK₂ : KRank (Kruskal.compCols ρ M₂) 1 :=
    KRank.compCols ρ.injective (KRank.mono hT.2.1 hr1 (Nat.sub_le r a₂))
  have hK₃ : KRank (Kruskal.compCols ρ M₃) 1 :=
    KRank.compCols ρ.injective (KRank.mono hT.2.2 hr3 (Nat.sub_le r a₃))
  obtain ⟨k₀, hk₀⟩ := StageE8Pin.exists_entry_ne_zero (StageE8Pin.col_ne_zero_of_krank_one hK₂ y)
  obtain ⟨l₀, hl₀⟩ := StageE8Pin.exists_entry_ne_zero (StageE8Pin.col_ne_zero_of_krank_one hK₃ y)
  have heq' := congrFun (congrFun (congrFun (StageE2.triple_compCols_perm ρ heq) j) k₀) l₀
  simp only [triple_apply] at heq'
  rw [Finset.sum_eq_single y (fun z _ hz => absurd (hall z) hz) (by simp),
    Finset.sum_eq_single y (fun z _ hz => absurd (hall z) hz) (by simp)] at heq'
  have h2 := htail₂ k₀ i
  have h3 := htail₃ l₀ i
  rw [hxy, hy] at h2 h3
  rw [hxy, hy]
  rw [h2, h3] at heq'
  have hab : (Kruskal.compCols ρ M₂) k₀ y * (Kruskal.compCols ρ M₃) l₀ y ≠ 0 := mul_ne_zero hk₀ hl₀
  have hA : (Kruskal.compCols ρ M₁) j y = (Kruskal.compCols ρ N₁) j y * D₂ i * D₃ i := by
    have key : ((Kruskal.compCols ρ M₁) j y - (Kruskal.compCols ρ N₁) j y * D₂ i * D₃ i) *
        ((Kruskal.compCols ρ M₂) k₀ y * (Kruskal.compCols ρ M₃) l₀ y) = 0 := by
      linear_combination heq'
    exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_right hab)
  linear_combination (-((Kruskal.compCols ρ N₁) j y)) * hprod i - D₁ i * hA

/-- (A), the raw mode-1 tail, in `deleted_block_match`'s setting. -/
theorem mode1_tail_of_gen {κ₁ κ₂ κ₃ r s a₁ a₂ a₃ : ℕ} (hs : s ≤ r)
    {ρ : Equiv.Perm (Fin r)} {e' : Fin (r - s) → Fin r}
    {M₁ : Matrix (Fin κ₁) (Fin r) ℂ} {M₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {N₂ : Matrix (Fin κ₂) (Fin r) ℂ} {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (hT : IsType M₁ M₂ M₃ a₁ a₂ a₃) (hsum : a₁ + a₂ + a₃ = r - 2)
    (heq : Kruskal.triple M₁ M₂ M₃ = Kruskal.triple N₁ N₂ N₃)
    (ih : ∀ r' < r, StageE7.Gen r') (hs23 : s ≤ a₂ + a₃)
    («σ̂» : Equiv.Perm (Fin (r - s))) (D₁ D₂ D₃ : Fin (r - s) → ℂ)
    (hD₁ : ∀ i, D₁ i ≠ 0) (hD₂ : ∀ i, D₂ i ≠ 0) (hD₃ : ∀ i, D₃ i ≠ 0)
    (hprod : ∀ i, D₁ i * D₂ i * D₃ i = 1)
    (htail₂ : ∀ (k : Fin κ₂) (i : Fin (r - s)),
      (Kruskal.compCols ρ N₂) k (e' («σ̂» i)) = (Kruskal.compCols ρ M₂) k (shiftEmb s r hs i) * D₂ i)
    (htail₃ : ∀ (l : Fin κ₃) (i : Fin (r - s)),
      (Kruskal.compCols ρ N₃) l (e' («σ̂» i)) = (Kruskal.compCols ρ M₃) l (shiftEmb s r hs i) * D₃ i) :
    ∀ (j : Fin κ₁) (i : Fin (r - s)),
      (Kruskal.compCols ρ N₁) j (e' («σ̂» i)) = (Kruskal.compCols ρ M₁) j (shiftEmb s r hs i) * D₁ i := by
  by_cases hr : 2 ≤ r
  · exact (StageE8BlockFromEE.deleted_block_of_frame_ee' hs hT hsum «σ̂» D₁ D₂ D₃ hD₁ hD₂ hD₃ hprod
      htail₂ htail₃ (frame_ee_of_gen hs hT hsum heq ih hs23 hr «σ̂» D₂ D₃ hD₂ hD₃ htail₂ htail₃)).1
  · exact mode1_tail_small hs hT hsum heq (by omega) «σ̂» D₁ D₂ D₃ hprod htail₂ htail₃

/-- **`deleted_block_match`, closed** — `StageE8LiftAssemble.deleted_block_match`'s exact binder
block and conclusion, for every `s`, with no holes. -/
theorem deleted_block_match_closed {κ₁ κ₂ κ₃ r s a₁ a₂ a₃ : ℕ} (hs : s ≤ r)
    {ρ : Equiv.Perm (Fin r)} {P₁ : Matrix (Fin κ₁) (Fin κ₁) ℂ} {e' : Fin (r - s) → Fin r}
    {M₁ : Matrix (Fin κ₁) (Fin r) ℂ} {M₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {N₂ : Matrix (Fin κ₂) (Fin r) ℂ} {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (hT : IsType M₁ M₂ M₃ a₁ a₂ a₃) (hsum : a₁ + a₂ + a₃ = r - 2)
    (heq : Kruskal.triple M₁ M₂ M₃ = Kruskal.triple N₁ N₂ N₃)
    (ih : ∀ r' < r, StageE7.Gen r') (hs23 : s ≤ a₂ + a₃) (he' : Function.Injective e')
    (hker : ∀ v : Fin κ₁ → ℂ, P₁ *ᵥ v = 0 ↔ v ∈ Submodule.span ℂ
      ((Kruskal.compCols ρ M₁).col '' (StageE2.firstBlock s r : Set (Fin r))))
    (hNY : ∀ i : Fin r, (∀ j : Fin (r - s), e' j ≠ i) →
      (Kruskal.mulRow P₁ (Kruskal.compCols ρ N₁)).col i = 0)
    («σ̂» : Equiv.Perm (Fin (r - s))) (D₁ D₂ D₃ : Fin (r - s) → ℂ)
    (hD₁ : ∀ i, D₁ i ≠ 0) (hD₂ : ∀ i, D₂ i ≠ 0) (hD₃ : ∀ i, D₃ i ≠ 0)
    (hprod : ∀ i, D₁ i * D₂ i * D₃ i = 1)
    (htail₂ : ∀ (k : Fin κ₂) (i : Fin (r - s)),
      (Kruskal.compCols ρ N₂) k (e' («σ̂» i)) = (Kruskal.compCols ρ M₂) k (shiftEmb s r hs i) * D₂ i)
    (htail₃ : ∀ (l : Fin κ₃) (i : Fin (r - s)),
      (Kruskal.compCols ρ N₃) l (e' («σ̂» i)) = (Kruskal.compCols ρ M₃) l (shiftEmb s r hs i) * D₃ i) :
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
  deleted_block_of_gen hs hT hsum heq ih hs23 he' hker hNY «σ̂» D₁ D₂ D₃ hD₁ hD₂ hD₃ hprod
    htail₂ htail₃
    (mode1_tail_of_gen hs hT hsum heq ih hs23 «σ̂» D₁ D₂ D₃ hD₁ hD₂ hD₃ hprod htail₂ htail₃)

#print axioms ee_of_singleton_tail
#print axioms frame_ee_of_gen
#print axioms seed_of_gen
#print axioms deleted_block_of_gen
#print axioms mode1_tail_small
#print axioms mode1_tail_of_gen
#print axioms deleted_block_match_closed

end Kruskal.StageE8Seed
