import Kruskal.KRankTransfer
import Kruskal.Relabel

/-!
# Stage E4 — deleting the kernel columns from a triple product

Rhodes (Theorem 3 induction): "since the first `s` columns of `ΠM₁` and `ΠN₁` are zero, these
triple products can be expressed as triple products of matrices with only `r − s` columns."

On the `N` side the zero columns sit at different indices, so the two sides are trimmed with
different injective column maps `e`, `e'` (`triple_compCols_congr`).
-/

noncomputable section

open Matrix BigOperators

namespace Kruskal.StageE4

open Kruskal

/-! ## Deliverable 1 — reindexing a sum -/

theorem sum_eq_sum_image {m r : ℕ} (e : Fin m → Fin r) (he : Function.Injective e)
    (f : Fin r → ℂ) :
    ∑ i : Fin m, f (e i) = ∑ x ∈ Finset.univ.filter (fun x : Fin r => x ∈ Set.range e), f x := by
  classical
  have hset : Finset.univ.filter (fun x : Fin r => x ∈ Set.range e) = Finset.univ.image e := by
    ext x
    simp [Set.mem_range]
  rw [hset, Finset.sum_image (fun a _ b _ h => he h)]

/-! ## Deliverable 2 — the two-map trimming lemma -/

/-- One side: if `X₁` vanishes off `range e`, the trimmed sum equals the full triple entry. -/
theorem sum_compCols_eq_triple {κ₁ κ₂ κ₃ r m : ℕ} (e : Fin m → Fin r)
    (he : Function.Injective e)
    {X₁ : Matrix (Fin κ₁) (Fin r) ℂ} {X₂ : Matrix (Fin κ₂) (Fin r) ℂ}
    {X₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (hNX : ∀ i : Fin r, (∀ j : Fin m, e j ≠ i) → X₁.col i = 0)
    (j : Fin κ₁) (k : Fin κ₂) (l : Fin κ₃) :
    Kruskal.triple (Kruskal.compCols e X₁) (Kruskal.compCols e X₂) (Kruskal.compCols e X₃) j k l
      = Kruskal.triple X₁ X₂ X₃ j k l := by
  classical
  have hre := sum_eq_sum_image e he (fun x : Fin r => X₁ j x * X₂ k x * X₃ l x)
  refine hre.trans ?_
  show _ = ∑ x : Fin r, X₁ j x * X₂ k x * X₃ l x
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro x _ hx
  have hne : ∀ i : Fin m, e i ≠ x := by
    intro i hi
    exact hx (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨i, hi⟩⟩)
  have h0 : X₁ j x = 0 := by
    have := congrFun (hNX x hne) j
    simpa [Matrix.col_apply] using this
  simp [h0]

theorem triple_compCols_congr {κ₁ κ₂ κ₃ r m : ℕ} (e e' : Fin m → Fin r)
    (he : Function.Injective e) (he' : Function.Injective e')
    {X₁ : Matrix (Fin κ₁) (Fin r) ℂ} {X₂ : Matrix (Fin κ₂) (Fin r) ℂ} {X₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {Y₁ : Matrix (Fin κ₁) (Fin r) ℂ} {Y₂ : Matrix (Fin κ₂) (Fin r) ℂ} {Y₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (hNX : ∀ i : Fin r, (∀ j : Fin m, e j ≠ i) → X₁.col i = 0)
    (hNY : ∀ i : Fin r, (∀ j : Fin m, e' j ≠ i) → Y₁.col i = 0)
    (heq : Kruskal.triple X₁ X₂ X₃ = Kruskal.triple Y₁ Y₂ Y₃) :
    Kruskal.triple (Kruskal.compCols e X₁) (Kruskal.compCols e X₂) (Kruskal.compCols e X₃)
      = Kruskal.triple (Kruskal.compCols e' Y₁) (Kruskal.compCols e' Y₂) (Kruskal.compCols e' Y₃) := by
  funext j k l
  rw [sum_compCols_eq_triple e he hNX, sum_compCols_eq_triple e' he' hNY, heq]

/-! ## Deliverable 3 — K-rank through a column map, weakly monotone -/

theorem KRank.compCols_of_le {κ r m : ℕ} {e : Fin m → Fin r} (he : Function.Injective e)
    {M : Matrix (Fin κ) (Fin r) ℂ} {k k' : ℕ} (hM : KRank M k) (hk' : k' ≤ k) (hk : k ≤ r) :
    KRank (compCols e M) k' :=
  Kruskal.KRank.compCols he (Kruskal.KRank.mono hM hk' hk)

theorem KRank.deleteFirstCols_max {κ r s a : ℕ} (hs : s ≤ r) {M : Matrix (Fin κ) (Fin r) ℂ}
    (hM : KRank M (r - a)) :
    KRank (Kruskal.deleteFirstCols s hs M) (r - s - max 0 (a - s)) :=
  KRank.compCols_of_le (shiftEmb_injective s r hs) hM
    (by rw [Nat.zero_max]; omega) (Nat.sub_le r a)

/-! ## Deliverable 4 — the sum bound for the smaller type -/

theorem sum_bound {r s a₁ a₂ a₃ : ℕ} (hsum : a₁ + a₂ + a₃ ≤ r - 2) (hs : s ≤ a₂ + a₃) :
    a₁ + max 0 (a₂ - s) + max 0 (a₃ - s) ≤ r - s - 2 := by
  rw [Nat.zero_max, Nat.zero_max]
  omega

/-! ## Deliverable 5 — the smaller instance, packaged -/

theorem smaller_instance {κ₁ κ₂ κ₃ r s a₁ a₂ a₃ : ℕ} (hs : s ≤ r)
    {P₁ : Matrix (Fin κ₁) (Fin κ₁) ℂ}
    {M₁ : Matrix (Fin κ₁) (Fin r) ℂ} {M₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {N₂ : Matrix (Fin κ₂) (Fin r) ℂ} {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (hker : ∀ v : Fin κ₁ → ℂ, P₁ *ᵥ v = 0 ↔
      v ∈ Submodule.span ℂ (M₁.col '' (StageE2.firstBlock s r : Set (Fin r))))
    (hT : IsType M₁ M₂ M₃ a₁ a₂ a₃) (hs1 : s ≤ a₁) (hsr : s + a₁ ≤ r)
    (heq : Kruskal.triple M₁ M₂ M₃ = Kruskal.triple N₁ N₂ N₃)
    (hsum : a₁ + a₂ + a₃ ≤ r - 2) (hs23 : s ≤ a₂ + a₃)
    (e' : Fin (r - s) → Fin r) (he' : Function.Injective e')
    (hNY : ∀ i : Fin r, (∀ j : Fin (r - s), e' j ≠ i) →
      (Kruskal.mulRow P₁ N₁).col i = 0) :
    IsType (Kruskal.deleteFirstCols s hs (Kruskal.mulRow P₁ M₁))
           (Kruskal.deleteFirstCols s hs M₂) (Kruskal.deleteFirstCols s hs M₃)
           a₁ (max 0 (a₂ - s)) (max 0 (a₃ - s))
    ∧ Kruskal.triple (Kruskal.deleteFirstCols s hs (Kruskal.mulRow P₁ M₁))
        (Kruskal.deleteFirstCols s hs M₂) (Kruskal.deleteFirstCols s hs M₃)
      = Kruskal.triple (Kruskal.compCols e' (Kruskal.mulRow P₁ N₁))
        (Kruskal.compCols e' N₂) (Kruskal.compCols e' N₃)
    ∧ a₁ + max 0 (a₂ - s) + max 0 (a₃ - s) ≤ (r - s) - 2 := by
  refine ⟨⟨?_, KRank.deleteFirstCols_max hs hT.2.1, KRank.deleteFirstCols_max hs hT.2.2⟩,
    ?_, sum_bound hsum hs23⟩
  · have h := StageE3.KRank.deleteFirstCols_mulRow_ker_firstBlock hs P₁ M₁ hker hT.1
      (by omega) (Nat.sub_le r a₁)
    rw [show (r - a₁) - s = r - s - a₁ by omega] at h
    exact h
  · have hNX : ∀ i : Fin r, (∀ j : Fin (r - s), shiftEmb s r hs j ≠ i) →
        (Kruskal.mulRow P₁ M₁).col i = 0 := by
      intro i hi
      refine StageE1.col_eq_zero_of_mem_span_ker P₁ M₁ _ hker (StageE2.mem_firstBlock.2 ?_)
      by_contra hlt
      exact hi ⟨(i : ℕ) - s, by omega⟩ (Fin.ext (by simp [shiftEmb]; omega))
    exact triple_compCols_congr (shiftEmb s r hs) e' (shiftEmb_injective s r hs) he'
      hNX hNY (StageE1.triple_mulRow_congr heq)

end Kruskal.StageE4
