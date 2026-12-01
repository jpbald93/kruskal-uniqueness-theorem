import Kruskal.StageE8CruxCore
import Kruskal.StageE8AllButOne
import Kruskal.StageE8LiftBlocks

/-!
# Stage I — the raw-frame all-but-one correspondence

`StageE8AllButOne.all_but_one_match` (rotated frame: `compCols ρ`, `mulRow P₂`, `e'`, `shiftEmb`)
transported back to the raw matrices: one permutation `π` of `Fin r`, one missing index `j₀`,
scalars `d₁ d₂ d₃`.

Corrections to the brief (see `REPORT_STAGE_I_JACK.md`):
* Modes 1 and 3 land in the raw frame exactly as asked.
* Mode 2 does **not** land in the plain raw form: the data only controls `P₂ * N₂` versus
  `P₂ * M₂`, and `ker P₂ = span {M₂.col j₀}`. What is proved is the raw-frame statement up to
  the kernel correction: `N₂ k (π i) = M₂ k i * d₂ i + c i * M₂ k j₀` (and the projected form
  `(P₂ * N₂) k (π i) = (P₂ * M₂) k i * d₂ i`).
* `hsum : _ ≤ r - 2` is accepted (padded up to `=` by raising `a₁`).

Not imported by `Kruskal.lean`.
-/

noncomputable section

open Matrix BigOperators

namespace Kruskal.StageE8Bridge

open Kruskal

/-! ## Deliverable 1 -/

/-- `IsType … a₁ a₂ a₃` gives `KRank M₁ 1` as soon as a single column exists. -/
theorem krank_one_of_isType {κ₁ κ₂ κ₃ r a₁ a₂ a₃ : ℕ} {M₁ : Matrix (Fin κ₁) (Fin r) ℂ}
    {M₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (hT : IsType M₁ M₂ M₃ a₁ a₂ a₃) (h : 1 ≤ r - a₁) : KRank M₁ 1 :=
  KRank.mono hT.1 h (Nat.sub_le r a₁)

/-- The lift's normalisation gives `1 < r`. -/
theorem one_lt_r {r a₁ a₂ a₃ : ℕ} (hsum : a₁ + a₂ + a₃ = r - 2) (h2 : 1 ≤ a₂) : 1 < r := by
  omega

/-! ## Helpers -/

/-- An injection `Fin (r-1) → Fin r` misses a point. -/
theorem exists_not_mem_range {r : ℕ} (hr : 1 ≤ r) {e : Fin (r - 1) → Fin r}
    (_he : Function.Injective e) : ∃ t : Fin r, ∀ i, e i ≠ t := by
  by_contra h
  simp only [not_exists, not_forall, not_not] at h
  have hs : Function.Surjective e := fun t => by
    obtain ⟨i, hi⟩ := h t
    exact ⟨i, hi⟩
  have := Fintype.card_le_of_surjective e hs
  simp only [Fintype.card_fin] at this
  omega

/-- Extend scalars on the tail `Fin (r-1)` to `Fin r` (value `1` at the rotated index `0`). -/
def extD {r : ℕ} (D : Fin (r - 1) → ℂ) (m : Fin r) : ℂ :=
  if h : (m : ℕ) = 0 then 1 else D ⟨(m : ℕ) - 1, by omega⟩

theorem extD_ne_zero {r : ℕ} {D : Fin (r - 1) → ℂ} (hD : ∀ i, D i ≠ 0) (m : Fin r) :
    extD D m ≠ 0 := by
  unfold extD
  split_ifs
  · exact one_ne_zero
  · exact hD _

theorem extD_prod {r : ℕ} {D₁ D₂ D₃ : Fin (r - 1) → ℂ} (hp : ∀ i, D₁ i * D₂ i * D₃ i = 1)
    (m : Fin r) : extD D₁ m * extD D₂ m * extD D₃ m = 1 := by
  unfold extD
  split_ifs
  · ring
  · exact hp _

theorem extD_shiftEmb {r : ℕ} (hr : 1 ≤ r) (D : Fin (r - 1) → ℂ) (i : Fin (r - 1)) :
    extD D (shiftEmb 1 r hr i) = D i := by
  unfold extD
  have hn : ((shiftEmb 1 r hr i : Fin r) : ℕ) ≠ 0 := by simp only [shiftEmb]; omega
  rw [dif_neg hn]
  congr 1
  apply Fin.ext
  simp only [shiftEmb]
  omega

/-- Transport a tail correspondence in the rotated frame to the raw frame. -/
theorem transport {κ r : ℕ} (hr : 1 ≤ r) (ρ π' : Equiv.Perm (Fin r))
    (e'' : Fin (r - 1) → Fin r) (hπ' : ∀ i, π' (shiftEmb 1 r hr i) = e'' i)
    (M N : Matrix (Fin κ) (Fin r) ℂ) (D : Fin (r - 1) → ℂ)
    (ht : ∀ x i, N x (ρ (e'' i)) = M x (ρ (shiftEmb 1 r hr i)) * D i) :
    ∀ x (i : Fin r), i ≠ ρ ⟨0, by omega⟩ →
      N x ((ρ.symm.trans (π'.trans ρ)) i) = M x i * extD D (ρ.symm i) := by
  have key : ∀ x (m : Fin r), (m : ℕ) ≠ 0 → N x (ρ (π' m)) = M x (ρ m) * extD D m := by
    intro x m hm
    rcases StageE8LiftBlocks.lt_or_mem_range hr m with h | ⟨i₀, rfl⟩
    · omega
    · rw [hπ', ht, extD_shiftEmb]
  intro x i hi
  have hm : ((ρ.symm i : Fin r) : ℕ) ≠ 0 := by
    intro h
    apply hi
    rw [← ρ.apply_symm_apply i]
    congr 1
    exact Fin.ext h
  have := key x (ρ.symm i) hm
  rw [ρ.apply_symm_apply] at this
  simpa only [Equiv.trans_apply] using this

/-! ## Deliverable 2 — the bridge -/

/-- **The bridge.** A singleton mode-2 index set plus the induction hypothesis, transported to the
raw matrices: one permutation and scalars matching every column but `j₀` on modes 1 and 3; on
mode 2 the match holds after the projection `P₂` (kernel `span {M₂.col j₀}`), i.e. up to a multiple
of the missing column `M₂.col j₀`. (Corrected: mode-2 clause carries the kernel term `c i * M₂ k j₀`.) -/
theorem all_but_one_correspondence {κ₁ κ₂ κ₃ r a₁ a₂ a₃ : ℕ}
    {M₁ : Matrix (Fin κ₁) (Fin r) ℂ} {M₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {N₂ : Matrix (Fin κ₂) (Fin r) ℂ} {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (ih : ∀ r' < r, StageE7.Gen r')
    (hT : IsType M₁ M₂ M₃ a₁ a₂ a₃) (hsum : a₁ + a₂ + a₃ ≤ r - 2) (h1 : 1 ≤ a₂)
    (heq : Kruskal.triple M₁ M₂ M₃ = Kruskal.triple N₁ N₂ N₃)
    (j : Fin r) (σ : Equiv.Perm (Fin r)) (ha : 1 ≤ r - a₂ - 2)
    (hspan : Submodule.span ℂ ({M₂.col j} : Set (Fin κ₂ → ℂ))
      = Submodule.span ℂ ({N₂.col (σ j)} : Set (Fin κ₂ → ℂ))) :
    ∃ (π : Equiv.Perm (Fin r)) (j₀ : Fin r) (d₁ d₂ d₃ : Fin r → ℂ)
      (P₂ : Matrix (Fin κ₂) (Fin κ₂) ℂ) (c : Fin r → ℂ),
      (∀ i, i ≠ j₀ → d₁ i ≠ 0) ∧ (∀ i, i ≠ j₀ → d₂ i ≠ 0) ∧ (∀ i, i ≠ j₀ → d₃ i ≠ 0) ∧
      (∀ i, i ≠ j₀ → d₁ i * d₂ i * d₃ i = 1) ∧
      (∀ v : Fin κ₂ → ℂ, P₂ *ᵥ v = 0 ↔ v ∈ Submodule.span ℂ ({M₂.col j₀} : Set (Fin κ₂ → ℂ))) ∧
      (∀ (x : Fin κ₁) (i : Fin r), i ≠ j₀ → N₁ x (π i) = M₁ x i * d₁ i) ∧
      (∀ (k : Fin κ₂) (i : Fin r), i ≠ j₀ → (P₂ * N₂) k (π i) = (P₂ * M₂) k i * d₂ i) ∧
      (∀ (k : Fin κ₂) (i : Fin r), i ≠ j₀ → N₂ k (π i) = M₂ k i * d₂ i + c i * M₂ k j₀) ∧
      (∀ (l : Fin κ₃) (i : Fin r), i ≠ j₀ → N₃ l (π i) = M₃ l i * d₃ i) := by
  classical
  -- pad `a₁` so that the sum is exactly `r - 2`
  have hT' : IsType M₁ M₂ M₃ (a₁ + (r - 2 - (a₁ + a₂ + a₃))) a₂ a₃ :=
    ⟨KRank.mono hT.1 (by omega) (by omega), hT.2.1, hT.2.2⟩
  have hsum' : (a₁ + (r - 2 - (a₁ + a₂ + a₃))) + a₂ + a₃ = r - 2 := by omega
  have hr : 1 < r := one_lt_r hsum' h1
  have hr1 : 1 ≤ r := hr.le
  obtain ⟨ρ, P₂, e', σh, D₁, D₂, D₃, he', hker, hD₁, hD₂, hD₃, hprod, ht₁, ht₂, ht₃⟩ :=
    StageE8AllButOne.all_but_one_match ih hT' hsum' h1 heq j σ ha hspan
  have he'' : Function.Injective (fun i => e' (σh i)) := he'.comp σh.injective
  obtain ⟨t, htt⟩ := exists_not_mem_range hr1 he''
  have hτ : Function.Injective (fun _ : Fin 1 => t) := fun a b _ => Subsingleton.elim a b
  obtain ⟨π', hπt, -⟩ := StageE8LiftBlocks.exists_perm_of_blocks hr1 he'' hτ
    (fun _ jj => (htt jj).symm)
  set j₀ : Fin r := ρ ⟨0, by omega⟩ with hj₀
  set π : Equiv.Perm (Fin r) := ρ.symm.trans (π'.trans ρ) with hπ
  -- projected mode-2 tail data in raw coordinates
  have hconv : ∀ (A : Matrix (Fin κ₂) (Fin r) ℂ) k m,
      (Kruskal.mulRow P₂ (Kruskal.compCols ρ A)) k m = (P₂ * A) k (ρ m) := by
    intro A k m
    simp [Kruskal.mulRow, Kruskal.compCols, Matrix.mul_apply]
  have hp₂ := transport hr1 ρ π' _ hπt (P₂ * M₂) (P₂ * N₂) D₂
    (fun k i => by rw [← hconv, ← hconv]; exact ht₂ k i)
  -- the kernel of `P₂` in raw terms
  have hfb : (StageE2.firstBlock 1 r : Set (Fin r)) = {⟨0, by omega⟩} := by
    ext m
    simp only [Finset.mem_coe, StageE2.mem_firstBlock, Set.mem_singleton_iff, Fin.ext_iff]
    omega
  have hker' : ∀ v : Fin κ₂ → ℂ,
      P₂ *ᵥ v = 0 ↔ v ∈ Submodule.span ℂ ({M₂.col j₀} : Set (Fin κ₂ → ℂ)) := by
    intro v
    rw [hker v, hfb, Set.image_singleton, compCols_col]
  have hmv : ∀ (A : Matrix (Fin κ₂) (Fin r) ℂ) m k, (P₂ *ᵥ A.col m) k = (P₂ * A) k m := by
    intro A m k
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
  have hcorr : ∀ i, ∃ c : ℂ, i ≠ j₀ →
      ∀ k, N₂ k (π i) = M₂ k i * extD D₂ (ρ.symm i) + c * M₂ k j₀ := by
    intro i
    by_cases hi : i = j₀
    · exact ⟨0, fun h => absurd hi h⟩
    · have hv : P₂ *ᵥ (N₂.col (π i) - extD D₂ (ρ.symm i) • M₂.col i) = 0 := by
        funext k
        rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, hmv, hmv,
          hp₂ k i hi, smul_eq_mul, Pi.zero_apply]
        ring
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ((hker' _).mp hv)
      refine ⟨c, fun _ k => ?_⟩
      have := congrFun hc k
      simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Matrix.col_apply] at this
      linear_combination -this
  choose c hc using hcorr
  refine ⟨π, j₀, fun i => extD D₁ (ρ.symm i), fun i => extD D₂ (ρ.symm i),
    fun i => extD D₃ (ρ.symm i), P₂, c,
    fun i _ => extD_ne_zero hD₁ _, fun i _ => extD_ne_zero hD₂ _, fun i _ => extD_ne_zero hD₃ _,
    fun i _ => extD_prod hprod _, hker', ?_, hp₂, fun k i hi => hc i hi k, ?_⟩
  · exact transport hr1 ρ π' _ hπt M₁ N₁ D₁ (fun x i => ht₁ x i)
  · exact transport hr1 ρ π' _ hπt M₃ N₃ D₃ (fun x i => ht₃ x i)

end Kruskal.StageE8Bridge
