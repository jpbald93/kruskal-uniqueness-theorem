import Kruskal.StageE8Bridge
import Kruskal.StageE8CruxCore
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Stage J — the raw mode-2 clause (killing the kernel correction)

Stage I (`StageE8Bridge.all_but_one_correspondence`) gives, off one column `j₀`,
`N₂ k (π i) = M₂ k i * d₂ i + c i * M₂ k j₀`. Here we show `c i = 0` for `i ≠ j₀`.

Mathematical argument. Expanding `triple M = triple N` and cancelling every column `i ≠ j₀`
(`d₁ d₂ d₃ = 1`) leaves
`(∑ᵢ fᵢ M₁ᵢ ⊗ M₃ᵢ) ⊗ M₂ⱼ₀ = N₁_{π j₀} ⊗ N₂_{π j₀} ⊗ N₃_{π j₀}`
with `f j₀ = 1`, `f i = -(c i d₁ i d₃ i)`. So the mode-(1,3) matrix `X = ∑ᵢ fᵢ M₁ᵢ M₃ᵢᵀ` has
rank `≤ 1`. If `f q ≠ 0` for some `q ≠ j₀`, choose `Y ⊆ {j₀,q}ᶜ` with `|Y| = r - k₁`. Then
`Y ∪ {j₀, q}` has `≤ k₃` elements (since `k₁ + k₃ ≥ r + 2`), so there are mode-3 dual vectors
`w₁, w₂` vanishing on `Y`, with `w₁` picking out `j₀` and `w₂` picking out `q`. `X w₁` and `X w₂`
are combinations of the `k₁` independent columns `M₁|_{Yᶜ}`, one with `j₀`-coefficient `f j₀ ≠ 0`
and `q`-coefficient `0`, the other the reverse; so they are independent, contradicting
rank `≤ 1`.

Only the K-ranks of modes 1 and 3 from `IsType` (plus `KRank M₂ 2`, for a nonzero entry of
`M₂.col j₀`) are used. `hker`, `h₂p`, `hd₂`, `hK₁`, `hK₃`, `hd₁`/`hd₃` beyond nonvanishing are
not needed for Deliverable 1; they are kept so the signature matches the brief.
-/

noncomputable section

open Matrix BigOperators

namespace Kruskal.StageE8Mode2Raw

open Kruskal Kruskal.StageE8Par Kruskal.StageE8Pin

/-! ## Linear-algebra helpers -/

/-- Coordinate functional on an independent family (copy of the private `column_dual`). -/
theorem column_dual {ι V : Type*} [DecidableEq ι] [AddCommGroup V] [Module ℂ V]
    {v : ι → V} (h : LinearIndependent ℂ v) (i : ι) :
    ∃ f : V →ₗ[ℂ] ℂ, ∀ j, f (v j) = if j = i then 1 else 0 := by
  let p := Submodule.span ℂ (Set.range v)
  obtain ⟨f, hf⟩ := ((Finsupp.lapply i).comp h.repr).exists_extend
  refine ⟨f, fun j => ?_⟩
  let x : p := ⟨v j, Submodule.subset_span ⟨j, rfl⟩⟩
  have he := LinearMap.congr_fun hf x
  change f (v j) = h.repr x i at he
  rw [he, h.repr_eq_single j x rfl, Finsupp.single_apply]

/-- A dual vector on the columns indexed by `T`: picks out `p ∈ T`, vanishes on `T \ {p}`. -/
theorem exists_dual_on {κ r : ℕ} {M : Matrix (Fin κ) (Fin r) ℂ} {T : Finset (Fin r)}
    (h : LinearIndependent ℂ (fun i : T => M.col (i : Fin r))) (p : Fin r) (hp : p ∈ T) :
    ∃ w : Fin κ → ℂ, ∀ i ∈ T, ∑ l, w l * M l i = if i = p then 1 else 0 := by
  classical
  obtain ⟨f, hf⟩ := column_dual h ⟨p, hp⟩
  refine ⟨fun l => f (Pi.single l 1), fun i hi => ?_⟩
  have h1 := hf ⟨i, hi⟩
  have hcol : M.col i = ∑ l, M l i • (Pi.single l 1 : Fin κ → ℂ) := by
    funext m
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hcol, map_sum] at h1
  simp only [map_smul, smul_eq_mul] at h1
  have hiff : (⟨i, hi⟩ : T) = ⟨p, hp⟩ ↔ i = p :=
    ⟨fun h => congrArg Subtype.val h, fun h => by subst h; rfl⟩
  rw [show (if i = p then (1 : ℂ) else 0) = if (⟨i, hi⟩ : T) = ⟨p, hp⟩ then 1 else 0 by
    simp only [hiff], ← h1]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

/-- Independence of the columns on `T`, in coefficient form. -/
theorem coeff_zero_of_sum {κ r : ℕ} {M : Matrix (Fin κ) (Fin r) ℂ} {T : Finset (Fin r)}
    (h : LinearIndependent ℂ (fun i : T => M.col (i : Fin r))) (g : Fin r → ℂ)
    (hg : ∀ i, i ∉ T → g i = 0) (hs : ∀ x, ∑ i, g i * M x i = 0) :
    ∀ i ∈ T, g i = 0 := by
  classical
  rw [Fintype.linearIndependent_iff] at h
  have key := h (fun i => g i) (by
    rw [Finset.sum_coe_sort T (fun i => g i • M.col i)]
    funext x
    rw [Finset.sum_apply, Pi.zero_apply, ← hs x]
    rw [Finset.sum_subset (Finset.subset_univ T) (fun i _ hi => by simp [hg i hi])]
    simp [Matrix.col_apply])
  intro i hi
  exact key ⟨i, hi⟩

/-! ## The rank-one core -/

/-- If `∑ᵢ fᵢ M₁ᵢ ⊗ M₃ᵢ` is rank `≤ 1` (an outer product `u ⊗ w'`) and `f p ≠ 0`, then `f`
vanishes off `p`, provided `KRank M₁ k₁`, `KRank M₃ k₃`, `2 ≤ k₁`, `k₁ + k₃ ≥ r + 2`. -/
theorem rank_one_core {κ₁ κ₃ r k₁ k₃ : ℕ}
    {M₁ : Matrix (Fin κ₁) (Fin r) ℂ} {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (hK₁ : KRank M₁ k₁) (hK₃ : KRank M₃ k₃) (h2 : 2 ≤ k₁) (hk₁ : k₁ ≤ r) (hk₃ : k₃ ≤ r)
    (hsum : r + 2 ≤ k₁ + k₃)
    (f : Fin r → ℂ) (u : Fin κ₁ → ℂ) (w' : Fin κ₃ → ℂ)
    (hX : ∀ x l, ∑ i, f i * M₁ x i * M₃ l i = u x * w' l)
    (p : Fin r) (hp : f p ≠ 0) :
    ∀ q, q ≠ p → f q = 0 := by
  classical
  intro q hqp
  by_contra hq
  -- contracted form
  have hXw : ∀ (w : Fin κ₃ → ℂ) x,
      ∑ i, (f i * ∑ l, w l * M₃ l i) * M₁ x i = u x * ∑ l, w' l * w l := by
    intro w x
    have : u x * ∑ l, w' l * w l = ∑ l, w l * ∑ i, f i * M₁ x i * M₃ l i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hX x l]; ring
    rw [this]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  -- choose `Y`
  have hcardc : ({p, q} : Finset (Fin r))ᶜ.card = r - 2 := by
    rw [Finset.card_compl, Finset.card_pair hqp.symm, Fintype.card_fin]
  obtain ⟨Y, hYsub, hYcard⟩ :=
    Finset.exists_subset_card_eq (s := ({p, q} : Finset (Fin r))ᶜ) (n := r - k₁)
      (by rw [hcardc]; omega)
  have hpY : p ∉ Y := fun h => by simpa using hYsub h
  have hqY : q ∉ Y := fun h => by simpa using hYsub h
  -- independence of `M₁` on `Yᶜ`
  have hli₁ : LinearIndependent ℂ (fun i : (Yᶜ : Finset (Fin r)) => M₁.col (i : Fin r)) :=
    hK₁ Yᶜ (by rw [Finset.card_compl, Fintype.card_fin, hYcard]; omega)
  -- independence of `M₃` on `T = insert p (insert q Y)`
  set T : Finset (Fin r) := insert p (insert q Y) with hT
  have hTcard : T.card = r - k₁ + 2 := by
    rw [hT, Finset.card_insert_of_notMem (by simp [hqp.symm, hpY]),
      Finset.card_insert_of_notMem hqY, hYcard]
  have hli₃ : LinearIndependent ℂ (fun i : T => M₃.col (i : Fin r)) :=
    (KRank.mono hK₃ (by omega : T.card ≤ k₃) hk₃) T rfl
  have hpT : p ∈ T := by simp [hT]
  have hqT : q ∈ T := by simp [hT]
  obtain ⟨w₁, hw₁⟩ := exists_dual_on hli₃ p hpT
  obtain ⟨w₂, hw₂⟩ := exists_dual_on hli₃ q hqT
  set α : Fin r → ℂ := fun i => f i * ∑ l, w₁ l * M₃ l i with hα
  set β : Fin r → ℂ := fun i => f i * ∑ l, w₂ l * M₃ l i with hβ
  set s₁ := ∑ l, w' l * w₁ l
  set s₂ := ∑ l, w' l * w₂ l
  have hαY : ∀ i ∈ Y, α i = 0 := by
    intro i hi
    have hiT : i ∈ T := by simp [hT, hi]
    have hip : i ≠ p := fun e => hpY (e ▸ hi)
    simp only [hα, hw₁ i hiT, if_neg hip, mul_zero]
  have hβY : ∀ i ∈ Y, β i = 0 := by
    intro i hi
    have hiT : i ∈ T := by simp [hT, hi]
    have hiq : i ≠ q := fun e => hqY (e ▸ hi)
    simp only [hβ, hw₂ i hiT, if_neg hiq, mul_zero]
  have hαp : α p = f p := by simp [hα, hw₁ p hpT]
  have hαq : α q = 0 := by simp only [hα, hw₁ q hqT, if_neg hqp, mul_zero]
  have hβp : β p = 0 := by simp only [hβ, hw₂ p hpT, if_neg hqp.symm, mul_zero]
  have hβq : β q = f q := by simp [hβ, hw₂ q hqT]
  have hpYc : p ∈ (Yᶜ : Finset (Fin r)) := by simpa using hpY
  have hqYc : q ∈ (Yᶜ : Finset (Fin r)) := by simpa using hqY
  -- the combination `s₂ X w₁ - s₁ X w₂ = 0`
  have hg := coeff_zero_of_sum hli₁ (fun i => s₂ * α i - s₁ * β i)
    (fun i hi => by
      have hi' : i ∈ Y := by simpa using hi
      simp only [hαY i hi', hβY i hi', mul_zero, sub_zero])
    (fun x => by
      have e1 := hXw w₁ x
      have e2 := hXw w₂ x
      have : ∑ i, (s₂ * α i - s₁ * β i) * M₁ x i
          = s₂ * ∑ i, α i * M₁ x i - s₁ * ∑ i, β i * M₁ x i := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [this]
      simp only [hα, hβ]
      rw [e1, e2]; ring)
  have hs₂ : s₂ = 0 := by
    have := hg p hpYc
    simp only [hαp, hβp, mul_zero, sub_zero] at this
    exact (mul_eq_zero.mp this).resolve_right hp
  have hs₁ : s₁ = 0 := by
    have := hg q hqYc
    simp only [hαq, hβq, mul_zero, zero_sub, neg_eq_zero] at this
    exact (mul_eq_zero.mp this).resolve_right hq
  have hα0 := coeff_zero_of_sum hli₁ α
    (fun i hi => hαY i (by simpa using hi))
    (fun x => by rw [hXw w₁ x]; change u x * s₁ = 0; rw [hs₁, mul_zero])
  exact hp (hαp ▸ hα0 p hpYc)

/-! ## Deliverable 1 -/

/-- The tensor identity left after cancelling all columns but `j₀`. -/
theorem residual_identity {κ₁ κ₂ κ₃ r : ℕ}
    {M₁ : Matrix (Fin κ₁) (Fin r) ℂ} {M₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {N₂ : Matrix (Fin κ₂) (Fin r) ℂ} {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (heq : Kruskal.triple M₁ M₂ M₃ = Kruskal.triple N₁ N₂ N₃)
    (π : Equiv.Perm (Fin r)) (j₀ : Fin r) (d₁ d₂ d₃ : Fin r → ℂ) (c : Fin r → ℂ)
    (hprod : ∀ i, i ≠ j₀ → d₁ i * d₂ i * d₃ i = 1)
    (h₁ : ∀ (x : Fin κ₁) (i : Fin r), i ≠ j₀ → N₁ x (π i) = M₁ x i * d₁ i)
    (h₂ : ∀ (k : Fin κ₂) (i : Fin r), i ≠ j₀ → N₂ k (π i) = M₂ k i * d₂ i + c i * M₂ k j₀)
    (h₃ : ∀ (l : Fin κ₃) (i : Fin r), i ≠ j₀ → N₃ l (π i) = M₃ l i * d₃ i)
    (x : Fin κ₁) (k : Fin κ₂) (l : Fin κ₃) :
    (∑ i, (if i = j₀ then (1 : ℂ) else -(c i * d₁ i * d₃ i)) * M₁ x i * M₃ l i) * M₂ k j₀
      = N₁ x (π j₀) * N₂ k (π j₀) * N₃ l (π j₀) := by
  classical
  set f : Fin r → ℂ := fun i => if i = j₀ then (1 : ℂ) else -(c i * d₁ i * d₃ i) with hf
  have hG : ∀ i, N₁ x (π i) * N₂ k (π i) * N₃ l (π i)
      = (if i = j₀ then N₁ x (π j₀) * N₂ k (π j₀) * N₃ l (π j₀) else 0)
        + (M₁ x i * M₂ k i * M₃ l i - f i * M₁ x i * M₃ l i * M₂ k j₀) := by
    intro i
    by_cases hi : i = j₀
    · subst hi
      simp only [hf, if_true]
      ring
    · rw [h₁ x i hi, h₂ k i hi, h₃ l i hi]
      simp only [hf, if_neg hi]
      linear_combination (M₁ x i * M₂ k i * M₃ l i) * hprod i hi
  have hs := congrFun (congrFun (congrFun heq x) k) l
  simp only [Kruskal.triple] at hs
  rw [← Equiv.sum_comp π (fun i => N₁ x i * N₂ k i * N₃ l i)] at hs
  rw [Finset.sum_congr rfl (fun i _ => hG i)] at hs
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at hs
  rw [Finset.sum_mul]
  linear_combination hs

/-- **Deliverable 1.** The kernel correction vanishes: the plain raw mode-2 clause. -/
theorem mode2_raw {κ₁ κ₂ κ₃ r a₁ a₂ a₃ : ℕ}
    {M₁ : Matrix (Fin κ₁) (Fin r) ℂ} {M₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {N₂ : Matrix (Fin κ₂) (Fin r) ℂ} {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (hT : IsType M₁ M₂ M₃ a₁ a₂ a₃) (hsum : a₁ + a₂ + a₃ ≤ r - 2) (h1 : 1 ≤ a₂)
    (heq : Kruskal.triple M₁ M₂ M₃ = Kruskal.triple N₁ N₂ N₃)
    (hK₁ : KRank M₁ 1) (hK₂ : KRank M₂ 2) (hK₃ : KRank M₃ 2) (hr : 1 < r)
    (π : Equiv.Perm (Fin r)) (j₀ : Fin r) (d₁ d₂ d₃ : Fin r → ℂ)
    (P₂ : Matrix (Fin κ₂) (Fin κ₂) ℂ) (c : Fin r → ℂ)
    (hd₁ : ∀ i, i ≠ j₀ → d₁ i ≠ 0) (hd₂ : ∀ i, i ≠ j₀ → d₂ i ≠ 0)
    (hd₃ : ∀ i, i ≠ j₀ → d₃ i ≠ 0) (hprod : ∀ i, i ≠ j₀ → d₁ i * d₂ i * d₃ i = 1)
    (hker : ∀ v : Fin κ₂ → ℂ, P₂ *ᵥ v = 0 ↔ v ∈ Submodule.span ℂ ({M₂.col j₀} : Set (Fin κ₂ → ℂ)))
    (h₁ : ∀ (x : Fin κ₁) (i : Fin r), i ≠ j₀ → N₁ x (π i) = M₁ x i * d₁ i)
    (h₂p : ∀ (k : Fin κ₂) (i : Fin r), i ≠ j₀ → (P₂ * N₂) k (π i) = (P₂ * M₂) k i * d₂ i)
    (h₂ : ∀ (k : Fin κ₂) (i : Fin r), i ≠ j₀ → N₂ k (π i) = M₂ k i * d₂ i + c i * M₂ k j₀)
    (h₃ : ∀ (l : Fin κ₃) (i : Fin r), i ≠ j₀ → N₃ l (π i) = M₃ l i * d₃ i) :
    ∀ (k : Fin κ₂) (i : Fin r), i ≠ j₀ → N₂ k (π i) = M₂ k i * d₂ i := by
  classical
  -- a nonzero entry of `M₂.col j₀`
  obtain ⟨j', hj'⟩ : ∃ j' : Fin r, j' ≠ j₀ := by
    by_contra hcon
    push Not at hcon
    have h0 := hcon ⟨0, by omega⟩
    have h1' := hcon ⟨1, hr⟩
    have : (⟨0, by omega⟩ : Fin r) = ⟨1, hr⟩ := h0.trans h1'.symm
    simp [Fin.ext_iff] at this
  obtain ⟨k₀, hk₀⟩ := exists_entry_ne_zero (col_ne_zero_of_krank_two hK₂ hj'.symm)
  set f : Fin r → ℂ := fun i => if i = j₀ then (1 : ℂ) else -(c i * d₁ i * d₃ i) with hf
  have hX : ∀ x l, ∑ i, f i * M₁ x i * M₃ l i
      = N₁ x (π j₀) * (N₂ k₀ (π j₀) * N₃ l (π j₀) / M₂ k₀ j₀) := by
    intro x l
    have e := residual_identity heq π j₀ d₁ d₂ d₃ c hprod h₁ h₂ h₃ x k₀ l
    field_simp
    linear_combination e
  have hc : ∀ q, q ≠ j₀ → f q = 0 :=
    rank_one_core hT.1 hT.2.2 (by omega) (Nat.sub_le r a₁) (Nat.sub_le r a₃) (by omega)
      f (fun x => N₁ x (π j₀)) (fun l => N₂ k₀ (π j₀) * N₃ l (π j₀) / M₂ k₀ j₀) hX j₀
      (by simp [hf])
  intro k i hi
  have hci : c i = 0 := by
    have := hc i hi
    simp only [hf, if_neg hi, neg_eq_zero] at this
    rcases mul_eq_zero.mp this with h | h
    · exact (mul_eq_zero.mp h).resolve_right (hd₁ i hi)
    · exact absurd h (hd₃ i hi)
  rw [h₂ k i hi, hci, zero_mul, add_zero]

/-! ## Deliverable 2 -/

/-- **Deliverable 2.** Stage I's output data (with the bridge's hypotheses) is a full
`EssentiallyEqual`. The three clauses are already in the form `N x (π i) = M x i * d i`
required by `essentiallyEqual_of_all_but_one`, so `σ := π` (no inversion needed). -/
theorem essentiallyEqual_of_bridge {κ₁ κ₂ κ₃ r a₁ a₂ a₃ : ℕ}
    {M₁ : Matrix (Fin κ₁) (Fin r) ℂ} {M₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {N₂ : Matrix (Fin κ₂) (Fin r) ℂ} {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (hT : IsType M₁ M₂ M₃ a₁ a₂ a₃) (hsum : a₁ + a₂ + a₃ ≤ r - 2) (h1 : 1 ≤ a₂)
    (heq : Kruskal.triple M₁ M₂ M₃ = Kruskal.triple N₁ N₂ N₃)
    (hK₁ : KRank M₁ 1) (hK₂ : KRank M₂ 2) (hK₃ : KRank M₃ 2) (hr : 1 < r)
    (π : Equiv.Perm (Fin r)) (j₀ : Fin r) (d₁ d₂ d₃ : Fin r → ℂ)
    (P₂ : Matrix (Fin κ₂) (Fin κ₂) ℂ) (c : Fin r → ℂ)
    (hd₁ : ∀ i, i ≠ j₀ → d₁ i ≠ 0) (hd₂ : ∀ i, i ≠ j₀ → d₂ i ≠ 0)
    (hd₃ : ∀ i, i ≠ j₀ → d₃ i ≠ 0) (hprod : ∀ i, i ≠ j₀ → d₁ i * d₂ i * d₃ i = 1)
    (hker : ∀ v : Fin κ₂ → ℂ, P₂ *ᵥ v = 0 ↔ v ∈ Submodule.span ℂ ({M₂.col j₀} : Set (Fin κ₂ → ℂ)))
    (h₁ : ∀ (x : Fin κ₁) (i : Fin r), i ≠ j₀ → N₁ x (π i) = M₁ x i * d₁ i)
    (h₂p : ∀ (k : Fin κ₂) (i : Fin r), i ≠ j₀ → (P₂ * N₂) k (π i) = (P₂ * M₂) k i * d₂ i)
    (h₂ : ∀ (k : Fin κ₂) (i : Fin r), i ≠ j₀ → N₂ k (π i) = M₂ k i * d₂ i + c i * M₂ k j₀)
    (h₃ : ∀ (l : Fin κ₃) (i : Fin r), i ≠ j₀ → N₃ l (π i) = M₃ l i * d₃ i) :
    EssentiallyEqual M₁ M₂ M₃ N₁ N₂ N₃ :=
  StageE8CruxCore.essentiallyEqual_of_all_but_one heq π j₀ d₁ d₂ d₃ hd₁ hd₂ hd₃ hprod h₁
    (mode2_raw hT hsum h1 heq hK₁ hK₂ hK₃ hr π j₀ d₁ d₂ d₃ P₂ c hd₁ hd₂ hd₃ hprod hker h₁ h₂p
      h₂ h₃) h₃ hK₁ hK₂ hK₃ hr

/-! ## Corollary: straight from Stage I's hypotheses -/

/-- Stage I's hypotheses give `EssentiallyEqual` at size `r` directly: run
`all_but_one_correspondence`, then `essentiallyEqual_of_bridge`. The side conditions
`KRank M₁ 1`, `KRank M₂ 2`, `KRank M₃ 2`, `1 < r` all follow from `IsType` and `hsum`. -/
theorem essentiallyEqual_of_bridge_hyps {κ₁ κ₂ κ₃ r a₁ a₂ a₃ : ℕ}
    {M₁ : Matrix (Fin κ₁) (Fin r) ℂ} {M₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {N₂ : Matrix (Fin κ₂) (Fin r) ℂ} {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (ih : ∀ r' < r, StageE7.Gen r')
    (hT : IsType M₁ M₂ M₃ a₁ a₂ a₃) (hsum : a₁ + a₂ + a₃ ≤ r - 2) (h1 : 1 ≤ a₂)
    (heq : Kruskal.triple M₁ M₂ M₃ = Kruskal.triple N₁ N₂ N₃)
    (j : Fin r) (σ : Equiv.Perm (Fin r)) (ha : 1 ≤ r - a₂ - 2)
    (hspan : Submodule.span ℂ ({M₂.col j} : Set (Fin κ₂ → ℂ))
      = Submodule.span ℂ ({N₂.col (σ j)} : Set (Fin κ₂ → ℂ))) :
    EssentiallyEqual M₁ M₂ M₃ N₁ N₂ N₃ := by
  obtain ⟨π, j₀, d₁, d₂, d₃, P₂, c, hd₁, hd₂, hd₃, hprod, hker, h₁, h₂p, h₂, h₃⟩ :=
    StageE8Bridge.all_but_one_correspondence ih hT hsum h1 heq j σ ha hspan
  exact essentiallyEqual_of_bridge hT hsum h1 heq
    (KRank.mono hT.1 (by omega) (Nat.sub_le r a₁))
    (KRank.mono hT.2.1 (by omega) (Nat.sub_le r a₂))
    (KRank.mono hT.2.2 (by omega) (Nat.sub_le r a₃)) (by omega)
    π j₀ d₁ d₂ d₃ P₂ c hd₁ hd₂ hd₃ hprod hker h₁ h₂p h₂ h₃

end Kruskal.StageE8Mode2Raw
