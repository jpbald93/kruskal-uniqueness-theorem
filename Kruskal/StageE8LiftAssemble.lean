import Kruskal.StageE8LiftBlocks
import Kruskal.StageE7Induction

/-!
# Stage EL7 — `lift_trimmed`, assembled from one named hole

* `DeletedBlockMatchLiteral` / `not_deletedBlockMatchLiteral` — the brief's literal
  `deleted_block_match` is **false**: it lacks the bound `hs23 : s ≤ a₂ + a₃` (equivalently, with
  `hsum`, `s + a₁ + 2 ≤ r`).  Counterexample: `r = 3`, `s = 2`, `(a₁,a₂,a₃) = (1,0,0)`, `κ₁ = 2`,
  `P₁ = 0`, `ρ = 1`, `N = M`, `e' 0 = 0`.  Then `P₁` kills everything, `hNY` is vacuous, and `e'`
  sits on a first-block column, so no `τ` disjoint from `e'` can match `M₂ = 1`.
* A second gap in the brief's route: `essentiallyEqual_of_block_columns` needs the **raw** mode-1
  tail equation (`compCols ρ N₁` vs `compCols ρ M₁`), but `tail_match` (from `hE`) only provides it
  under `mulRow P₁`.  The raw mode-1 tail is not a consequence of `hE` alone; it is new content
  (the paper's "repeat with i = 3 to get M₁").
* `deleted_block_match` — the single remaining hole, corrected: adds `hs23`, takes the tail data
  from `tail_match` as hypotheses, and concludes the raw mode-1 tail together with the brief's
  nine deleted-block clauses.
* `lift_trimmed_assembled` — `StageE7.lift_trimmed`'s exact binder block, proved from
  `deleted_block_match`, `tail_match` and `essentiallyEqual_of_block_columns`.

Not imported by `Kruskal.lean`.
-/

noncomputable section

open Matrix BigOperators

namespace Kruskal.StageE8LiftAssemble

open Kruskal

/-! ## The brief's literal statement, and its counterexample -/

/-- The brief's `deleted_block_match`, verbatim, as a proposition. -/
def DeletedBlockMatchLiteral : Prop :=
  ∀ {κ₁ κ₂ κ₃ r s a₁ a₂ a₃ : ℕ} (hs : s ≤ r)
    {ρ : Equiv.Perm (Fin r)} {P₁ : Matrix (Fin κ₁) (Fin κ₁) ℂ} {e' : Fin (r - s) → Fin r}
    {M₁ : Matrix (Fin κ₁) (Fin r) ℂ} {M₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {N₂ : Matrix (Fin κ₂) (Fin r) ℂ} {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (_hT : IsType M₁ M₂ M₃ a₁ a₂ a₃) (_hsum : a₁ + a₂ + a₃ = r - 2)
    (_heq : Kruskal.triple M₁ M₂ M₃ = Kruskal.triple N₁ N₂ N₃)
    (_hker : ∀ v : Fin κ₁ → ℂ, P₁ *ᵥ v = 0 ↔ v ∈ Submodule.span ℂ
      ((Kruskal.compCols ρ M₁).col '' (StageE2.firstBlock s r : Set (Fin r))))
    (_hNY : ∀ i : Fin r, (∀ j : Fin (r - s), e' j ≠ i) →
      (Kruskal.mulRow P₁ (Kruskal.compCols ρ N₁)).col i = 0),
    ∃ (τ : Fin s → Fin r) (c₁ c₂ c₃ : Fin s → ℂ),
      Function.Injective τ ∧ (∀ (i : Fin s) (j : Fin (r - s)), τ i ≠ e' j) ∧
      (∀ i, c₁ i ≠ 0) ∧ (∀ i, c₂ i ≠ 0) ∧ (∀ i, c₃ i ≠ 0) ∧
      (∀ i, c₁ i * c₂ i * c₃ i = 1) ∧
      (∀ (j : Fin κ₁) (i : Fin s), (Kruskal.compCols ρ N₁) j (τ i)
        = (Kruskal.compCols ρ M₁) j ⟨i, by omega⟩ * c₁ i) ∧
      (∀ (k : Fin κ₂) (i : Fin s), (Kruskal.compCols ρ N₂) k (τ i)
        = (Kruskal.compCols ρ M₂) k ⟨i, by omega⟩ * c₂ i) ∧
      (∀ (l : Fin κ₃) (i : Fin s), (Kruskal.compCols ρ N₃) l (τ i)
        = (Kruskal.compCols ρ M₃) l ⟨i, by omega⟩ * c₃ i)

/-- The identity has every K-rank. -/
theorem krank_one (n k : ℕ) : KRank (1 : Matrix (Fin n) (Fin n) ℂ) k := by
  intro S _
  have h := (Pi.basisFun ℂ (Fin n)).linearIndependent.comp (Subtype.val : S → Fin n)
    Subtype.val_injective
  convert h using 1
  funext i
  funext k
  simp [Matrix.col, Matrix.one_apply, Pi.single_apply]

/-- The 2×3 matrix with columns `e₀, e₁, e₀ + e₁`. -/
def cexM₁ : Matrix (Fin 2) (Fin 3) ℂ := !![1, 0, 1; 0, 1, 1]

theorem cexM₁_krank : KRank cexM₁ 2 := by
  intro S hS
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hS
  show LinearIndepOn ℂ cexM₁.col ((({x, y} : Finset (Fin 3))) : Set (Fin 3))
  rw [Finset.coe_pair, LinearIndepOn.pair_iff _ hxy]
  intro c d h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  fin_cases x <;> fin_cases y <;>
    simp_all [cexM₁, Matrix.col]

/-- **The brief's literal statement is false** (missing `hs23`). -/
theorem not_deletedBlockMatchLiteral : ¬ DeletedBlockMatchLiteral := by
  intro H
  have hT : IsType cexM₁ (1 : Matrix (Fin 3) (Fin 3) ℂ) (1 : Matrix (Fin 3) (Fin 3) ℂ) 1 0 0 :=
    ⟨cexM₁_krank, krank_one 3 _, krank_one 3 _⟩
  have hker : ∀ v : Fin 2 → ℂ, (0 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v = 0 ↔ v ∈ Submodule.span ℂ
      ((Kruskal.compCols (Equiv.refl (Fin 3)) cexM₁).col ''
        (StageE2.firstBlock 2 3 : Set (Fin 3))) := by
    intro v
    simp only [Matrix.zero_mulVec, true_iff]
    have m0 : (Kruskal.compCols (Equiv.refl (Fin 3)) cexM₁).col 0 ∈ Submodule.span ℂ
        ((Kruskal.compCols (Equiv.refl (Fin 3)) cexM₁).col ''
          (StageE2.firstBlock 2 3 : Set (Fin 3))) :=
      Submodule.subset_span ⟨0, by simp [StageE2.mem_firstBlock], rfl⟩
    have m1 : (Kruskal.compCols (Equiv.refl (Fin 3)) cexM₁).col 1 ∈ Submodule.span ℂ
        ((Kruskal.compCols (Equiv.refl (Fin 3)) cexM₁).col ''
          (StageE2.firstBlock 2 3 : Set (Fin 3))) :=
      Submodule.subset_span ⟨1, by simp [StageE2.mem_firstBlock], rfl⟩
    have hv : v = v 0 • (Kruskal.compCols (Equiv.refl (Fin 3)) cexM₁).col 0
        + v 1 • (Kruskal.compCols (Equiv.refl (Fin 3)) cexM₁).col 1 := by
      funext k
      fin_cases k <;> simp [Kruskal.compCols, cexM₁, Matrix.col]
    rw [hv]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ m0) (Submodule.smul_mem _ _ m1)
  have hNY : ∀ i : Fin 3, (∀ j : Fin (3 - 2), (fun _ => (0 : Fin 3)) j ≠ i) →
      (Kruskal.mulRow (0 : Matrix (Fin 2) (Fin 2) ℂ)
        (Kruskal.compCols (Equiv.refl (Fin 3)) cexM₁)).col i = 0 := by
    intro i _
    funext k
    simp [Kruskal.mulRow, Matrix.col]
  obtain ⟨τ, c₁, c₂, c₃, _, hdisj, _, hc₂, _, _, _, h₂, _⟩ :=
    @H 2 3 3 3 2 1 0 0 (by omega) (Equiv.refl _) 0 (fun _ => 0) cexM₁ 1 1 cexM₁ 1 1
      hT (by norm_num) rfl hker hNY
  have hne : τ 0 ≠ 0 := hdisj 0 0
  have h := h₂ 0 0
  have h0 : ((⟨((0 : Fin 2) : ℕ), by omega⟩ : Fin 3)) = 0 := rfl
  rw [h0] at h
  simp only [Kruskal.compCols, Equiv.refl_apply, Matrix.one_apply, Ne.symm hne, if_false,
    if_true, one_mul] at h
  exact hc₂ 0 h.symm

/-! ## Deliverable 1 — the hole, corrected -/

/-- **The last open statement of Paper K** (corrected form).

Compared with the brief: (a) adds `hs23 : s ≤ a₂ + a₃` (without it the statement is false, see
`not_deletedBlockMatchLiteral`), plus `ih` and `he'` (available at the call site; `ih` is what the
non-circular route needs); (b) takes the tail data produced by `tail_match` as hypotheses
and additionally concludes the **raw** mode-1 tail equation, which the block lemma needs and `hE`
does not supply (`hE` only sees `mulRow P₁`).

Why it is not false.  It is implied by Theorem 3 at `r` (Kruskal's theorem, which is true) —
**circular as a proof, used only as a sanity check**: with `σ'`, `D'` from Theorem 3 and
`M' = compCols ρ M`, `N' = compCols ρ N`, `KRank M₂ ≥ 2` makes the columns of `N'₂` pairwise
independent, so `htail₂` forces `e' (σ̂ i) = σ' (shiftEmb i)` and `D₂ = D'₂ ∘ shiftEmb`, likewise
`D₃`, hence `D₁` by the product conditions (raw mode-1 tail); then `range e'` is
`σ' '' (range shiftEmb)`, disjoint from `σ' '' firstBlock`, and `τ i = σ' ⟨i⟩`, `cₐ = D'ₐ`
on the block work.

Non-circular route (the paper, last paragraph of §3, "all but the j-th columns … as
m₃ⱼ = n₃ⱼ"): apply the same reduction with a varying singleton `{j}` and with the roles of the
modes exchanged, so that each deleted column, and the mode-1 tail, lands in the tail of some
other smaller instance covered by `ih`. -/
theorem deleted_block_match {κ₁ κ₂ κ₃ r s a₁ a₂ a₃ : ℕ} (hs : s ≤ r)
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
        = (Kruskal.compCols ρ M₃) l ⟨i, by omega⟩ * c₃ i) := by
  -- SORRY: the deleted-block correspondence (paper: last paragraph of §3, 'all but the j-th columns … as m₃ⱼ = n₃ⱼ')
  sorry

/-! ## Deliverable 2 — `lift_trimmed`, assembled -/

theorem lift_trimmed_assembled {κ₁ κ₂ κ₃ r s a₁ a₂ a₃ : ℕ} (hs : s ≤ r)
    {ρ : Equiv.Perm (Fin r)} {P₁ : Matrix (Fin κ₁) (Fin κ₁) ℂ} {e' : Fin (r - s) → Fin r}
    {M₁ : Matrix (Fin κ₁) (Fin r) ℂ} {M₂ : Matrix (Fin κ₂) (Fin r) ℂ}
    {M₃ : Matrix (Fin κ₃) (Fin r) ℂ} {N₁ : Matrix (Fin κ₁) (Fin r) ℂ}
    {N₂ : Matrix (Fin κ₂) (Fin r) ℂ} {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (ih : ∀ r' < r, StageE7.Gen r')
    (hT : IsType M₁ M₂ M₃ a₁ a₂ a₃) (hsum : a₁ + a₂ + a₃ = r - 2)
    (heq : Kruskal.triple M₁ M₂ M₃ = Kruskal.triple N₁ N₂ N₃)
    (h1s : 1 ≤ s) (hsar : s + a₁ ≤ r) (hs23 : s ≤ a₂ + a₃) (he' : Function.Injective e')
    (hker : ∀ v : Fin κ₁ → ℂ, P₁ *ᵥ v = 0 ↔ v ∈ Submodule.span ℂ
          ((Kruskal.compCols ρ M₁).col '' (StageE2.firstBlock s r : Set (Fin r))))
    (hNY : ∀ i : Fin r, (∀ j : Fin (r - s), e' j ≠ i) →
          (Kruskal.mulRow P₁ (Kruskal.compCols ρ N₁)).col i = 0)
    (hT' : IsType (Kruskal.deleteFirstCols s hs (Kruskal.mulRow P₁ (Kruskal.compCols ρ M₁)))
             (Kruskal.deleteFirstCols s hs (Kruskal.compCols ρ M₂))
             (Kruskal.deleteFirstCols s hs (Kruskal.compCols ρ M₃))
             a₁ (max 0 (a₂ - s)) (max 0 (a₃ - s)))
    (heq' : Kruskal.triple
          (Kruskal.deleteFirstCols s hs (Kruskal.mulRow P₁ (Kruskal.compCols ρ M₁)))
          (Kruskal.deleteFirstCols s hs (Kruskal.compCols ρ M₂))
          (Kruskal.deleteFirstCols s hs (Kruskal.compCols ρ M₃))
        = Kruskal.triple (Kruskal.compCols e' (Kruskal.mulRow P₁ (Kruskal.compCols ρ N₁)))
          (Kruskal.compCols e' (Kruskal.compCols ρ N₂))
          (Kruskal.compCols e' (Kruskal.compCols ρ N₃)))
    (hE : EssentiallyEqual
      (Kruskal.deleteFirstCols s hs (Kruskal.mulRow P₁ (Kruskal.compCols ρ M₁)))
      (Kruskal.deleteFirstCols s hs (Kruskal.compCols ρ M₂))
      (Kruskal.deleteFirstCols s hs (Kruskal.compCols ρ M₃))
      (Kruskal.compCols e' (Kruskal.mulRow P₁ (Kruskal.compCols ρ N₁)))
      (Kruskal.compCols e' (Kruskal.compCols ρ N₂))
      (Kruskal.compCols e' (Kruskal.compCols ρ N₃))) :
    EssentiallyEqual M₁ M₂ M₃ N₁ N₂ N₃ := by
  obtain ⟨σh, D₁, D₂, D₃, hD₁, hD₂, hD₃, hprod, -, ht₂, ht₃⟩ :=
    StageE8LiftData.tail_match hs e' hE
  obtain ⟨ht₁, τ, c₁, c₂, c₃, hτ, hdisj, hc₁, hc₂, hc₃, hcprod, hb₁, hb₂, hb₃⟩ :=
    deleted_block_match hs hT hsum heq ih hs23 he' hker hNY σh D₁ D₂ D₃ hD₁ hD₂ hD₃ hprod ht₂ ht₃
  -- glue the block scalars and the tail scalars into one function on `Fin r`
  let E : (Fin s → ℂ) → (Fin (r - s) → ℂ) → Fin r → ℂ := fun c D i =>
    if h : (i : ℕ) < s then c ⟨i, h⟩ else D ⟨(i : ℕ) - s, by omega⟩
  have hEb : ∀ (c : Fin s → ℂ) (D : Fin (r - s) → ℂ) (i : Fin s),
      E c D ⟨i, by omega⟩ = c i := by
    intro c D i
    simp only [E, dif_pos i.isLt]
  have hEt : ∀ (c : Fin s → ℂ) (D : Fin (r - s) → ℂ) (i : Fin (r - s)),
      E c D (shiftEmb s r hs i) = D i := by
    intro c D i
    have hn : ¬ ((shiftEmb s r hs i : Fin r) : ℕ) < s := by simp only [shiftEmb]; omega
    simp only [E, dif_neg hn]
    congr 1
    apply Fin.ext
    simp only [shiftEmb]
    omega
  have hnz : ∀ (c : Fin s → ℂ) (D : Fin (r - s) → ℂ), (∀ i, c i ≠ 0) → (∀ i, D i ≠ 0) →
      ∀ i, E c D i ≠ 0 := by
    intro c D hc hD i
    simp only [E]
    split_ifs
    · exact hc _
    · exact hD _
  refine (StageENormalize.EssentiallyEqual.compCols_iff ρ).mp ?_
  refine StageE8LiftBlocks.essentiallyEqual_of_block_columns hs he' hτ hdisj σh
    (E c₁ D₁) (E c₂ D₂) (E c₃ D₃) (hnz _ _ hc₁ hD₁) (hnz _ _ hc₂ hD₂) (hnz _ _ hc₃ hD₃)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    simp only [E]
    split_ifs
    · exact hcprod _
    · exact hprod _
  · intro j i; rw [hEt]; exact ht₁ j i
  · intro k i; rw [hEt]; exact ht₂ k i
  · intro l i; rw [hEt]; exact ht₃ l i
  · intro j i; rw [hEb]; exact hb₁ j i
  · intro k i; rw [hEb]; exact hb₂ k i
  · intro l i; rw [hEb]; exact hb₃ l i

#print axioms not_deletedBlockMatchLiteral
#print axioms deleted_block_match
#print axioms lift_trimmed_assembled
#print axioms StageE8LiftData.tail_match
#print axioms StageE8LiftBlocks.essentiallyEqual_of_block_columns
#print axioms StageENormalize.EssentiallyEqual.compCols_iff

end Kruskal.StageE8LiftAssemble
