import Kruskal.Lemma1ZeroFree
import Kruskal.IndexSetCase0

/-!
# Stage D9: Lemma 1 for modes 2 and 3

One permutation `σ`, built from the `M₃`/`N₃` label fibres (`label c N₃ (σ i) = label c M₃ i`),
serves all three modes.

Correction to the brief: the non-zero-column hypothesis `hnz : ∀ i, M₃.col i ≠ 0` is needed for
mode 3 (`exists_perm_third_false_without_hnz`), and is used for modes 1/2 to obtain `c`.
Not imported by `Kruskal.lean`.
-/

open Matrix BigOperators

namespace Kruskal.StageD9

open StageD3

/-- The common permutation: it carries `M₃`-label fibres to `N₃`-label fibres. -/
theorem exists_label_perm {κ₁ κ₂ κ₃ r : ℕ} {M₁ : Matrix (Fin κ₁) (Fin r) ℂ}
    {M₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {N₂ : Matrix (Fin κ₂) (Fin r) ℂ}
    {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (hM₁ : LinearIndependent ℂ M₁.col) (hM₂ : LinearIndependent ℂ M₂.col)
    (heq : triple M₁ M₂ M₃ = triple N₁ N₂ N₃) (c : Fin κ₃ → ℂ)
    (hc : ∀ i, matVec c M₃ i ≠ 0) :
    ∃ σ : Equiv.Perm (Fin r), ∀ i, StageD.label c N₃ (σ i) = StageD.label c M₃ i := by
  classical
  have hN₁ := (StageD3B.linearIndependent_first hM₁ hM₂ heq c hc).1
  obtain ⟨-, hcard⟩ := StageD.fiber_span_eq hM₁ hN₁ (fun x => span_fiber_le heq hM₂ hN₁ c hc x)
  exact StageD.exists_perm_of_fiber_card hcard

/-- `σ` maps the `M₃`-fibre of `j` onto the `N₃`-fibre with the same label. -/
theorem image_fiber {κ₃ r : ℕ} {M₃ N₃ : Matrix (Fin κ₃) (Fin r) ℂ} {c : Fin κ₃ → ℂ}
    {σ : Equiv.Perm (Fin r)} (hσ : ∀ i, StageD.label c N₃ (σ i) = StageD.label c M₃ i)
    (j : Fin r) :
    σ '' {i | StageD.label c M₃ j = StageD.label c M₃ i} =
      {k | StageD.label c N₃ k = StageD.label c M₃ j} := by
  ext k
  constructor
  · rintro ⟨i, hi, rfl⟩
    show StageD.label c N₃ (σ i) = _
    rw [hσ]; exact hi.symm
  · intro hk
    refine ⟨σ.symm k, ?_, σ.apply_symm_apply k⟩
    show _ = StageD.label c M₃ (σ.symm k)
    rw [← hσ (σ.symm k), σ.apply_symm_apply]; exact hk.symm

/-- Mode-1 span equality for any label-matching `σ`. -/
theorem mode1_of_label_perm {κ₁ κ₂ κ₃ r : ℕ} {M₁ : Matrix (Fin κ₁) (Fin r) ℂ}
    {M₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {N₂ : Matrix (Fin κ₂) (Fin r) ℂ}
    {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (hM₁ : LinearIndependent ℂ M₁.col) (hM₂ : LinearIndependent ℂ M₂.col)
    (heq : triple M₁ M₂ M₃ = triple N₁ N₂ N₃) (c : Fin κ₃ → ℂ)
    (hc : ∀ i, matVec c M₃ i ≠ 0) {σ : Equiv.Perm (Fin r)}
    (hσ : ∀ i, StageD.label c N₃ (σ i) = StageD.label c M₃ i) :
    ∀ I : Set (Fin r), Maximal (StageD.IsLine M₃.col) I →
      Submodule.span ℂ (M₁.col '' I) = Submodule.span ℂ (N₁.col '' (σ '' I)) := by
  have hN₁ := (StageD3B.linearIndependent_first hM₁ hM₂ heq c hc).1
  have hN₂ := (StageD3B.linearIndependent_second hM₁ hM₂ heq c hc).1
  have hcN := StageD3C.matVec_c_N₃_ne_zero hM₁ hM₂ heq c hc
  intro I hI
  obtain ⟨j, rfl⟩ := (StageD.maximal_isLine_iff hc I).1 hI
  rw [image_fiber hσ j]
  have h1 : {i | StageD.label c M₃ j = StageD.label c M₃ i} =
      {i | StageD.label c M₃ i = StageD.label c M₃ j} := by
    ext i; exact eq_comm
  rw [h1]
  exact le_antisymm (span_fiber_le heq hM₂ hN₁ c hc _) (span_fiber_le heq.symm hN₂ hM₁ c hcN _)

/-- H1, with the label-matching `σ` (so it is the same `σ` as mode 1). -/
theorem mode2_of_label_perm {κ₁ κ₂ κ₃ r : ℕ} {M₁ : Matrix (Fin κ₁) (Fin r) ℂ}
    {M₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {N₂ : Matrix (Fin κ₂) (Fin r) ℂ}
    {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (hM₁ : LinearIndependent ℂ M₁.col) (hM₂ : LinearIndependent ℂ M₂.col)
    (heq : triple M₁ M₂ M₃ = triple N₁ N₂ N₃) (c : Fin κ₃ → ℂ)
    (hc : ∀ i, matVec c M₃ i ≠ 0) {σ : Equiv.Perm (Fin r)}
    (hσ : ∀ i, StageD.label c N₃ (σ i) = StageD.label c M₃ i) :
    ∀ I : Set (Fin r), Maximal (StageD.IsLine M₃.col) I →
      Submodule.span ℂ (M₂.col '' I) = Submodule.span ℂ (N₂.col '' (σ '' I)) :=
  mode1_of_label_perm hM₂ hM₁ (StageD8.triple_swap_eq heq) c hc hσ

/-- H1: Lemma 1, mode 2.  Needs `hnz` (to obtain `c`). -/
theorem lemma1_mode2 {κ₁ κ₂ κ₃ r : ℕ} {M₁ : Matrix (Fin κ₁) (Fin r) ℂ}
    {M₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {N₂ : Matrix (Fin κ₂) (Fin r) ℂ}
    {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (hM₁ : LinearIndependent ℂ M₁.col) (hM₂ : LinearIndependent ℂ M₂.col)
    (hnz : ∀ i, M₃.col i ≠ 0)
    (heq : triple M₁ M₂ M₃ = triple N₁ N₂ N₃) :
    ∃ σ : Equiv.Perm (Fin r), ∀ I : Set (Fin r), Maximal (StageD.IsLine M₃.col) I →
      Submodule.span ℂ (M₂.col '' I) = Submodule.span ℂ (N₂.col '' (σ '' I)) := by
  obtain ⟨c, hc⟩ := Hyperplane.exists_contract_ne_zero M₃ hnz
  exact StageD3C.lemma1_mode1' hM₂ hM₁ (StageD8.triple_swap_eq heq) c hc

/-- Mode 3 for any label-matching `σ`. -/
theorem mode3_of_label_perm {κ₃ r : ℕ} {M₃ N₃ : Matrix (Fin κ₃) (Fin r) ℂ} {c : Fin κ₃ → ℂ}
    (hc : ∀ i, matVec c M₃ i ≠ 0) (hcN : ∀ i, matVec c N₃ i ≠ 0) {σ : Equiv.Perm (Fin r)}
    (hσ : ∀ i, StageD.label c N₃ (σ i) = StageD.label c M₃ i) (i : Fin r) :
    ∃ t : ℂ, t ≠ 0 ∧ N₃.col (σ i) = t • M₃.col i := by
  refine ⟨matVec c N₃ (σ i) * (matVec c M₃ i)⁻¹,
    mul_ne_zero (hcN (σ i)) (inv_ne_zero (hc i)), ?_⟩
  have h := hσ i
  unfold StageD.label at h
  rw [mul_smul, ← h, smul_smul, mul_inv_cancel₀ (hcN (σ i)), one_smul]

/-- H2: Lemma 1, mode 3 (proportional third-mode columns). -/
theorem exists_perm_third {κ₁ κ₂ κ₃ r : ℕ} {M₁ : Matrix (Fin κ₁) (Fin r) ℂ}
    {M₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {N₂ : Matrix (Fin κ₂) (Fin r) ℂ}
    {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (hM₁ : LinearIndependent ℂ M₁.col) (hM₂ : LinearIndependent ℂ M₂.col)
    (hnz : ∀ i, M₃.col i ≠ 0)
    (heq : triple M₁ M₂ M₃ = triple N₁ N₂ N₃) :
    ∃ σ : Equiv.Perm (Fin r), ∀ i : Fin r,
      ∃ t : ℂ, t ≠ 0 ∧ N₃.col (σ i) = t • M₃.col i := by
  obtain ⟨c, hc⟩ := Hyperplane.exists_contract_ne_zero M₃ hnz
  obtain ⟨σ, hσ⟩ := exists_label_perm hM₁ hM₂ heq c hc
  exact ⟨σ, mode3_of_label_perm hc (StageD3C.matVec_c_N₃_ne_zero hM₁ hM₂ heq c hc) hσ⟩

/-- `hnz` cannot be dropped from `exists_perm_third` (brief's statement without it is false):
`r = 1`, `M₁ = M₂ = 1`, `M₃ = 0`, `N₁ = 0`, `N₂ = N₃ = 1`; both triples vanish. -/
theorem exists_perm_third_false_without_hnz :
    ¬ (∀ (M₁ M₂ M₃ N₁ N₂ N₃ : Matrix (Fin 1) (Fin 1) ℂ),
        LinearIndependent ℂ M₁.col → LinearIndependent ℂ M₂.col →
        triple M₁ M₂ M₃ = triple N₁ N₂ N₃ →
        ∃ σ : Equiv.Perm (Fin 1), ∀ i : Fin 1,
          ∃ t : ℂ, t ≠ 0 ∧ N₃.col (σ i) = t • M₃.col i) := by
  intro H
  have hli : LinearIndependent ℂ (1 : Matrix (Fin 1) (Fin 1) ℂ).col := by
    have : (1 : Matrix (Fin 1) (Fin 1) ℂ).col = fun i => Pi.single i 1 := by
      funext i j; fin_cases i; fin_cases j; simp
    rw [this]
    convert (Pi.basisFun ℂ (Fin 1)).linearIndependent using 1
    funext i; simp
  obtain ⟨σ, hσ⟩ := H 1 1 0 0 1 1 hli hli (by funext j k l; simp [triple])
  obtain ⟨t, -, ht⟩ := hσ 0
  have := congrFun ht 0
  rw [Subsingleton.elim (σ 0) 0] at this
  simp at this

/-- H3: all three modes, with a **single** permutation. -/
theorem lemma1_all_modes {κ₁ κ₂ κ₃ r : ℕ} {M₁ : Matrix (Fin κ₁) (Fin r) ℂ}
    {M₂ : Matrix (Fin κ₂) (Fin r) ℂ} {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {N₂ : Matrix (Fin κ₂) (Fin r) ℂ}
    {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (hM₁ : LinearIndependent ℂ M₁.col) (hM₂ : LinearIndependent ℂ M₂.col)
    (hnz : ∀ i, M₃.col i ≠ 0) (heq : triple M₁ M₂ M₃ = triple N₁ N₂ N₃) :
    ∃ σ : Equiv.Perm (Fin r),
      (∀ I : Set (Fin r), Maximal (StageD.IsLine M₃.col) I →
        Submodule.span ℂ (M₁.col '' I) = Submodule.span ℂ (N₁.col '' (σ '' I))) ∧
      (∀ I : Set (Fin r), Maximal (StageD.IsLine M₃.col) I →
        Submodule.span ℂ (M₂.col '' I) = Submodule.span ℂ (N₂.col '' (σ '' I))) ∧
      (∀ i, ∃ t : ℂ, t ≠ 0 ∧ N₃.col (σ i) = t • M₃.col i) := by
  obtain ⟨c, hc⟩ := Hyperplane.exists_contract_ne_zero M₃ hnz
  obtain ⟨σ, hσ⟩ := exists_label_perm hM₁ hM₂ heq c hc
  exact ⟨σ, mode1_of_label_perm hM₁ hM₂ heq c hc hσ, mode2_of_label_perm hM₁ hM₂ heq c hc hσ,
    mode3_of_label_perm hc (StageD3C.matVec_c_N₃_ne_zero hM₁ hM₂ heq c hc) hσ⟩

end Kruskal.StageD9
