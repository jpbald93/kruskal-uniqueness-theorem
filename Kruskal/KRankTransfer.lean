import Kruskal.Relabel
import Kruskal.TripleMul

/-!
# Stage E3 — the K-rank transfer through `Π` and deletion

Rhodes, lines 208–216: if `ker Π = span M(J)` with `J` the first block of `s` columns and
`M` has K-rank `≥ k`, then `Π M` with the first `s` columns deleted has K-rank `≥ k - s`.

Deviation from the brief (same issue as Stage E2's `firstBlock_eq_range`): `Set.range (shiftEmb s r hs)`
is `{i | s ≤ i}`, the columns that *survive* deletion, i.e. the **complement** of the first block.
With the brief's hypothesis `(J : Set (Fin r)) = Set.range (shiftEmb s r hs)` every surviving
column lies in `span M(J) = ker Π`, so the conclusion is false; see
`not_deleteFirstCols_mulRow_ker_brief` (`r = 2, s = 1, k = 2, M = 1, P = diag(1,0), J = {1}`).
The landed hypothesis is `(J : Set (Fin r))ᶜ = Set.range (shiftEmb s r hs)`, exactly the form of
`StageE2.firstBlock_eq_range` (so `J = firstBlock s r` plugs in directly).
-/

noncomputable section

open Matrix BigOperators

namespace Kruskal.StageE3

open Kruskal

theorem KRank.deleteFirstCols_mulRow_ker {κ r k s : ℕ} (hs : s ≤ r) (P : Matrix (Fin κ) (Fin κ) ℂ)
    (M : Matrix (Fin κ) (Fin r) ℂ) (J : Finset (Fin r))
    (hJc : J.card = s) (hJran : (J : Set (Fin r))ᶜ = Set.range (shiftEmb s r hs))
    (hker : ∀ v : Fin κ → ℂ, P *ᵥ v = 0 ↔ v ∈ Submodule.span ℂ (M.col '' (J : Set (Fin r))))
    (hK : Kruskal.KRank M k) (hsk : s ≤ k) (_hkr : k ≤ r) :
    Kruskal.KRank (Kruskal.deleteFirstCols s hs (Kruskal.mulRow P M)) (k - s) := by
  classical
  intro S hS
  -- Step 1: the lifted index set
  set I' : Finset (Fin r) := S.image (shiftEmb s r hs) with hI'def
  have hI' : I'.card = k - s := by
    rw [Finset.card_image_of_injective _ (shiftEmb_injective s r hs), hS]
  have hdisj : Disjoint I' J := by
    rw [Finset.disjoint_left]
    intro a ha haJ
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    have : shiftEmb s r hs i ∈ (J : Set (Fin r))ᶜ := by rw [hJran]; exact ⟨i, rfl⟩
    exact this haJ
  -- Step 2: independence of `M` on `I' ∪ J`
  have hIJcard : (I' ∪ J).card = k := by
    rw [Finset.card_union_of_disjoint hdisj, hI', hJc]; omega
  have hLI : LinearIndependent ℂ (fun i : (I' ∪ J : Finset (Fin r)) => M.col (i : Fin r)) :=
    hK _ hIJcard
  -- the two spans meet trivially
  have himg : ∀ T : Finset (Fin r), T ⊆ I' ∪ J →
      (fun i : (I' ∪ J : Finset (Fin r)) => M.col (i : Fin r)) ''
        {i : (I' ∪ J : Finset (Fin r)) | (i : Fin r) ∈ T} = M.col '' (T : Set (Fin r)) := by
    intro T hT
    ext v
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j, hT hj⟩, hj, rfl⟩
  have hspan : Disjoint (Submodule.span ℂ (M.col '' (I' : Set (Fin r))))
      (Submodule.span ℂ (M.col '' (J : Set (Fin r)))) := by
    have h := hLI.disjoint_span_image
      (s := {i : (I' ∪ J : Finset (Fin r)) | (i : Fin r) ∈ I'})
      (t := {i : (I' ∪ J : Finset (Fin r)) | (i : Fin r) ∈ J}) (by
        rw [Set.disjoint_left]
        intro a ha hb
        exact Finset.disjoint_left.1 hdisj ha hb)
    rwa [himg I' Finset.subset_union_left, himg J Finset.subset_union_right] at h
  -- independence of `M` on the lifted columns, indexed by `S`
  let f : S → (I' ∪ J : Finset (Fin r)) := fun i =>
    ⟨shiftEmb s r hs i, Finset.mem_union_left _ (Finset.mem_image_of_mem _ i.2)⟩
  have hf : Function.Injective f := by
    intro a b hab
    exact Subtype.ext (shiftEmb_injective s r hs (congrArg Subtype.val hab))
  have hLS : LinearIndependent ℂ (fun i : S => M.col (shiftEmb s r hs i)) := hLI.comp f hf
  -- Step 3: the image is independent
  show LinearIndependent ℂ (fun i : S => (Kruskal.mulRow P M).col (shiftEmb s r hs i))
  rw [Fintype.linearIndependent_iff]
  intro g hg
  set x : Fin κ → ℂ := ∑ i : S, g i • M.col (shiftEmb s r hs i) with hx
  have hPx : P *ᵥ x = 0 := by
    rw [hx, Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul, ← StageE1.col_mulRow_eq]
    exact hg
  have hxJ : x ∈ Submodule.span ℂ (M.col '' (J : Set (Fin r))) := (hker x).1 hPx
  have hxI : x ∈ Submodule.span ℂ (M.col '' (I' : Set (Fin r))) := by
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨shiftEmb s r hs i, Finset.mem_coe.2 (Finset.mem_image_of_mem _ i.2), rfl⟩
  have hx0 : x = 0 := Submodule.disjoint_def.1 hspan x hxI hxJ
  exact Fintype.linearIndependent_iff.1 hLS g (hx ▸ hx0)

/-- Convenience form with `J` the literal first block `{0, …, s-1}` (Stage E2). -/
theorem KRank.deleteFirstCols_mulRow_ker_firstBlock {κ r k s : ℕ} (hs : s ≤ r)
    (P : Matrix (Fin κ) (Fin κ) ℂ) (M : Matrix (Fin κ) (Fin r) ℂ)
    (hker : ∀ v : Fin κ → ℂ,
      P *ᵥ v = 0 ↔ v ∈ Submodule.span ℂ (M.col '' (StageE2.firstBlock s r : Set (Fin r))))
    (hK : Kruskal.KRank M k) (hsk : s ≤ k) (hkr : k ≤ r) :
    Kruskal.KRank (Kruskal.deleteFirstCols s hs (Kruskal.mulRow P M)) (k - s) :=
  KRank.deleteFirstCols_mulRow_ker hs P M _ (StageE2.card_firstBlock hs)
    (StageE2.firstBlock_eq_range hs) hker hK hsk hkr

/-- The brief's literal hypothesis `(J : Set (Fin r)) = Set.range (shiftEmb s r hs)` makes the
statement false: `r = 2, s = 1, k = 2, M = 1, P = diag(1,0), J = {1}`. -/
theorem not_deleteFirstCols_mulRow_ker_brief :
    ¬ (∀ (κ r k s : ℕ) (hs : s ≤ r) (P : Matrix (Fin κ) (Fin κ) ℂ)
        (M : Matrix (Fin κ) (Fin r) ℂ) (J : Finset (Fin r)),
        J.card = s → (J : Set (Fin r)) = Set.range (shiftEmb s r hs) →
        (∀ v : Fin κ → ℂ, P *ᵥ v = 0 ↔ v ∈ Submodule.span ℂ (M.col '' (J : Set (Fin r)))) →
        Kruskal.KRank M k → s ≤ k → k ≤ r →
        Kruskal.KRank (Kruskal.deleteFirstCols s hs (Kruskal.mulRow P M)) (k - s)) := by
  intro h
  have hJran : (({1} : Finset (Fin 2)) : Set (Fin 2)) = Set.range (shiftEmb 1 2 (by omega)) := by
    ext i; simp only [Finset.coe_singleton, Set.mem_singleton_iff, Set.mem_range]; constructor
    · rintro rfl; exact ⟨0, rfl⟩
    · rintro ⟨j, rfl⟩; fin_cases j; rfl
  have hker : ∀ v : Fin 2 → ℂ, (Matrix.diagonal ![1, 0] : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v = 0 ↔
      v ∈ Submodule.span ℂ
        ((1 : Matrix (Fin 2) (Fin 2) ℂ).col '' (({1} : Finset (Fin 2)) : Set (Fin 2))) := by
    intro v
    simp only [Finset.coe_singleton, Set.image_singleton, Submodule.mem_span_singleton]
    constructor
    · intro h
      have h0 := congrFun h 0
      simp [Matrix.mulVec_diagonal] at h0
      refine ⟨v 1, ?_⟩
      funext a; fin_cases a <;> simp [h0]
    · rintro ⟨a, rfl⟩
      funext b; fin_cases b <;> simp [Matrix.mulVec_diagonal]
  have hK : KRank (1 : Matrix (Fin 2) (Fin 2) ℂ) 2 := by
    intro S hS
    have : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hS)
    subst this
    have : LinearIndependent ℂ (1 : Matrix (Fin 2) (Fin 2) ℂ).col := by
      convert (Pi.basisFun ℂ (Fin 2)).linearIndependent using 1
      funext i j; simp [Matrix.col, Matrix.one_apply, Pi.single_apply, eq_comm]
    exact this.comp _ Subtype.val_injective
  have hbad := h 2 2 2 1 (by omega) (Matrix.diagonal ![1, 0]) 1 {1} rfl hJran hker hK
    (by omega) le_rfl
  have hli := hbad Finset.univ (by simp)
  have hne := hli.ne_zero ⟨0, Finset.mem_univ _⟩
  apply hne
  funext a
  fin_cases a <;> simp [Kruskal.deleteFirstCols, compCols, shiftEmb, Kruskal.mulRow, Matrix.col]

#print axioms KRank.deleteFirstCols_mulRow_ker
#print axioms KRank.deleteFirstCols_mulRow_ker_firstBlock
#print axioms not_deleteFirstCols_mulRow_ker_brief

end Kruskal.StageE3
