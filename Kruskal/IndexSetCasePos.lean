import Kruskal.IndexSetDecomp
import Kruskal.SpanSplit
import Kruskal.IndexSetCasePosData
import Kruskal.IndexSetSameSigma
import Kruskal.IndexSetSwapMod

/-!
# Stage D10K: the final swap — `StageD.SpanMatch M₁ N₁ a₁` in the case `a₁ ≥ 1`

Rhodes' eq. (4)-(5): assembly of the forward inclusion (via the coefficient-separation
lemma `StageD10I.mem_span_of_forall_mem_sup`) and a dimension count.

Not imported by `Kruskal.lean`.
-/

open Matrix BigOperators

namespace Kruskal.StageD10

open StageD6

theorem exists_index_set_casePos {κ₁ κ₂ κ₃ r a₁ a₂ a₃ : ℕ}
    {M₁ : Matrix (Fin κ₁) (Fin r) ℂ} {M₂ : Matrix (Fin κ₂) (Fin r) ℂ}
    {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {N₂ : Matrix (Fin κ₂) (Fin r) ℂ}
    {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (h : IsType M₁ M₂ M₃ a₁ a₂ a₃) (hsum : a₁ + a₂ + a₃ = r - 2)
    (h12 : a₁ ≤ a₂) (h23 : a₂ ≤ a₃) (ha₂ : 1 ≤ a₂) (ha : 1 ≤ a₁)
    (heq : triple M₁ M₂ M₃ = triple N₁ N₂ N₃) :
    StageD.SpanMatch M₁ N₁ a₁ := by
  classical
  -- Step 1: the data
  obtain ⟨P₁, P₂, P₃, S₁, S₂, T, U, σ₀, hS₁, hS₂, hd, hT, hTcard, hUcard, hLU, hN, hP₁, hP₂,
    hnz, hlines, hsmall⟩ :=
    StageD10G.exists_index_set_casePos_stage3 h hsum h12 h23 ha₂ ha heq
  obtain ⟨σ, c, hc, hPi₁, hswap⟩ :=
    StageD10E.two_sigma_relations h hsum h12 h23 ha₂ ha heq P₁ P₁ P₃ S₁ S₂ T U
      hP₁ hS₁ hS₂ hd hT hTcard hUcard hN hnz
  obtain ⟨I, hImax, h2I, hIle⟩ := hsmall
  -- Step 2: the index set
  set Jset : Set (Fin r) := (fun a : Fin T.card => (T.equivFin.symm a : Fin r)) '' I with hJset
  set Jf : Finset (Fin r) := Jset.toFinset with hJf
  have hJeq : Jset = (Jf : Set (Fin r)) := by simp [hJf]
  have hJcard : Jf.card = I.ncard := by
    rw [hJf, ← Set.ncard_eq_toFinset_card', hJset]
    exact Set.ncard_image_of_injective _ (fun a b hab => T.equivFin.symm.injective
      (Subtype.ext hab))
  have hIne : I.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    rintro rfl
    have h1 := hImax.1
    unfold StageD.IsLine at h1
    rw [Set.image_empty, Submodule.span_empty, finrank_bot] at h1
    exact absurd h1 (by norm_num)
  have hJ₁ : 1 ≤ Jf.card := by
    have : 0 < I.ncard := (Set.ncard_pos (Set.toFinite I)).2 hIne
    omega
  have hJle : Jf.card ≤ r - a₁ - 2 := by omega
  have hJrank : Jf.card ≤ r - a₁ := by omega
  have hJT : ∀ x ∈ Jf, x ∈ T := by
    intro x hx
    rw [← Finset.mem_coe, ← hJeq] at hx
    obtain ⟨a, -, rfl⟩ := hx
    exact (T.equivFin.symm a).2
  have hJdisj : Disjoint Jf S₁ := by
    rw [Finset.disjoint_left]
    intro x hx hxS
    have := hJT x hx
    rw [hT] at this
    simp [hxS] at this
  -- Step 3: independence of any `≤ r - a₁` columns of `M₁`
  have kindep : ∀ X : Finset (Fin r), X.card ≤ r - a₁ →
      LinearIndependent ℂ (fun i : X => M₁.col (i : Fin r)) := by
    intro X hX
    obtain ⟨Y, hXY, hYcard⟩ := Finset.exists_superset_card_eq (s := X) (n := r - a₁) hX
      (by simp)
    exact (h.1 Y hYcard).comp (fun i : X => (⟨i.1, hXY i.2⟩ : Y))
      (fun a b hab => Subtype.ext (by simpa using congrArg Subtype.val hab))
  have hid : ∀ q : Fin r, LinearIndependent ℂ
      (fun i : {i : Fin r // i ∈ (Jf ∪ S₁ ∪ {q} : Finset (Fin r))} => M₁.col i) := by
    intro q
    apply kindep
    have h1 := Finset.card_union_le (Jf ∪ S₁) {q}
    have h2 := Finset.card_union_le Jf S₁
    simp only [Finset.card_singleton] at h1
    omega
  -- Step 4: forward inclusion
  have hsup : ∀ A : Finset (Fin r), Submodule.span ℂ (M₁.col '' ((Jf ∪ A : Finset (Fin r)) :
      Set (Fin r))) = Submodule.span ℂ (M₁.col '' Jset) ⊔ Submodule.span ℂ (M₁.col '' (A :
      Set (Fin r))) := by
    intro A
    rw [Finset.coe_union, Set.image_union, Submodule.span_union, hJeq]
  have hmem : ∀ i : Fin T.card, i ∈ I →
      N₁.col ↑(U.equivFin.symm (σ i)) ∈ Submodule.span ℂ (M₁.col '' (Jf : Set (Fin r))) := by
    intro i hi
    refine StageD10I.mem_span_of_forall_mem_sup (v := M₁.col) (I := Jf) (S := S₁) hJdisj hid
      ?_ ?_
    · rw [hsup]
      exact StageD10J.n1_mem_sup (S := S₁) P₁ hP₁ (hPi₁ I hImax) hi
    · intro p hp
      obtain ⟨q, P₁', hq, hP₁', hPi₁'⟩ := hswap p hp
      refine ⟨q, fun hqp => Finset.disjoint_left.1 hd (hqp ▸ hp) hq, ?_⟩
      have hset : (Jf ∪ S₁.erase p ∪ {q} : Finset (Fin r)) = Jf ∪ insert q (S₁.erase p) := by
        ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [hset, hsup]
      exact StageD10J.n1_mem_sup P₁' hP₁' (hPi₁' I hImax) hi
  -- Step 5: the inclusion and the dimension count
  set Nset : Set (Fin r) :=
    (fun b : Fin U.card => (U.equivFin.symm b : Fin r)) '' (σ '' I) with hNset
  have hN_le : Submodule.span ℂ (N₁.col '' Nset)
      ≤ Submodule.span ℂ (M₁.col '' (Jf : Set (Fin r))) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨_, ⟨i, hi, rfl⟩, rfl⟩, rfl⟩
    exact hmem i hi
  have hMJ : Module.finrank ℂ (Submodule.span ℂ (M₁.col '' (Jf : Set (Fin r)))) = Jf.card := by
    have := finrank_span_eq_card (kindep Jf hJrank)
    rw [Fintype.card_coe] at this
    rw [← this, Set.image_eq_range]
    rfl
  have hindT : LinearIndependent ℂ (subCols (mulRow P₁ M₁) T).col := by
    have hdT : Disjoint S₁ T := by
      rw [Finset.disjoint_left]; intro x hx hxT
      rw [hT] at hxT; simp [hx] at hxT
    exact StageD7.indep_subCols T (StageD4.proj_cols_independent (a₁ := a₁) (a₂ := a₂) P₁ S₁ T
      h.1 hS₁ (by omega) hdT hP₁)
  have hA : Module.finrank ℂ (Submodule.span ℂ ((subCols (mulRow P₁ M₁) T).col '' I))
      = I.ncard := by
    have := finrank_span_eq_card (hindT.comp (Subtype.val : I → Fin T.card)
      Subtype.val_injective)
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at this
    rw [← this, Set.image_eq_range]
    rfl
  have hmapN : Submodule.span ℂ ((subCols (mulRow P₁ N₁) U).col '' (σ '' I))
      = (Submodule.span ℂ (N₁.col '' Nset)).map P₁.mulVecLin := by
    rw [← StageD7.span_mulRow_image, hNset]
    simp only [Set.image_image]
    rfl
  have hle1 : I.ncard ≤ Module.finrank ℂ (Submodule.span ℂ (N₁.col '' Nset)) := by
    rw [← hA, hPi₁ I hImax, hmapN]
    exact Submodule.finrank_map_le _ _
  have hle2 := Submodule.finrank_mono hN_le
  have hspan_eq : Submodule.span ℂ (N₁.col '' Nset)
      = Submodule.span ℂ (M₁.col '' (Jf : Set (Fin r))) :=
    Submodule.eq_of_le_of_finrank_eq hN_le (by omega)
  -- Step 6: finish
  obtain ⟨σp, hσp, -⟩ := exists_perm_extend T U σ
  have hσJ : σp '' (Jf : Set (Fin r)) = Nset := by
    rw [← hJeq, hJset, hNset, Set.image_image, Set.image_image]
    exact Set.image_congr (fun a _ => hσp a)
  exact ⟨Jf, σp, hJ₁, hJle, by rw [hσJ]; exact hspan_eq.symm⟩

end Kruskal.StageD10

#print axioms Kruskal.StageD10.exists_index_set_casePos
