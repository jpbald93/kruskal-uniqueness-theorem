import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Data.Complex.Basic

/-!
# Stage D10I: coefficient-separation lemma (abstract eq. (4)-(5) swap)

Pure linear algebra over `ℂ`: two decompositions of the same vector, plus variation
over the index set `S`, force the `S`-part of the coefficients to vanish.
-/

namespace Kruskal.StageD10I

/-- Uniqueness of coefficients: a combination supported in an independent family `T`
that sums to zero has zero coefficients. -/
theorem lc_eq_zero_of_support_subset {ι V : Type*} [AddCommGroup V] [Module ℂ V]
    {v : ι → V} {T : Set ι} (hv : LinearIndependent ℂ (fun i : T => v i))
    {l : ι →₀ ℂ} (hl : ↑l.support ⊆ T) (h : Finsupp.linearCombination ℂ v l = 0) :
    l = 0 := by
  have hT : LinearIndepOn ℂ v T := linearIndependent_comp_subtype_iff.1 hv
  exact linearIndepOn_iff.1 hT l ((Finsupp.mem_supported ℂ l).2 hl) h

/-- The separation lemma (abstract content of Rhodes' eq. (4)-(5) swap). -/
theorem mem_span_of_forall_mem_sup {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V]
    [Module ℂ V]
    {v : ι → V} {I S : Finset ι}
    (hIS : Disjoint I S)
    (hid : ∀ q : ι,
      LinearIndependent ℂ (fun i : {i : ι // i ∈ (I ∪ S ∪ {q} : Finset ι)} => v i))
    {x : V}
    (hx : x ∈ Submodule.span ℂ (v '' ((I ∪ S : Finset ι) : Set ι)))
    (hp : ∀ p ∈ S, ∃ q : ι, q ≠ p ∧
      x ∈ Submodule.span ℂ (v '' (((I ∪ (S.erase p)) ∪ {q} : Finset ι) : Set ι))) :
    x ∈ Submodule.span ℂ (v '' (I : Set ι)) := by
  -- Step 1
  obtain ⟨l, hlS, hlx⟩ := (Finsupp.mem_span_image_iff_linearCombination ℂ).1 hx
  rw [Finsupp.mem_supported] at hlS
  -- Steps 2-4: `l p = 0` for every `p ∈ S`
  have hzero : ∀ p ∈ S, l p = 0 := by
    intro p hpS
    obtain ⟨q, hqp, hxq⟩ := hp p hpS
    obtain ⟨lp, hlpS, hlpx⟩ := (Finsupp.mem_span_image_iff_linearCombination ℂ).1 hxq
    rw [Finsupp.mem_supported] at hlpS
    -- Step 3: `l = lp`
    have hsub1 : (I ∪ S : Finset ι) ⊆ I ∪ S ∪ {q} := Finset.subset_union_left
    have hsub2 : (I ∪ S.erase p ∪ {q} : Finset ι) ⊆ I ∪ S ∪ {q} :=
      Finset.union_subset_union
        (Finset.union_subset_union (le_refl I) (Finset.erase_subset p S)) (le_refl _)
    have hsupp : ↑(l - lp).support ⊆ ((I ∪ S ∪ {q} : Finset ι) : Set ι) := by
      intro a ha
      have ha' := Finsupp.support_sub ha
      rcases Finset.mem_union.1 ha' with h1 | h2
      · exact Finset.mem_coe.2 (hsub1 (Finset.mem_coe.1 (hlS h1)))
      · exact Finset.mem_coe.2 (hsub2 (Finset.mem_coe.1 (hlpS h2)))
    have hcomb : Finsupp.linearCombination ℂ v (l - lp) = 0 := by
      rw [map_sub, hlx, hlpx, sub_self]
    have heq : l = lp :=
      sub_eq_zero.1 (lc_eq_zero_of_support_subset (T := ((I ∪ S ∪ {q} : Finset ι) : Set ι))
        (hid q) hsupp hcomb)
    -- Step 4: `p ∉ supp lp`
    have hpn : p ∉ (I ∪ S.erase p ∪ {q} : Finset ι) := by
      simp only [Finset.mem_union, Finset.mem_singleton, not_or]
      refine ⟨⟨fun hpI => Finset.disjoint_left.1 hIS hpI hpS, Finset.notMem_erase p S⟩,
        fun h => hqp h.symm⟩
    have : p ∉ lp.support := fun h => hpn (Finset.mem_coe.1 (hlpS h))
    rw [heq]
    exact Finsupp.notMem_support_iff.1 this
  -- Step 5
  refine (Finsupp.mem_span_image_iff_linearCombination ℂ).2 ⟨l, ?_, hlx⟩
  rw [Finsupp.mem_supported]
  intro a ha
  have haIS := Finset.mem_coe.1 (hlS ha)
  rcases Finset.mem_union.1 haIS with hI | hS
  · exact Finset.mem_coe.2 hI
  · exact absurd (hzero a hS) (Finsupp.mem_support_iff.1 (Finset.mem_coe.1 ha))

#print axioms lc_eq_zero_of_support_subset
#print axioms mem_span_of_forall_mem_sup

end Kruskal.StageD10I
