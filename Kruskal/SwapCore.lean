import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Data.Complex.Basic

/-!
# Stage D10c: abstract linear algebra behind the eq. (4)-(5) swap

Pure linear algebra over an arbitrary `ℂ`-vector space; no `Kruskal.*` dependencies.
-/

namespace Kruskal.SwapCore

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- **Lemma 1.** If `x` is in the span of the family over `S` and also over `S.erase p` for every
`p ∈ S`, then `x = 0` — because its coefficients over an independent family are unique. -/
theorem eq_zero_of_mem_span_of_forall_erase {ι : Type*} [DecidableEq ι]
    {v : ι → V} (hv : LinearIndependent ℂ v) {S : Finset ι} {x : V}
    (hS : x ∈ Submodule.span ℂ (v '' (S : Set ι)))
    (h : ∀ p ∈ S, x ∈ Submodule.span ℂ (v '' ((S.erase p : Finset ι) : Set ι))) :
    x = 0 := by
  obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination _).mp hS
  have hl0 : l = 0 := by
    ext p
    by_cases hp : p ∈ S
    · obtain ⟨l', hl', hEq⟩ := (Finsupp.mem_span_image_iff_linearCombination _).mp (h p hp)
      have : l' = l := hv.finsuppLinearCombination_injective hEq
      subst this
      by_contra hne
      have := hl' (Finsupp.mem_support_iff.mpr hne)
      simp at this
    · by_contra hne
      exact hp (hl (Finsupp.mem_support_iff.mpr hne))
  simp [hl0]

/-- **Lemma 2.** A vector in two spans of disjoint pieces of an independent family is zero. -/
theorem eq_zero_of_mem_span_of_disjoint {ι : Type*} {v : ι → V}
    (hv : LinearIndependent ℂ v) {s t : Set ι} (hst : Disjoint s t) {x : V}
    (hs : x ∈ Submodule.span ℂ (v '' s)) (ht : x ∈ Submodule.span ℂ (v '' t)) :
    x = 0 :=
  Submodule.disjoint_def.mp (hv.disjoint_span_image hst) x hs ht

/-- **Lemma 3** (the paper's two decompositions). If `x = a + b = a' + b'` with `a, a' ∈ A`,
`b ∈ B`, `b' ∈ B'`, and `A` meets `B ⊔ B'` trivially, then `a = a'` and `b = b'`. -/
theorem eq_of_two_decompositions {A B B' : Submodule ℂ V}
    (hA : Disjoint A (B ⊔ B')) {x a a' b b' : V}
    (ha : a ∈ A) (ha' : a' ∈ A) (hb : b ∈ B) (hb' : b' ∈ B')
    (h₁ : x = a + b) (h₂ : x = a' + b') :
    a = a' ∧ b = b' := by
  have hdiff : a - a' = b' - b := by
    have : a + b = a' + b' := h₁ ▸ h₂
    rw [sub_eq_sub_iff_add_eq_add, this, add_comm b' a']
  have hmemA : a - a' ∈ A := A.sub_mem ha ha'
  have hmemB : a - a' ∈ B ⊔ B' := by
    rw [hdiff]
    exact (B ⊔ B').sub_mem (Submodule.mem_sup_right hb') (Submodule.mem_sup_left hb)
  have h0 : a - a' = 0 := Submodule.disjoint_def.mp hA _ hmemA hmemB
  have haa : a = a' := sub_eq_zero.mp h0
  refine ⟨haa, ?_⟩
  have : b' - b = 0 := hdiff ▸ h0
  exact (sub_eq_zero.mp this).symm

/-- **Lemma 4** (what Lemma 3 is for, in the form the case uses). Any `x` that decomposes both
ways against a common `A` (with `A` meeting `B ⊔ B'` trivially) lies in `A ⊔ (B ⊓ B')`. -/
theorem mem_sup_inf_of_two_decompositions {A B B' : Submodule ℂ V} {x : V}
    (hx : x ∈ A ⊔ B) (hx' : x ∈ A ⊔ B') (hA : Disjoint A (B ⊔ B')) :
    x ∈ A ⊔ (B ⊓ B') := by
  obtain ⟨a, ha, b, hb, h₁⟩ := Submodule.mem_sup.mp hx
  obtain ⟨a', ha', b', hb', h₂⟩ := Submodule.mem_sup.mp hx'
  obtain ⟨-, hbb⟩ := eq_of_two_decompositions hA ha ha' hb hb' h₁.symm h₂.symm
  rw [← h₁]
  exact Submodule.add_mem_sup ha ⟨hb, hbb ▸ hb'⟩

end Kruskal.SwapCore
