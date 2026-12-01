import Kruskal.SwapCore
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Stage D10f: two more abstract lemmas for the swap (no matrices)

Pure linear algebra over an arbitrary `ℂ`-vector space.

Note: Lemma 2 as originally briefed (only `A ⊓ ⨆ X = ⊥`) is false — see
`le_of_forall_le_sup_original_false`. The general true statement is `le_sup_iInf_of_forall_le_sup`
(`C ≤ A ⊔ ⨅ i, X i`); `le_of_forall_le_sup` adds the hypothesis `⨅ i, X i = ⊥`.
-/

namespace Kruskal.SwapCore2

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- **Lemma 1.** The paper's eq. (5) step. `x` is in the span of the family over `S`, and also in
the span over `(S.erase p) ∪ {q}` for every `p ∈ S`; with `q ∉ S` and the family independent,
`x = 0`. -/
theorem eq_zero_of_mem_span_of_forall_mem_span_erase_insert {ι : Type*} [DecidableEq ι]
    {v : ι → V} (hv : LinearIndependent ℂ v) {S : Finset ι} {q : ι} (hq : q ∉ S) {x : V}
    (hS : x ∈ Submodule.span ℂ (v '' (S : Set ι)))
    (h : ∀ p ∈ S, x ∈ Submodule.span ℂ (v '' ((insert q (S.erase p) : Finset ι) : Set ι))) :
    x = 0 := by
  obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination _).mp hS
  have hl0 : l = 0 := by
    ext p
    by_cases hp : p ∈ S
    · obtain ⟨l', hl', hEq⟩ := (Finsupp.mem_span_image_iff_linearCombination _).mp (h p hp)
      have : l' = l := hv.finsuppLinearCombination_injective hEq
      subst this
      by_contra hne
      have hmem := hl' (Finsupp.mem_support_iff.mpr hne)
      have hpq : p ≠ q := fun hpq => hq (hpq ▸ hp)
      simp [hpq] at hmem
    · by_contra hne
      exact hp (hl (Finsupp.mem_support_iff.mpr hne))
  simp [hl0]

/-- **Lemma 2 (general form).** If `C ≤ A ⊔ X i` for every `i` and `A ⊓ ⨆ X = ⊥`, then
`C ≤ A ⊔ ⨅ i, X i`: the `A`-parts of the decompositions all agree, hence so do the `X`-parts,
which therefore lie in every `X i`. -/
theorem le_sup_iInf_of_forall_le_sup {ι : Type*} {A : Submodule ℂ V} {X : ι → Submodule ℂ V}
    {C : Submodule ℂ V} (hA : A ⊓ (⨆ i, X i) = ⊥) (h : ∀ i, C ≤ A ⊔ X i) :
    C ≤ A ⊔ ⨅ i, X i := by
  intro c hc
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · simp [iInf_of_empty]
  obtain ⟨a, ha, x, hx, hax⟩ := Submodule.mem_sup.mp (h i₀ hc)
  refine Submodule.mem_sup.mpr ⟨a, ha, x, ?_, hax⟩
  rw [Submodule.mem_iInf]
  intro i
  obtain ⟨a', ha', x', hx', hax'⟩ := Submodule.mem_sup.mp (h i hc)
  have hdiff : a - a' = x' - x := by
    rw [sub_eq_sub_iff_add_eq_add, hax, add_comm x' a', hax']
  have hmem : a - a' ∈ A ⊓ (⨆ i, X i) := by
    refine ⟨A.sub_mem ha ha', ?_⟩
    rw [hdiff]
    exact Submodule.sub_mem _ (Submodule.mem_iSup_of_mem i hx') (Submodule.mem_iSup_of_mem i₀ hx)
  rw [hA, Submodule.mem_bot, hdiff, sub_eq_zero] at hmem
  exact hmem ▸ hx'

/-- **Lemma 2.** If a submodule `C` sits inside `A ⊔ X i` for every `i`, `A` meets the supremum
of all `X i` trivially, **and the `X i` have trivial common intersection** (hypothesis `hX`,
added: without it the statement is false, see `le_of_forall_le_sup_original_false`), then
`C ≤ A`. No `Nonempty ι` is needed. -/
theorem le_of_forall_le_sup {ι : Type*} {A : Submodule ℂ V} {X : ι → Submodule ℂ V}
    {C : Submodule ℂ V} (hA : A ⊓ (⨆ i, X i) = ⊥) (hX : (⨅ i, X i) = ⊥)
    (h : ∀ i, C ≤ A ⊔ X i) : C ≤ A := by
  have := le_sup_iInf_of_forall_le_sup hA h
  rwa [hX, sup_bot_eq] at this

/-- The originally briefed Lemma 2 (without `hX`) is false, even for a one-element index type:
`A = ⊥`, `X = ⊤`, `C = ⊤` in `V = ℂ`. -/
theorem le_of_forall_le_sup_original_false :
    ¬ ∀ (A : Submodule ℂ ℂ) (X : Unit → Submodule ℂ ℂ) (C : Submodule ℂ ℂ),
      A ⊓ (⨆ i, X i) = ⊥ → (∀ i, C ≤ A ⊔ X i) → C ≤ A := by
  intro H
  have h1 := H ⊥ (fun _ => ⊤) ⊤ (by simp) (fun _ => by simp)
  have h2 : (1 : ℂ) ∈ (⊥ : Submodule ℂ ℂ) := h1 Submodule.mem_top
  simp at h2

end Kruskal.SwapCore2
