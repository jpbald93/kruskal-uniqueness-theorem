import Kruskal.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push

/-!
# Stage D1: a vector avoiding finitely many hyperplanes

Over `ℂ` (an infinite field), finitely many non-zero vectors admit a single vector
that is not orthogonal (w.r.t. the bilinear pairing `∑ j, c j * v j`) to any of them.
-/

open Finset

namespace Kruskal.Hyperplane

instance : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective

/-- Finset version, proved by induction on the finset. -/
theorem exists_not_orthogonal_finset {κ r : ℕ} (v : Fin r → Fin κ → ℂ)
    (hv : ∀ i, v i ≠ 0) (s : Finset (Fin r)) :
    ∃ c : Fin κ → ℂ, ∀ i ∈ s, ∑ j, c j * v i j ≠ 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨c₀, hc₀⟩ := ih
    obtain ⟨j₀, hj₀⟩ : ∃ j, v a j ≠ 0 := by
      by_contra h
      push Not at h
      exact hv a (funext h)
    set d : Fin κ → ℂ := Pi.single j₀ 1 with hd_def
    have hd : ∑ j, d j * v a j ≠ 0 := by
      simp [d, Pi.single_apply, hj₀]
    let g : Fin r → ℂ := fun i => -(∑ j, c₀ j * v i j) / (∑ j, d j * v i j)
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (Finset.univ.image g)
    refine ⟨c₀ + t • d, ?_⟩
    intro i hi
    have key : ∑ j, (c₀ + t • d) j * v i j
        = (∑ j, c₀ j * v i j) + t * ∑ j, d j * v i j := by
      simp [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    rw [key]
    intro h0
    by_cases hdi : ∑ j, d j * v i j = 0
    · rw [hdi, mul_zero, add_zero] at h0
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hd hdi
      · exact hc₀ i hi h0
    · apply ht
      refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
      show -(∑ j, c₀ j * v i j) / (∑ j, d j * v i j) = t
      rw [eq_comm, eq_div_iff hdi]
      linear_combination h0

theorem exists_not_orthogonal {κ r : ℕ} (v : Fin r → Fin κ → ℂ)
    (hv : ∀ i, v i ≠ 0) :
    ∃ c : Fin κ → ℂ, ∀ i, ∑ j, c j * v i j ≠ 0 := by
  obtain ⟨c, hc⟩ := exists_not_orthogonal_finset v hv Finset.univ
  exact ⟨c, fun i => hc i (Finset.mem_univ i)⟩

theorem exists_contract_ne_zero {κ r : ℕ} (M : Matrix (Fin κ) (Fin r) ℂ)
    (hM : ∀ i, M.col i ≠ 0) :
    ∃ c : Fin κ → ℂ, ∀ i, ∑ j, c j * M j i ≠ 0 := by
  obtain ⟨c, hc⟩ := exists_not_orthogonal (fun i j => M j i) (fun i => by
    intro h
    apply hM i
    funext j
    exact congrFun h j)
  exact ⟨c, hc⟩

end Kruskal.Hyperplane
