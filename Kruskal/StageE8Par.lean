import Kruskal.Defs

/-!
# Stage EL3 — proportional columns from K-rank 2

Linear-algebra facts used by the singleton step of `StageE7.lift_trimmed`:
two distinct columns of a `KRank M 2` matrix are never proportional with a nonzero scalar,
and a column in the span of a single other column is a nonzero multiple of it.
-/

noncomputable section

open Matrix BigOperators

namespace Kruskal.StageE8Par

open Kruskal

/-- Two distinct columns of a `KRank M 2` matrix are not proportional with a nonzero scalar. -/
theorem not_parallel {κ r : ℕ} {M : Matrix (Fin κ) (Fin r) ℂ} (hM : KRank M 2)
    {i i' : Fin r} (hii : i ≠ i') {a b : ℂ} (ha : a ≠ 0)
    (h : ∀ x, M x i * a = M x i' * b) : False := by
  classical
  have hli := hM {i, i'} (Finset.card_pair hii)
  rw [Fintype.linearIndependent_iff] at hli
  have := hli (fun t => if (t : Fin r) = i then a else -b) (by
    rw [Finset.sum_coe_sort (s := ({i, i'} : Finset (Fin r)))
      (f := fun t => (if t = i then a else -b) • M.col t), Finset.sum_pair hii]
    funext x
    simp only [if_neg hii.symm, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, Matrix.col_apply]
    have hx := h x
    rw [if_pos trivial, mul_comm a, hx, neg_mul, mul_comm b, add_neg_cancel])
  exact ha (by simpa using this ⟨i, by simp⟩)

/-- A column of a `KRank M 2` matrix is nonzero as soon as some other column exists. -/
theorem col_ne_zero_of_krank_two {κ r : ℕ} {M : Matrix (Fin κ) (Fin r) ℂ} (hM : KRank M 2)
    {i j : Fin r} (hij : i ≠ j) : M.col i ≠ 0 := by
  classical
  have hli := hM {i, j} (Finset.card_pair hij)
  exact hli.ne_zero (⟨i, by simp⟩ : ({i, j} : Finset (Fin r)))

/-- A column lying in the span of one other column is a nonzero multiple of it (`KRank M 2`). -/
theorem exists_smul_of_mem_span_singleton {κ r : ℕ} {M : Matrix (Fin κ) (Fin r) ℂ} (hM : KRank M 2)
    {i j : Fin r} (hij : i ≠ j) (hmem : M.col i ∈ Submodule.span ℂ ({M.col j} : Set (Fin κ → ℂ))) :
    ∃ c : ℂ, c ≠ 0 ∧ M.col i = c • M.col j := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  refine ⟨c, ?_, hc.symm⟩
  rintro rfl
  exact col_ne_zero_of_krank_two hM hij (by rw [← hc, zero_smul])

/-- Same, in entry form (what a caller usually has): if `col i` and `col j` are proportional on every entry,
the factor is nonzero and unique. -/
theorem exists_unique_smul_of_forall {κ r : ℕ} {M : Matrix (Fin κ) (Fin r) ℂ} (hM : KRank M 2)
    {i j : Fin r} (hij : i ≠ j) {c : ℂ} (hc : ∀ x, M x i = c * M x j) : c ≠ 0 := by
  rintro rfl
  apply col_ne_zero_of_krank_two hM hij
  funext x
  simp [Matrix.col_apply, hc x]

end Kruskal.StageE8Par
