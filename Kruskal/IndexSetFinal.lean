import Kruskal.IndexSetCasePos
import Kruskal.IndexSetAssembly

/-!
# Stage D12: the complete index-set claim of Theorem 3, fully proved

`exists_index_set_full` has exactly the hypotheses and conclusion of
`StageD.exists_index_set` (in `Kruskal/IndexSet.lean`).  It has the same case split as
`StageD11.exists_index_set_final`:

* `a₁ = 0`: `StageD8.exists_index_set_a1_zero` gives `SpanMatch M₂ N₂ a₂`;
* `1 ≤ a₁`: `StageD10.exists_index_set_casePos` gives `SpanMatch M₁ N₁ a₁`.

There are also two thin per-case wrappers, `exists_index_set_zero` and `exists_index_set_pos`.

Not imported by `Kruskal.lean`.
-/

open Matrix BigOperators

namespace Kruskal.StageD12

open StageD

/-- Case `a₁ = 0` of the index-set claim: mode 2 matches. -/
theorem exists_index_set_zero {κ₁ κ₂ κ₃ r a₁ a₂ a₃ : ℕ}
    {M₁ : Matrix (Fin κ₁) (Fin r) ℂ} {M₂ : Matrix (Fin κ₂) (Fin r) ℂ}
    {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {N₂ : Matrix (Fin κ₂) (Fin r) ℂ}
    {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (h : IsType M₁ M₂ M₃ a₁ a₂ a₃) (hsum : a₁ + a₂ + a₃ = r - 2)
    (h12 : a₁ ≤ a₂) (h23 : a₂ ≤ a₃) (ha₂ : 1 ≤ a₂)
    (heq : triple M₁ M₂ M₃ = triple N₁ N₂ N₃) (h0 : a₁ = 0) :
    StageD.SpanMatch M₂ N₂ a₂ := by
  subst h0
  have hsum' : a₂ + a₃ = r - 2 := by omega
  have ha₃ : 1 ≤ a₃ := by omega
  exact StageD8.exists_index_set_a1_zero h hsum' h23 ha₃ heq

/-- Case `1 ≤ a₁` of the index-set claim: mode 1 matches. -/
theorem exists_index_set_pos {κ₁ κ₂ κ₃ r a₁ a₂ a₃ : ℕ}
    {M₁ : Matrix (Fin κ₁) (Fin r) ℂ} {M₂ : Matrix (Fin κ₂) (Fin r) ℂ}
    {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {N₂ : Matrix (Fin κ₂) (Fin r) ℂ}
    {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (h : IsType M₁ M₂ M₃ a₁ a₂ a₃) (hsum : a₁ + a₂ + a₃ = r - 2)
    (h12 : a₁ ≤ a₂) (h23 : a₂ ≤ a₃) (ha₂ : 1 ≤ a₂)
    (heq : triple M₁ M₂ M₃ = triple N₁ N₂ N₃) (hpos : 1 ≤ a₁) :
    StageD.SpanMatch M₁ N₁ a₁ :=
  StageD10.exists_index_set_casePos h hsum h12 h23 ha₂ hpos heq

/-- The index-set claim of Theorem 3, eq. (1): same hypotheses and conclusion as
`StageD.exists_index_set`, fully proved. -/
theorem exists_index_set_full {κ₁ κ₂ κ₃ r a₁ a₂ a₃ : ℕ}
    {M₁ : Matrix (Fin κ₁) (Fin r) ℂ} {M₂ : Matrix (Fin κ₂) (Fin r) ℂ}
    {M₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    {N₁ : Matrix (Fin κ₁) (Fin r) ℂ} {N₂ : Matrix (Fin κ₂) (Fin r) ℂ}
    {N₃ : Matrix (Fin κ₃) (Fin r) ℂ}
    (h : IsType M₁ M₂ M₃ a₁ a₂ a₃) (hsum : a₁ + a₂ + a₃ = r - 2)
    (h12 : a₁ ≤ a₂) (h23 : a₂ ≤ a₃) (ha₂ : 1 ≤ a₂)
    (heq : triple M₁ M₂ M₃ = triple N₁ N₂ N₃) :
    StageD.SpanMatch M₁ N₁ a₁ ∨ StageD.SpanMatch M₂ N₂ a₂ ∨ StageD.SpanMatch M₃ N₃ a₃ := by
  rcases Nat.eq_zero_or_pos a₁ with h0 | hpos
  · subst h0
    have hsum' : a₂ + a₃ = r - 2 := by omega
    have ha₃ : 1 ≤ a₃ := by omega
    exact Or.inr (Or.inl (StageD8.exists_index_set_a1_zero h hsum' h23 ha₃ heq))
  · exact Or.inl (StageD10.exists_index_set_casePos h hsum h12 h23 ha₂ hpos heq)

end Kruskal.StageD12
