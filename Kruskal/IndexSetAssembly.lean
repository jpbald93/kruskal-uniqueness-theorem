import Kruskal.IndexSetCase0

/-!
# Stage D11: assembling the index-set claim from its two cases

`exists_index_set_final` has exactly the hypotheses and conclusion of
`StageD.exists_index_set` (in `Kruskal/IndexSet.lean`) and splits on `a₁`:

* `a₁ = 0`: `StageD8.exists_index_set_a1_zero` gives `SpanMatch M₂ N₂ a₂` (mode 2);
* `1 ≤ a₁`: needs `StageD10.exists_index_set_casePos` (giving `SpanMatch M₁ N₁ a₁`).
  Stage D10 (`Kruskal/IndexSetCasePos.lean`) did not land, so this branch is the single
  `sorry` of this file.  Once D10 builds, add `import Kruskal.IndexSetCasePos` here and replace
  the `sorry` by `exact Or.inl (StageD10.exists_index_set_casePos h hsum h12 h23 ha₂ hpos heq)`.

## Stage F replacement recipe (for `Kruskal/IndexSet.lean`)

Add `import Kruskal.IndexSetAssembly` and make the body of `StageD.exists_index_set`

```
  exact StageD11.exists_index_set_final h hsum h12 h23 ha₂ heq
```

Caveat for Stage F: `Kruskal.IndexSetCase0` transitively imports `Kruskal.IndexSet`, so that
import would be cyclic.  Stage F must therefore either move `StageD.exists_index_set` out of
`Kruskal/IndexSet.lean` (e.g. into this file or a downstream one) or replace its uses by
`StageD11.exists_index_set_final` directly.

Not imported by `Kruskal.lean`.
-/

open Matrix BigOperators

namespace Kruskal.StageD11

open StageD

/-- The index-set claim of Theorem 3, eq. (1), assembled from the cases `a₁ = 0` and `a₁ ≥ 1`. -/
theorem exists_index_set_final {κ₁ κ₂ κ₃ r a₁ a₂ a₃ : ℕ}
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
  · -- SORRY: Stage D10 (IndexSetCasePos) did not land; needs StageD10.exists_index_set_casePos
    sorry

end Kruskal.StageD11
