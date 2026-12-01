/-
Paper K — the two headline statements.

`corollary2` is Rhodes (2009) Corollary 2: Kruskal's theorem when two of the
three factors have full column rank (`type (r; 0, 0, r-2)`).
`kruskal_identifiability` is Rhodes Theorem 3, the general case.

Both are sorry-free: `kruskal_identifiability` is wired to
`StageE8Close.kruskal_general`, which rests only on `propext`, `Classical.choice`, `Quot.sound`.
-/
import Kruskal.Defs
import Kruskal.Corollary2
import Kruskal.StageE8Close

noncomputable section

open Matrix BigOperators

namespace Kruskal

/-- **Rhodes, Corollary 2.** Suppose `(M₁, M₂, M₃)` is of type `(r; 0, 0, r - 2)`
(`M₁, M₂` have full column rank, `M₃` has K-rank at least `2`), `N₁, N₂, N₃` are
matrices with `r` columns, and `[M₁,M₂,M₃] = [N₁,N₂,N₃]`. Then the two triples
are essentially equal: one common permutation of columns and invertible scalars
`D₁D₂D₃ = 1`. -/
theorem corollary2 {κ₁ κ₂ κ₃ r : ℕ} (hr : 2 ≤ r)
    (M₁ : Matrix (Fin κ₁) (Fin r) ℂ) (M₂ : Matrix (Fin κ₂) (Fin r) ℂ)
    (M₃ : Matrix (Fin κ₃) (Fin r) ℂ) (N₁ : Matrix (Fin κ₁) (Fin r) ℂ)
    (N₂ : Matrix (Fin κ₂) (Fin r) ℂ) (N₃ : Matrix (Fin κ₃) (Fin r) ℂ)
    (h : IsType M₁ M₂ M₃ 0 0 (r - 2))
    (heq : triple M₁ M₂ M₃ = triple N₁ N₂ N₃) :
    EssentiallyEqual M₁ M₂ M₃ N₁ N₂ N₃ :=
  corollary2_proof hr M₁ M₂ M₃ N₁ N₂ N₃ h heq

/-- **Kruskal's theorem** (Rhodes, Theorem 3). `(M₁,M₂,M₃)` of type
`(r; a₁,a₂,a₃)` with `a₁+a₂+a₃ ≤ r-2` and `[M₁,M₂,M₃] = [N₁,N₂,N₃]` implies the
two triples are essentially equal. This is Kruskal's condition
`(r-a₁)+(r-a₂)+(r-a₃) ≥ 2r+2` in Rhodes' parametrisation. -/
theorem kruskal_identifiability {κ₁ κ₂ κ₃ r a₁ a₂ a₃ : ℕ} (hr : 2 ≤ r)
    (M₁ : Matrix (Fin κ₁) (Fin r) ℂ) (M₂ : Matrix (Fin κ₂) (Fin r) ℂ)
    (M₃ : Matrix (Fin κ₃) (Fin r) ℂ) (N₁ : Matrix (Fin κ₁) (Fin r) ℂ)
    (N₂ : Matrix (Fin κ₂) (Fin r) ℂ) (N₃ : Matrix (Fin κ₃) (Fin r) ℂ)
    (h : IsType M₁ M₂ M₃ a₁ a₂ a₃) (hsum : a₁ + a₂ + a₃ ≤ r - 2)
    (heq : triple M₁ M₂ M₃ = triple N₁ N₂ N₃) :
    EssentiallyEqual M₁ M₂ M₃ N₁ N₂ N₃ :=
  StageE8Close.kruskal_general hr M₁ M₂ M₃ N₁ N₂ N₃ h hsum heq

end Kruskal

end
