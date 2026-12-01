import Kruskal.IndexSetCasePosLine
import Kruskal.Lemma1AllModes
import Kruskal.SwapCore

open Matrix BigOperators

namespace Kruskal.StageD10D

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
  sorry

end Kruskal.StageD10D
