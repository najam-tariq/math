/- Frozen reference for family 019. Keep separate from the candidate import graph. -/
import NT.Shared.KontsevichIntegrals.Coordinates
import NT.MathematicalPhysics.DiagonalPotentials.Normalization

namespace KontsevichPotential

open scoped NNReal

/-- Necessary instance of Kontsevich (1992), printed p. 12,
Conjecture 3.2: the first bilinear KdV identity would hold on every
positive diagonal parameter, in the potential times x = s₀, y = s₁/3,
with all higher potential times set to zero. -/
def DiagonalPotentialConjecture : Prop :=
  ∀ n : ℕ, 0 < n → ∀ lam : Fin n → ℝ≥0, (∀ i, 0 < lam i) →
    kdvResidual (matrixTau lam)=0

theorem diagonalPotentialConjecture_false : ¬ DiagonalPotentialConjecture := by
  intro h
  let lam : Fin 1 → ℝ≥0 := fun _ => 1
  have hl : ∀ i, 0 < lam i := fun _ => by simp [lam]
  exact matrix_not_kdv lam hl (h 1 (by decide) lam hl)

#print axioms diagonalPotentialConjecture_false

end KontsevichPotential
