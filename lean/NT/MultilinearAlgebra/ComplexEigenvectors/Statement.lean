import NT.Shared.Qi

open scoped BigOperators

namespace Qi

/-- Conjecture 4, with order k+1 and dimension n both at least two.
The eigen-equation is (2), without an E-normalization. -/
def Conjecture4 : Prop :=
  ∀ k n : ℕ, 1 ≤ k → 2 ≤ n → ∀ A : RealTensor (k+1) n, Supersymmetric A →
    ∃ x : Fin n → (Fin n → ℂ), LinearIndependent ℂ x ∧ ∀ i, Eigenvector ℂ A (x i)

end Qi
