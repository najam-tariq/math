import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Prime.Basic

namespace ErdosSelfridge

/-- All prime factors of d are strictly below the cutoff. -/
def SmoothBelow (k d : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ d → p < k

/-- a is the numerically largest k-smooth divisor of m. -/
def IsSmallPrimePart (k m a : ℕ) : Prop :=
  a ∣ m ∧ SmoothBelow k a ∧ ∀ d : ℕ, d ∣ m → SmoothBelow k d → d ≤ a

/-- Positions are numbered from zero, so position i denotes n+1+i. -/
def orderedPairs (k : ℕ) : Finset (Fin k × Fin k) :=
  Finset.univ.filter (fun ij => ij.1 ≤ ij.2)

/-- The proposed threshold at p. 301, using the nondecreasing-index convention. -/
def Threshold16 : Prop :=
  ∀ (n k : ℕ) (a : Fin k → ℕ),
    16 ≤ k → (∀ i : Fin k, IsSmallPrimePart k (n + 1 + i.val) (a i)) →
    ¬ Set.InjOn (fun ij : Fin k × Fin k => a ij.1 * a ij.2) (orderedPairs k : Set (Fin k × Fin k))

end ErdosSelfridge
