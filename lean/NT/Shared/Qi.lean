import Mathlib

open scoped BigOperators

namespace Qi

abbrev RealTensor (m n : ℕ) := (Fin m → Fin n) → ℝ

/-- Supersymmetry under arbitrary permutations of all tensor slots. -/
def Supersymmetric {m n : ℕ} (A : RealTensor m n) : Prop :=
  ∀ (p : Equiv.Perm (Fin m)) (i : Fin m → Fin n), A (i ∘ p) = A i

/-- Qi's contraction Ax^k with its first slot left free. -/
noncomputable def contraction {k n : ℕ} (K : Type*) [CommRing K] [Algebra ℝ K]
    (A : RealTensor (k+1) n) (x : Fin n → K) (i : Fin n) : K :=
  ∑ j : Fin k → Fin n, algebraMap ℝ K (A (Fin.cons i j)) * ∏ t, x (j t)

def EigenEq {k n : ℕ} (K : Type*) [CommRing K] [Algebra ℝ K]
    (A : RealTensor (k+1) n) (x : Fin n → K) (l : K) : Prop :=
  ∀ i, contraction K A x i = l * x i ^ k

def Eigenvector {k n : ℕ} (K : Type*) [CommRing K] [Algebra ℝ K]
    (A : RealTensor (k+1) n) (x : Fin n → K) : Prop :=
  x ≠ 0 ∧ ∃ l, EigenEq K A x l

end Qi
