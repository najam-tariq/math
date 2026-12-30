import Mathlib.Data.Int.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod

namespace Ouyang

/-- The sums of pairs from A × B that are not in the forbidden relation R. -/
def restrictedSumset (A B : Finset ℤ) (R : Finset (ℤ × ℤ)) : Finset ℤ :=
  ((A ×ˢ B).filter (fun ab => ab ∉ R)).image (fun ab => ab.1 + ab.2)

/-- The degree of b in the forbidden relation on the B side. -/
def rightDegree (A : Finset ℤ) (R : Finset (ℤ × ℤ)) (b : ℤ) : ℕ :=
  (A.filter (fun a => (a, b) ∈ R)).card

/-- Ouyang, arXiv:2503.09121v3, Conjecture 1.10 (the integer case).
The natural-number quotient in the conclusion is the floor of 5Δ/2. -/
def Conjecture110 : Prop :=
  ∀ (Δ : ℕ) (A B : Finset ℤ) (R : Finset (ℤ × ℤ)),
    1 ≤ Δ → A.Nonempty → B.Nonempty → B.card ≤ A.card →
    R ⊆ A ×ˢ B → (∀ b ∈ B, rightDegree A R b ≤ Δ) →
    ((restrictedSumset A B R).card : ℤ) ≥
      (A.card : ℤ) + (B.card : ℤ) - 1 - ((5 * Δ / 2 : ℕ) : ℤ)

end Ouyang
