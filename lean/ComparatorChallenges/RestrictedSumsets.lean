/- Frozen reference for family 058. Keep separate from the candidate import graph. -/
import NT.AdditiveCombinatorics.RestrictedSumsets.Statement

namespace Ouyang

def A : Finset ℤ := { -2, 0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 17 }
def B : Finset ℤ := { 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15 }

def keep (x : ℤ) : Prop := 2 ≤ x ∧ x ≤ 28 ∧ x ∉ ({7, 8, 22, 23} : Finset ℤ)
instance (x : ℤ) : Decidable (keep x) := by unfold keep; infer_instance

def forbidden : Finset (ℤ × ℤ) := (A ×ˢ B).filter (fun ab => ¬ keep (ab.1 + ab.2))

theorem cardinalities : A.card = 16 ∧ B.card = 16 := by decide
theorem forbidden_subset : forbidden ⊆ A ×ˢ B := Finset.filter_subset _ _

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem max_right_degree : ∀ b ∈ B, rightDegree A forbidden b ≤ 3 := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem restricted_card : (restrictedSumset A B forbidden).card = 23 := by decide

/-- The bounded-degree relation satisfies all the hypotheses and violates the lower bound. -/
theorem ouyang_conjecture_1_10_false : ¬ Conjecture110 := by
  intro h
  have hb := h 3 A B forbidden (by decide) (by decide) (by decide)
    (by rw [cardinalities.1, cardinalities.2]) forbidden_subset max_right_degree
  rw [cardinalities.1, cardinalities.2, restricted_card] at hb
  exact (by decide : ¬ ((23 : ℤ) ≥ 16 + 16 - 1 - ((5 * 3 / 2 : ℕ) : ℤ))) hb

#print axioms max_right_degree
#print axioms restricted_card
#print axioms ouyang_conjecture_1_10_false

end Ouyang
