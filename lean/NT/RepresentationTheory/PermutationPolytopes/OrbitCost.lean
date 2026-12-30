import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

namespace PermutationPolytope

open scoped BigOperators

/-- Each marked character belongs to at least one orbit's support. If no
support can carry two marks, choosing supports gives an injection. Each
of the forced supports incurs its own orbit cost. -/
theorem marked_support_cost {V I J : Type*} [Fintype I] [Fintype J]
    (mark : I → V) (support : J → Set V) (cost : J → ℕ) (k : ℕ)
    (covers : ∀ i, ∃ j, mark i ∈ support j)
    (separate : ∀ j i l, mark i ∈ support j → mark l ∈ support j → i=l)
    (expensive : ∀ j i, mark i ∈ support j → k≤cost j) :
    Fintype.card I*k ≤ ∑ j, cost j := by
  classical
  let f : I → J := fun i => (covers i).choose
  have hf (i : I) : mark i ∈ support (f i) := (covers i).choose_spec
  have hi : Function.Injective f := fun i l h =>
    separate (f i) i l (hf i) (h ▸ hf l)
  let e : I ↪ J := ⟨f,hi⟩
  calc
    Fintype.card I*k = ∑ _ : I, k := by simp [nsmul_eq_mul]
    _ ≤ ∑ i : I, cost (e i) := Finset.sum_le_sum (fun i _ => expensive _ i (hf i))
    _ = ∑ j ∈ (Finset.univ : Finset I).map e, cost j := by rw [Finset.sum_map]
    _ ≤ ∑ j : J, cost j := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)

#print axioms marked_support_cost

end PermutationPolytope
