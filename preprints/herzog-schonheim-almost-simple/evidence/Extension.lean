import Mathlib
open scoped BigOperators

/-- Numerical part of the fibre criterion. The summands in each row
are distinct admissible kernel contributions, as established in the paper. -/
theorem extension_row_bound {I D : Type*} [DecidableEq I]
    (rows : D → Finset I) (allowed : Finset I) (ds : Finset D)
    (a : I → ℚ) (d : D → ℚ) (u : ℚ)
    (ha : ∀ i, 0 ≤ a i) (hd : ∀ j, 0 ≤ d j)
    (hsub : ∀ j ∈ ds, rows j ⊆ allowed)
    (mass : u = ∑ j ∈ ds, d j * ∑ i ∈ rows j, a i)
    (small : (∑ j ∈ ds, d j) * ∑ i ∈ allowed, a i < u) : False := by
  have h : u ≤ (∑ j ∈ ds, d j) * ∑ i ∈ allowed, a i := by
    rw [mass, Finset.sum_mul]
    exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (hsub j hj) (fun i _ _ => ha i)) (hd j)
  exact (not_lt_of_ge h) small
#print axioms extension_row_bound
