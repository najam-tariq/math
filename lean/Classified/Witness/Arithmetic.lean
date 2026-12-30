module

public import Mathlib

@[expose] public section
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

/-- The numerical socle-fibre contradiction with the factorized
smallness condition used by the manuscript. Here j is the index
reciprocal bound and m is the truncated quotient bound. -/
theorem extension_fibre_contradiction {I D : Type*} [DecidableEq I]
    (rows : D → Finset I) (allowed : Finset I) (ds : Finset D)
    (a : I → ℚ) (d : D → ℚ) (u j m : ℚ)
    (hu : 0 < u) (hj : 0 ≤ j)
    (ha : ∀ i, 0 ≤ a i) (hd : ∀ n, 0 ≤ d n)
    (hsub : ∀ n ∈ ds, rows n ⊆ allowed)
    (mass : u = ∑ n ∈ ds, d n * ∑ i ∈ rows n, a i)
    (hindex : (∑ i ∈ allowed, a i) ≤ j)
    (hquot : (∑ n ∈ ds, d n) ≤ u*m)
    (small : j*m < 1) : False := by
  apply extension_row_bound rows allowed ds a d u ha hd hsub mass
  calc
    (∑ n ∈ ds, d n) * ∑ i ∈ allowed, a i ≤ (u*m)*j :=
      (mul_le_mul_of_nonneg_left hindex (Finset.sum_nonneg (fun n _ => hd n))).trans
        (mul_le_mul_of_nonneg_right hquot hj)
    _ = u*(j*m) := by ring
    _ < u := by simpa only [mul_one] using mul_lt_mul_of_pos_left small hu

namespace HS.AlmostSimple

/-- A finite group's almost-simple hypothesis expressed by a normal
nonabelian simple socle with trivial centralizer. -/
def HasAlmostSimpleSocle (G : Type*) [Group G] : Prop :=
  ∃ N : Subgroup G, N.Normal ∧ IsSimpleGroup N ∧
    (∃ x y : N, ¬Commute x y) ∧
    ∀ g : G, (∀ n : N, Commute g (n:G)) → g=1

/-- The restricted manuscript theorem stated independently of the
numerical lemma. The proof is HS.AlmostSimple.restricted in Bridge.Main. -/
def RestrictedConjecture : Prop :=
  ∀ (G : Type) [Group G] [Finite G], HasAlmostSimpleSocle G →
    ∀ (n : ℕ), 2 ≤ n → ∀ (H : Fin n → Subgroup G) (translate : Fin n → G),
      (∀ x : G, ∃! i : Fin n, (translate i)⁻¹*x ∈ H i) →
      ∃ i j : Fin n, i ≠ j ∧ (H i).index = (H j).index

end HS.AlmostSimple

#print axioms extension_fibre_contradiction
