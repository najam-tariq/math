module

public import Witness.DivisorCountCube
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

namespace HS.AlmostSimple

open scoped BigOperators

private theorem factorial_twice_le (r : ℕ) : (2*r).factorial ≤ 4^r * r.factorial^2 := by
  have hn : r ≤ 2*r := by omega
  have h := Nat.choose_mul_factorial_mul_factorial hn
  rw [show 2*r-r = r by omega] at h
  have hb := Nat.choose_le_two_pow (2*r) r
  rw [pow_mul] at hb
  calc
    _ = (2*r).choose r * r.factorial^2 := by rw [← h]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ hb

private theorem primitive_factorial_growth {r : ℕ} (hr : 32 ≤ r) :
    1327104*4^r ≤ r.factorial := by
  induction r, hr using Nat.le_induction with
  | base => decide +kernel
  | succ r hr ih =>
    rw [pow_succ, ← mul_assoc, Nat.factorial_succ]
    calc
      _ ≤ r.factorial * 4 := Nat.mul_le_mul_right _ ih
      _ = 4*r.factorial := by rw [mul_comm]
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

/-- For n ≥ 63, the number of divisors of n!/2 is at most 1/24
of the symmetric index bound from Bochert. -/
theorem alternating_primitive_divisor_count_bound (n : ℕ) (hn : 63 ≤ n) :
    24*(n.factorial/2).divisors.card ≤ ((n+1)/2).factorial := by
  let r := (n+1)/2
  have hr : 32 ≤ r := by dsimp [r]; omega
  have hf : n.factorial ≤ 4^r*r.factorial^2 :=
    (Nat.factorial_le (show n ≤ 2*r by dsimp [r]; omega)).trans (factorial_twice_le r)
  change 24*(n.factorial/2).divisors.card ≤ r.factorial
  have hcube : (24*(n.factorial/2).divisors.card)^3 ≤ r.factorial^3 := by
    calc
      _ ≤ 24^3*(96*(n.factorial/2)) := by
        rw [mul_pow]
        exact Nat.mul_le_mul_left _ (divisor_count_cube_le _)
      _ ≤ 1327104*n.factorial := by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.div_le_self _ _)
      _ ≤ 1327104*(4^r*r.factorial^2) := Nat.mul_le_mul_left _ hf
      _ = (1327104*4^r)*r.factorial^2 := by ring
      _ ≤ r.factorial*r.factorial^2 := Nat.mul_le_mul_right _ (primitive_factorial_growth hr)
      _ = _ := by ring
  by_contra! h
  exact Nat.not_lt_of_ge hcube (Nat.pow_lt_pow_left h (by decide : 3 ≠ 0))

/-- Supports the entire primitive contribution in the large-degree
mass estimate, including every order of a subgroup of one of those
primitive groups. The quotient uses the order of the actual Aₙ. -/
theorem alternating_large_primitive_order_sum (n : ℕ) (hn : 63 ≤ n) :
    12*((n.factorial/2).divisors.filter
      (fun d => ((n+1)/2).factorial*d ≤ n.factorial)).sum id ≤ n.factorial/2 := by
  let r := ((n+1)/2).factorial
  let s := (n.factorial/2).divisors.filter (fun d => r*d ≤ n.factorial)
  change 12*s.sum id ≤ n.factorial/2
  have hmass : r*s.sum id ≤ s.card*n.factorial := by
    rw [Finset.mul_sum]
    have h : (∑ d ∈ s, r*d) ≤ ∑ _ ∈ s, n.factorial :=
      Finset.sum_le_sum (fun d hd => (Finset.mem_filter.mp hd).2)
    simpa using h
  have hcap : 24*s.card ≤ r :=
    (Nat.mul_le_mul_left _ (Finset.card_filter_le _ _)).trans
      (alternating_primitive_divisor_count_bound n hn)
  have h : r*(24*s.sum id) ≤ r*n.factorial := calc
    _ = 24*(r*s.sum id) := by ring
    _ ≤ 24*(s.card*n.factorial) := Nat.mul_le_mul_left _ hmass
    _ = (24*s.card)*n.factorial := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hcap
  have hb := Nat.le_of_mul_le_mul_left h (Nat.factorial_pos _)
  omega

#print axioms alternating_primitive_divisor_count_bound
#print axioms alternating_large_primitive_order_sum

end HS.AlmostSimple
