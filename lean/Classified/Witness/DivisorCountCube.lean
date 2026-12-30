module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Tactic

@[expose] public section

open scoped BigOperators

namespace HS.AlmostSimple

private def primeWeight (r : ℕ) : ℕ :=
  if r = 2 then 8 else if r = 3 then 3 else if r = 5 ∨ r = 7 then 2 else 1

private theorem primeWeight_pos (r : ℕ) : 0 < primeWeight r := by
  unfold primeWeight
  split_ifs <;> decide

private theorem cube_step_of_ratio {a b r e : ℕ} (ha : 0 < a)
    (h : a * (e+2) ≤ b * (e+1)) (hb : b^3 ≤ a^3*r) :
    (e+2)^3 ≤ (e+1)^3*r := by
  have h1 := Nat.pow_le_pow_left h 3
  rw [mul_pow,mul_pow] at h1
  have he : a^3 * (e+2)^3 ≤ a^3 * ((e+1)^3*r) :=
    h1.trans (calc
      b^3 * (e+1)^3 ≤ (a^3*r)*(e+1)^3 := Nat.mul_le_mul_right _ hb
      _ = _ := by ac_rfl)
  exact Nat.le_of_mul_le_mul_left he (pow_pos ha 3)

private theorem cube_bound_from_tail {r c k : ℕ}
    (hinit : ∀ i ≤ k, (i+1)^3 ≤ c*r^i)
    (htail : ∀ i ≥ k, (i+2)^3 ≤ (i+1)^3*r) (e : ℕ) : (e+1)^3 ≤ c*r^e := by
  induction e with
  | zero => exact hinit 0 (Nat.zero_le _)
  | succ e ih =>
      by_cases hh : k ≤ e
      · calc
          (e+2)^3 ≤ (e+1)^3*r := htail e hh
          _ ≤ (c*r^e)*r := Nat.mul_le_mul_right r ih
          _ = c*r^(e+1) := by rw [pow_succ r e,mul_assoc]
      · exact hinit (e+1) (by omega)

private theorem prime_cube_bound {r : ℕ} (hr : r.Prime) (e : ℕ) :
    (e+1)^3 ≤ primeWeight r * r^e := by
  by_cases h2 : r = 2
  · subst r
    apply cube_bound_from_tail (k:=3)
    · intro i hi
      interval_cases i <;> decide
    · intro i hi
      exact cube_step_of_ratio (a:=4) (b:=5) (by decide) (by omega) (by decide)
  by_cases h3 : r = 3
  · subst r
    apply cube_bound_from_tail (k:=2)
    · intro i hi
      interval_cases i <;> decide
    · intro i hi
      exact cube_step_of_ratio (a:=3) (b:=4) (by decide) (by omega) (by decide)
  by_cases h5 : r = 5
  · subst r
    apply cube_bound_from_tail (k:=1)
    · intro i hi
      interval_cases i <;> decide
    · intro i hi
      exact cube_step_of_ratio (a:=2) (b:=3) (by decide) (by omega) (by decide)
  by_cases h7 : r = 7
  · subst r
    apply cube_bound_from_tail (k:=1)
    · intro i hi
      interval_cases i <;> decide
    · intro i hi
      exact cube_step_of_ratio (a:=2) (b:=3) (by decide) (by omega) (by decide)
  have h8 : 8 ≤ r := by
    by_contra! h
    interval_cases r <;> norm_num at *
  have hpe : e+1 ≤ (2:ℕ)^e := by
    induction e with
    | zero => decide
    | succ e ih =>
        rw [pow_succ]
        omega
  have hh := Nat.pow_le_pow_left hpe 3
  rw [← pow_mul, mul_comm e 3, pow_mul] at hh
  simpa [primeWeight,h2,h3,h5,h7] using hh.trans (Nat.pow_le_pow_left h8 e)

private theorem prod_primeWeight_le (s : Finset ℕ) : (∏ r ∈ s, primeWeight r) ≤ 96 := by
  let t : Finset ℕ := {2,3,5,7}
  have hEq : (∏ r ∈ s, primeWeight r) = ∏ r ∈ s ∩ t, primeWeight r := by
    symm
    refine Finset.prod_subset Finset.inter_subset_left ?_
    intro a ha hn
    have hnot : a ∉ t := fun ht => hn (Finset.mem_inter.mpr ⟨ha,ht⟩)
    have h2 : a ≠ 2 := fun h => hnot (by simp [t,h])
    have h3 : a ≠ 3 := fun h => hnot (by simp [t,h])
    have h5 : a ≠ 5 := fun h => hnot (by simp [t,h])
    have h7 : a ≠ 7 := fun h => hnot (by simp [t,h])
    simp [primeWeight,h2,h3,h5,h7]
  rw [hEq]
  have hle : (∏ r ∈ s ∩ t, primeWeight r) ≤ ∏ r ∈ t, primeWeight r :=
    Finset.prod_le_prod_of_subset_of_one_le' Finset.inter_subset_right fun a _ _ => primeWeight_pos a
  exact hle.trans_eq (by decide)

/-- Cubing the divisor count costs a factor at most 96. Only the four
primes below eight need a constant in their prime-power bound. -/
theorem divisor_count_cube_le (n : ℕ) : n.divisors.card^3 ≤ 96*n := by
  rcases eq_or_ne n 0 with rfl | hn
  · decide
  let s := n.primeFactors
  have hprod : (∏ p ∈ s, p ^ n.factorization p) = n := by
    exact n.prod_factorization_pow_eq_self hn
  rw [Nat.card_divisors hn,← Finset.prod_pow]
  change (∏ p ∈ s, (n.factorization p+1)^3) ≤ 96*n
  calc
    _ ≤ ∏ p ∈ s, primeWeight p * p ^ n.factorization p :=
      Finset.prod_le_prod' fun p hp => prime_cube_bound (Nat.prime_of_mem_primeFactors hp) _
    _ = (∏ p ∈ s, primeWeight p)*n := by rw [Finset.prod_mul_distrib,hprod]
    _ ≤ _ := Nat.mul_le_mul_right _ (prod_primeWeight_le s)

#print axioms divisor_count_cube_le

end HS.AlmostSimple
