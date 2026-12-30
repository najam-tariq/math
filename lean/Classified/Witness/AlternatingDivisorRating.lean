module

public import Witness.OrderBounds
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Algebra.Field.GeomSum

@[expose] public section

namespace HS.AlmostSimple

open scoped BigOperators

private def primeRatio (p : ℕ) : ℚ := (p:ℚ)/((p:ℚ)-1)

private theorem primeRatio_ge_one {p : ℕ} (hp : 2 ≤ p) : 1 ≤ primeRatio p := by
  have h : (2:ℚ) ≤ p := by exact_mod_cast hp
  exact (one_le_div (by linarith : 0 < (p:ℚ)-1)).mpr (by linarith)

private theorem tail_primeRatio_prod {n : ℕ} (hn : 9 ≤ n) :
    (∏ p ∈ Finset.Icc 10 n, primeRatio p) = (n:ℚ)/9 := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [Finset.Icc_eq_empty (by decide : ¬ 10 ≤ (9:ℕ)),Finset.prod_empty]
    norm_num
  | succ n hn ih =>
    have hset : Finset.Icc 10 (n+1) = insert (n+1) (Finset.Icc 10 n) := by
      ext k
      simp only [Finset.mem_Icc,Finset.mem_insert]
      lia
    rw [hset,Finset.prod_insert (by simp [Finset.mem_Icc]),ih]
    have hnq : (9:ℚ) ≤ n := by exact_mod_cast hn
    unfold primeRatio
    push_cast
    field_simp [show (n:ℚ) ≠ 0 by linarith]
    ring

private theorem primeRatio_prod_bound {m n : ℕ} (hn : 9 ≤ n)
    (hsmall : ∀ p ∈ m.primeFactors, p ≤ n) :
    (∏ p ∈ m.primeFactors, primeRatio p) ≤ (n:ℚ)/2 := by
  let s : Finset ℕ := {2,3,5,7}
  let t := Finset.Icc 10 n
  have hsub : m.primeFactors ⊆ s ∪ t := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    by_cases h : 10 ≤ p
    · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨h,hsmall p hp⟩)
    · have hfinite : ∀ q : Fin 10, (q:ℕ).Prime → (q:ℕ) ∈ ({2,3,5,7} : Finset ℕ) := by
        decide +kernel
      exact Finset.mem_union_left _ (hfinite ⟨p,by omega⟩ hpr)
  have hdis : Disjoint s t := by
    apply Finset.disjoint_left.mpr
    intro p hp ht
    have hlo := (Finset.mem_Icc.mp ht).1
    simp only [s,Finset.mem_insert,Finset.mem_singleton] at hp
    omega
  calc
    _ ≤ ∏ p ∈ s ∪ t, primeRatio p := by
      apply Finset.prod_le_prod_of_subset_of_one_le₀ hsub
      · intro p hp
        exact le_trans (by norm_num) (primeRatio_ge_one (Nat.prime_of_mem_primeFactors hp).two_le)
      · intro p hp _
        apply primeRatio_ge_one
        rcases Finset.mem_union.mp hp with hs | ht
        · simp only [s,Finset.mem_insert,Finset.mem_singleton] at hs
          omega
        · exact (show 2 ≤ 10 by decide).trans (Finset.mem_Icc.mp ht).1
    _ = (35:ℚ)/8*((n:ℚ)/9) := by
      rw [Finset.prod_union hdis, show (∏ p ∈ t, primeRatio p) = (n:ℚ)/9 from tail_primeRatio_prod hn]
      norm_num [s,primeRatio,Finset.prod_insert]
    _ ≤ (n:ℚ)/2 := by
      have hnon : (0:ℚ) ≤ n := by positivity
      linarith

/-- If every prime factor of an order is at most n, its divisor sum
is at most n/2 times the order. Counting all integers at least ten
gives a telescoping product; the four smaller primes give 35/8. -/
theorem alternating_divisor_sum_bound_of_small_primes {m n : ℕ} (hn : 9 ≤ n) (hm : m ≠ 0)
    (hsmall : ∀ p ∈ m.primeFactors, p ≤ n) : 2*m.divisors.sum id ≤ n*m := by
  have he : (m.divisors.sum id : ℕ) =
      ∏ p ∈ m.primeFactors, ∑ i ∈ Finset.range (m.factorization p + 1), p^i := Nat.sum_divisors hm
  have hf : (∏ p ∈ m.primeFactors, p^m.factorization p) = m := Nat.prod_factorization_pow_eq_self hm
  have hprod : ((m.divisors.sum id : ℕ) : ℚ) ≤ (m:ℚ)*((n:ℚ)/2) := by
    rw [he,Nat.cast_prod]
    push_cast
    calc
      _ ≤ ∏ p ∈ m.primeFactors, (p:ℚ)^m.factorization p * primeRatio p := by
        apply Finset.prod_le_prod₀
        · intro p hp
          positivity
        · intro p hp
          have h : (1:ℚ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
          rw [geom_sum_eq h.ne',primeRatio,pow_succ,← mul_div_assoc]
          exact div_le_div_of_nonneg_right (sub_le_self _ (by norm_num)) (by linarith)
      _ = (m:ℚ)*(∏ p ∈ m.primeFactors, primeRatio p) := by
        rw [Finset.prod_mul_distrib]
        congr 1
        exact_mod_cast hf
      _ ≤ _ := mul_le_mul_of_nonneg_left (primeRatio_prod_bound hn hsmall) (by positivity)
  have h' : 2*((m.divisors.sum id : ℕ) : ℚ) ≤ (n:ℚ)*m := by linarith
  exact_mod_cast h'

theorem alternating_divisor_sum_bound_of_dvd_factorial {m n : ℕ} (hn : 9 ≤ n) (hm : m ≠ 0)
    (hd : m ∣ n.factorial) : 2*m.divisors.sum id ≤ n*m := by
  apply alternating_divisor_sum_bound_of_small_primes hn hm
  intro p hp
  exact (Nat.prime_of_mem_primeFactors hp).dvd_factorial.mp ((Nat.dvd_of_mem_primeFactors hp).trans hd)

#print axioms alternating_divisor_sum_bound_of_dvd_factorial

end HS.AlmostSimple
