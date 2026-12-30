import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Tactic

namespace PermutationPolytope

open Finset
open scoped BigOperators

/-- Expand only the constant and singleton terms of the product. -/
private theorem one_add_sum_le_prod {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (h : ∀ i ∈ s, 0≤x i) : 1+(∑ i ∈ s, x i) ≤ ∏ i ∈ s, (1+x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hx : 0≤x i := h i (mem_insert_self _ _)
    have hy (j : ι) (hj : j∈s) : 0≤x j := h j (mem_insert_of_mem hj)
    have hz : 0≤∑ j ∈ s, x j := sum_nonneg hy
    rw [sum_insert hi,prod_insert hi]
    calc
      _ ≤ (1+x i)*(1+∑ j ∈ s,x j) := by nlinarith only [mul_nonneg hx hz]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih hy) (by positivity)

private theorem factor_ge_half_recip (p : Nat.Primes) :
    (1/(2*(p:ℝ))) ≤ 1/(2*(p:ℝ)-1) := by
  have h : (2:ℝ)≤(p:ℝ) := by exact_mod_cast p.property.two_le
  have hp : 0<2*(p:ℝ)-1 := by linarith
  have hp' : 0<2*(p:ℝ) := by linarith
  exact one_div_le_one_div_of_le hp (by linarith)

/-- The raw ratio of the two prime products is unbounded. This checked
form uses only a first-order product inequality and divergence of the
reciprocal-prime series. -/
theorem prime_product_ratio_unbounded (C : ℝ) :
    ∃ s : Finset Nat.Primes, s.Nonempty ∧
      C*(∏ p ∈ s, (2*(p:ℝ)-1)) < ∏ p ∈ s, (2*(p:ℝ)) := by
  classical
  have hnon (p : Nat.Primes) : 0≤(1/(p:ℝ)) := by positivity
  have hlarge : ∃ s : Finset Nat.Primes, 2*(max C 0+1) < ∑ p ∈ s, 1/(p:ℝ) := by
    by_contra! h
    exact Nat.Primes.not_summable_one_div (summable_of_sum_le hnon h)
  obtain ⟨s,hs⟩ := hlarge
  have hs0 : s.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.sum_empty] at hs
    have hp : 0≤max C 0 := le_max_right _ _
    linarith
  refine ⟨s,hs0,?_⟩
  let x (p : Nat.Primes) := 1/(2*(p:ℝ)-1)
  have hpos (p : Nat.Primes) : 0 < (2*(p:ℝ)-1) := by
    have h : (2:ℝ)≤(p:ℝ) := by exact_mod_cast p.property.two_le
    linarith
  have hp : 0 < ∏ p ∈ s, (2*(p:ℝ)-1) := Finset.prod_pos fun p _ => hpos p
  have h₁ : 1+(∑ p ∈ s,x p) ≤ ∏p ∈ s,(1+x p) :=
    one_add_sum_le_prod s x (fun p _ => one_div_nonneg.mpr (hpos p).le)
  have h₂ : (1/2:ℝ)*(∑ p ∈ s,1/(p:ℝ)) ≤ ∑ p ∈ s,x p := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p _
    rw [show (1/2:ℝ)*(1/(p:ℝ))=1/(2*(p:ℝ)) by ring]
    exact factor_ge_half_recip p
  have h₃ : (∏ p ∈ s, (1+x p))=(∏ p ∈ s,(2*(p:ℝ)))/(∏ p ∈ s,(2*(p:ℝ)-1)) := by
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p _
    dsimp [x]
    field_simp [(hpos p).ne']; ring
  rw [← lt_div_iff₀ hp,← h₃]
  linarith only [le_max_left C (0:ℝ),hs,h₁,h₂]

#print axioms prime_product_ratio_unbounded

end PermutationPolytope
