module

public import Witness.AlternatingOrderEnvelope

@[expose] public section

namespace HS.AlmostSimple

open scoped BigOperators

private def middlePrimes : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61]

/-- Candidate factorial valuations. Their multiplication is checked
against the actual factorial expressions for every row. -/
private def factorialExp (n p : ℕ) : ℕ :=
  n/p + n/p^2 + n/p^3 + n/p^4 + n/p^5

private def middleFactors (exp : ℕ → ℕ) : List (ℕ × ℕ) :=
  middlePrimes.map (fun p => (p, exp p - if p = 2 then 1 else 0))

private def groupFactors (n : ℕ) : List (ℕ × ℕ) :=
  middleFactors (factorialExp n)

private def setFactors (n k : ℕ) : List (ℕ × ℕ) :=
  middleFactors (fun p => factorialExp k p + factorialExp (n-k) p)

private def blockFactors (a b : ℕ) : List (ℕ × ℕ) :=
  middleFactors (fun p => b*factorialExp a p + factorialExp b p)

private theorem middleFactors_prime (exp : ℕ → ℕ) : ∀ pe ∈ middleFactors exp, pe.1.Prime := by
  intro pe h
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
  have hpr : ∀ p ∈ middlePrimes, Nat.Prime p := by decide +kernel
  exact hpr p hp

private def factorTau : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (_,e)::fs => (e+1)*factorTau fs

private theorem factorDivisors_card_le (fs : List (ℕ × ℕ)) :
    (factorDivisors fs).card ≤ factorTau fs := by
  induction fs with
  | nil => decide
  | cons pe fs ih =>
    rcases pe with ⟨p,e⟩
    let s := (Finset.range (e+1)).image (p ^ ·)
    have hs : s.card ≤ e+1 := Finset.card_image_le.trans_eq (Finset.card_range _)
    change (s.biUnion (fun d => (factorDivisors fs).image (d * ·))).card ≤ (e+1)*factorTau fs
    exact (Finset.card_biUnion_le_card_mul _ _ _
      (fun _ _ => Finset.card_image_le.trans ih)).trans (Nat.mul_le_mul_right _ hs)

private def middleSetBound (n : ℕ) : ℕ :=
  ∑ k ∈ alternatingSetSizes n, factorSigma (setFactors n k)

private def middleBlockBound (n : ℕ) : ℕ :=
  ∑ a ∈ alternatingBlockSizes n, factorSigma (blockFactors a (n/a))

private def checkMiddleRow (n : ℕ) : Prop :=
  factorValue (groupFactors n) = finiteAlternatingOrder n ∧
  (∀ k ∈ alternatingSetSizes n, factorValue (setFactors n k) = alternatingSetStabilizerOrder n k) ∧
  (∀ a ∈ alternatingBlockSizes n,
    factorValue (blockFactors a (n/a)) = alternatingEqualBlockOrder a (n/a)) ∧
  3*(alternatingHalfFactorial n*(middleSetBound n + middleBlockBound n) +
      factorTau (groupFactors n)*n.factorial) < alternatingHalfFactorial n*n.factorial

private instance (n : ℕ) : Decidable (checkMiddleRow n) := by
  unfold checkMiddleRow
  infer_instance

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem middleRows_checked (n : ℕ) (h₀ : 19 ≤ n) (h₁ : n ≤ 62) :
    checkMiddleRow n := by
  interval_cases n <;> decide +kernel

/-- In the middle range every order formula and upper bound is checked
with explicit factors. Factorial-sized divisor sets are never expanded. -/
theorem alternatingOrderEnvelope_middle (n : ℕ) (h₀ : 19 ≤ n) (h₁ : n ≤ 62) :
    3*(alternatingOrderEnvelope n).sum id < n.factorial := by
  obtain ⟨hg,hs,hb,hscore⟩ := middleRows_checked n h₀ h₁
  have hs' : (∑ k ∈ alternatingSetSizes n, (alternatingSetStabilizerOrder n k).divisors.sum id) ≤
      middleSetBound n := by
    apply Finset.sum_le_sum
    intro k hk
    have he := factorDivisors_correct (middleFactors_prime
      (fun p => factorialExp k p + factorialExp (n-k) p))
    change factorDivisors (setFactors n k) = (factorValue (setFactors n k)).divisors at he
    rw [hs k hk] at he
    rw [← he]
    exact factorDivisors_sum_le _
  have hb' : (∑ a ∈ alternatingBlockSizes n, (alternatingEqualBlockOrder a (n/a)).divisors.sum id) ≤
      middleBlockBound n := by
    apply Finset.sum_le_sum
    intro a ha
    have he := factorDivisors_correct (middleFactors_prime
      (fun p => (n/a)*factorialExp a p + factorialExp (n/a) p))
    change factorDivisors (blockFactors a (n/a)) = (factorValue (blockFactors a (n/a))).divisors at he
    rw [hb a ha] at he
    rw [← he]
    exact factorDivisors_sum_le _
  have hp : (finiteAlternatingOrder n).divisors.card ≤ factorTau (groupFactors n) := by
    have he := factorDivisors_correct (middleFactors_prime (factorialExp n))
    change factorDivisors (groupFactors n) = (factorValue (groupFactors n)).divisors at he
    rw [hg] at he
    rw [← he]
    exact factorDivisors_card_le _
  let r := alternatingHalfFactorial n
  have hr : 0 < r := Nat.factorial_pos _
  have htail : r*(alternatingPrimitiveOrderTail n).sum id ≤ factorTau (groupFactors n)*n.factorial :=
    (alternatingPrimitiveOrderTail_sum_bound n).trans (Nat.mul_le_mul_right _ hp)
  have hcover := (alternatingOrderEnvelope_sum_bound n).trans
    (Nat.add_le_add_right (Nat.add_le_add hs' hb') _)
  apply Nat.lt_of_mul_lt_mul_left (a := r)
  calc
    _ ≤ r*(3*(middleSetBound n + middleBlockBound n + (alternatingPrimitiveOrderTail n).sum id)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcover)
    _ = 3*(r*(middleSetBound n + middleBlockBound n) + r*(alternatingPrimitiveOrderTail n).sum id) := by ring
    _ ≤ 3*(r*(middleSetBound n + middleBlockBound n) + factorTau (groupFactors n)*n.factorial) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left htail _)
    _ < _ := hscore

theorem alternating_and_symmetric_repetition_middle {n : ℕ} (h₀ : 19 ≤ n) (h₁ : n ≤ 62) :
    CosetIndexRepetition (alternatingGroup (Fin n)) ∧ CosetIndexRepetition (Equiv.Perm (Fin n)) :=
  alternating_and_symmetric_repetition_of_orderEnvelope h₀ (alternatingOrderEnvelope_middle n h₀ h₁)

#print axioms alternatingOrderEnvelope_middle
#print axioms alternating_and_symmetric_repetition_middle

end HS.AlmostSimple
