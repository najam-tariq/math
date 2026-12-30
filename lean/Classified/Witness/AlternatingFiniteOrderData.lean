module

public import Witness.TableCertificate

@[expose] public section

namespace HS.AlmostSimple

open scoped BigOperators

def finiteAlternatingOrder (n : ℕ) : ℕ := n.factorial / 2

def finiteAlternatingFactors : ℕ → List (ℕ × ℕ)
  | 8 => [(2,6), (3,2), (5,1), (7,1)]
  | 9 => [(2,6), (3,4), (5,1), (7,1)]
  | 10 => [(2,7), (3,4), (5,2), (7,1)]
  | 11 => [(2,7), (3,4), (5,2), (7,1), (11,1)]
  | 12 => [(2,9), (3,5), (5,2), (7,1), (11,1)]
  | 13 => [(2,9), (3,5), (5,2), (7,1), (11,1), (13,1)]
  | 14 => [(2,10), (3,5), (5,2), (7,2), (11,1), (13,1)]
  | 15 => [(2,10), (3,6), (5,3), (7,2), (11,1), (13,1)]
  | 16 => [(2,14), (3,6), (5,3), (7,2), (11,1), (13,1)]
  | 17 => [(2,14), (3,6), (5,3), (7,2), (11,1), (13,1), (17,1)]
  | 18 => [(2,15), (3,8), (5,3), (7,2), (11,1), (13,1), (17,1)]
  | _ => []

theorem finiteAlternatingFactors_value (n : ℕ) (hn₀ : 8 ≤ n) (hn₁ : n ≤ 18) :
    factorValue (finiteAlternatingFactors n) = finiteAlternatingOrder n := by
  interval_cases n <;> decide +kernel

theorem finiteAlternatingFactors_prime (n : ℕ) (hn₀ : 8 ≤ n) (hn₁ : n ≤ 18) :
    ∀ pe ∈ finiteAlternatingFactors n, pe.1.Prime := by
  interval_cases n <;> simp [finiteAlternatingFactors, Nat.prime_def_lt] <;> decide

/-- List enumerator for arithmetic. Its set of values is exactly the
verified divisor enumerator; no expensive duplicate removal is needed
to bound the sum by the list sum. -/
def factorDivisorList : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (p,e)::fs => (List.range (e+1)).flatMap
      (fun i => (factorDivisorList fs).map (p^i * ·))

theorem factorDivisorList_toFinset (fs : List (ℕ × ℕ)) :
    (factorDivisorList fs).toFinset = factorDivisors fs := by
  induction fs with
  | nil => simp [factorDivisorList,factorDivisors]
  | cons pe fs ih =>
    rcases pe with ⟨p,e⟩
    ext d
    simp only [factorDivisorList, factorDivisors, List.mem_toFinset, List.mem_flatMap,
      List.mem_range, List.mem_map, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨i,hi,x,hx,rfl⟩
      exact ⟨p^i,⟨i,hi,rfl⟩,x,ih ▸ List.mem_toFinset.mpr hx,rfl⟩
    · rintro ⟨_,⟨i,hi,rfl⟩,x,hx,rfl⟩
      exact ⟨i,hi,x,List.mem_toFinset.mp (ih.symm ▸ hx),rfl⟩

def alternatingIntransitiveKeys (n : ℕ) : List ℕ :=
  (List.range (n/2)).map (fun k => n.choose (k+1))

def alternatingBlockKeys (n : ℕ) : List ℕ :=
  (List.range (n/2-1)).filterMap fun k =>
    let a := k+2
    if a ∣ n then some (a.factorial ^ (n/a) * (n/a).factorial / 2) else none

def allowableAlternatingOrder (n d : ℕ) : Bool :=
  (alternatingIntransitiveKeys n).any
      (fun i => decide (d*i ∣ finiteAlternatingOrder n)) ||
    (alternatingBlockKeys n).any (fun m => decide (d ∣ m)) ||
    decide (n ∣ d ∧ ((n+1)/2).factorial * d ≤ n.factorial ∧
      (n ≠ 8 ∨ (¬ 9 ∣ d ∧ d ≠ 1120)))

def finiteAlternatingOrderList (n : ℕ) : List ℕ :=
  (factorDivisorList (finiteAlternatingFactors n)).filter (allowableAlternatingOrder n)

def finiteAlternatingOrderSet (n : ℕ) : Finset ℕ :=
  (finiteAlternatingOrderList n).toFinset

def doubledOrderSet (s : Finset ℕ) : Finset ℕ := s ∪ s.image (2 * ·)

theorem mem_finiteAlternatingOrderSet (n d : ℕ) (h₀ : 8 ≤ n) (h₁ : n ≤ 18)
    (hd : d ∣ finiteAlternatingOrder n) (ha : allowableAlternatingOrder n d = true) :
    d ∈ finiteAlternatingOrderSet n := by
  have hpos : 0 < finiteAlternatingOrder n := by
    apply Nat.div_pos ((show 2 ≤ n.factorial from Nat.factorial_le (show 2 ≤ n by omega))) (by decide)
  have he := factorDivisorList_toFinset (finiteAlternatingFactors n)
  rw [factorDivisors_correct (finiteAlternatingFactors_prime n h₀ h₁),
    finiteAlternatingFactors_value n h₀ h₁] at he
  exact List.mem_toFinset.mpr (List.mem_filter.mpr
    ⟨List.mem_toFinset.mp (he.symm ▸ Nat.mem_divisors.mpr ⟨hd,hpos.ne'⟩),ha⟩)

set_option maxRecDepth 32768 in
theorem degreeEight_order_sums :
    (finiteAlternatingOrderSet 8).sum id = 19152 ∧
      (doubledOrderSet (finiteAlternatingOrderSet 8)).sum id = 38928 := by decide +kernel

theorem doubledOrderSet_sum_le (s : Finset ℕ) : (doubledOrderSet s).sum id ≤ 3*s.sum id := by
  unfold doubledOrderSet
  have hu := Finset.sum_union_inter (s₁ := s) (s₂ := s.image (2 * ·)) (f := id)
  have hi := sum_image_id_le s (2 * ·)
  change (s.image (2 * ·)).sum id ≤ ∑ i ∈ s, 2*i at hi
  rw [← Finset.mul_sum] at hi
  change (s.image (2 * ·)).sum id ≤ 2*s.sum id at hi
  change (s ∪ s.image (2 * ·)).sum id + (s ∩ s.image (2 * ·)).sum id =
    s.sum id + (s.image (2 * ·)).sum id at hu
  omega

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem finiteAlternatingOrderList_sum_le (n : ℕ) (h₀ : 9 ≤ n) (h₁ : n ≤ 18) :
    3*(finiteAlternatingOrderList n).sum < (if n = 18 then 1 else 2)*finiteAlternatingOrder n := by
  interval_cases n <;> decide +kernel

theorem finiteAlternatingOrderSet_sum_le_list (n : ℕ) :
    (finiteAlternatingOrderSet n).sum id ≤ (finiteAlternatingOrderList n).sum := by
  simpa only [finiteAlternatingOrderSet, List.map_id] using
    sum_toFinset_le_map_sum (finiteAlternatingOrderList n) id

theorem finiteAlternatingOrderSet_strict (n : ℕ) (h₀ : 8 ≤ n) (h₁ : n ≤ 18) :
    (finiteAlternatingOrderSet n).sum id < finiteAlternatingOrder n ∧
    (doubledOrderSet (finiteAlternatingOrderSet n)).sum id < n.factorial := by
  by_cases h : n = 8
  · subst n
    rw [degreeEight_order_sums.1,degreeEight_order_sums.2]
    decide
  have hsum : 3*(finiteAlternatingOrderList n).sum < 2*finiteAlternatingOrder n :=
    (finiteAlternatingOrderList_sum_le n (by omega) h₁).trans_le
      (Nat.mul_le_mul_right _ (by split <;> decide))
  have hset := finiteAlternatingOrderSet_sum_le_list n
  have hd := doubledOrderSet_sum_le (finiteAlternatingOrderSet n)
  have hn : 2*finiteAlternatingOrder n ≤ n.factorial := by unfold finiteAlternatingOrder; omega
  omega

#print axioms degreeEight_order_sums
#print axioms finiteAlternatingOrderSet_strict

end HS.AlmostSimple
