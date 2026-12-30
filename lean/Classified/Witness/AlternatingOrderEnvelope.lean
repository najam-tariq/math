module

public import Witness.AlternatingFiniteRepetition
public import Witness.AlternatingLargePrimitiveMass

@[expose] public section

namespace HS.AlmostSimple

open Equiv Equiv.Perm MulAction
open scoped BigOperators

def alternatingSetStabilizerOrder (n k : ℕ) : ℕ := k.factorial*(n-k).factorial/2

def alternatingEqualBlockOrder (a b : ℕ) : ℕ := a.factorial^b*b.factorial/2

def alternatingHalfFactorial (n : ℕ) : ℕ := ((n+1)/2).factorial

def alternatingSetSizes (n : ℕ) : Finset ℕ := Finset.Icc 1 (n/2)

def alternatingBlockSizes (n : ℕ) : Finset ℕ :=
  (Finset.Icc 2 (n/2)).filter (· ∣ n)

def alternatingSetStabilizerOrders (n : ℕ) : Finset ℕ :=
  (alternatingSetSizes n).biUnion (fun k => (alternatingSetStabilizerOrder n k).divisors)

def alternatingEqualBlockOrders (n : ℕ) : Finset ℕ :=
  (alternatingBlockSizes n).biUnion (fun a => (alternatingEqualBlockOrder a (n/a)).divisors)

def alternatingPrimitiveOrderTail (n : ℕ) : Finset ℕ :=
  (finiteAlternatingOrder n).divisors.filter (fun d => alternatingHalfFactorial n*d ≤ n.factorial)

def alternatingOrderEnvelope (n : ℕ) : Finset ℕ :=
  alternatingSetStabilizerOrders n ∪ alternatingEqualBlockOrders n ∪ alternatingPrimitiveOrderTail n

theorem alternatingSetStabilizerOrder_pos {n k : ℕ} (hn : 4 ≤ n) (hk : 2*k ≤ n) :
    0 < alternatingSetStabilizerOrder n k := by
  have h : 2 ≤ (n-k).factorial := Nat.factorial_le (by omega : 2 ≤ n-k)
  have h' := Nat.mul_le_mul (show 1 ≤ k.factorial from Nat.factorial_pos _) h
  exact Nat.div_pos (by simpa only [one_mul] using h') (by decide)

theorem alternatingSetStabilizerOrder_mul_choose {n k : ℕ} (hn : 4 ≤ n) (hk : 2*k ≤ n) :
    n.choose k * alternatingSetStabilizerOrder n k = finiteAlternatingOrder n := by
  unfold alternatingSetStabilizerOrder finiteAlternatingOrder
  have h2 : 2 ∣ k.factorial*(n-k).factorial :=
    dvd_mul_of_dvd_right (Nat.dvd_factorial (by decide) (by omega : 2 ≤ n-k)) _
  rw [← Nat.mul_div_assoc _ h2, ← mul_assoc,
    Nat.choose_mul_factorial_mul_factorial (show k ≤ n by omega)]

theorem alternatingEqualBlockOrder_pos {a b : ℕ} (_ha : 2 ≤ a) (hb : 2 ≤ b) :
    0 < alternatingEqualBlockOrder a b := by
  have h : 2 ≤ b.factorial := Nat.factorial_le hb
  have h' := Nat.mul_le_mul (show 1 ≤ a.factorial^b from pow_pos (Nat.factorial_pos _) _) h
  exact Nat.div_pos (by simpa only [one_mul] using h') (by decide)

theorem alternatingOrderEnvelope_covers {n : ℕ} (hn : 19 ≤ n)
    (H : Subgroup (alternatingGroup (Fin n))) (hH : H ≠ ⊤) :
    Nat.card H ∈ alternatingOrderEnvelope n := by
  letI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have hA : Nat.card (alternatingGroup (Fin n)) = finiteAlternatingOrder n := by
    rw [nat_card_alternatingGroup,Nat.card_fin,finiteAlternatingOrder]
  by_cases ht : IsPretransitive H (Fin n)
  · letI := ht
    by_cases hp : IsPreprimitive H (Fin n)
    · letI := hp
      have hprim := alternating_primitive_index_factorial H hH
      rw [Nat.card_fin] at hprim
      have hpos : 0 < finiteAlternatingOrder n :=
        Nat.div_pos (Nat.factorial_le (by omega : 2 ≤ n)) (by decide)
      apply Finset.mem_union_right
      apply Finset.mem_filter.mpr
      refine ⟨Nat.mem_divisors.mpr ⟨hA ▸ H.card_subgroup_dvd_card,hpos.ne'⟩, ?_⟩
      calc
        _ ≤ (2*H.index)*Nat.card H := Nat.mul_le_mul_right _ hprim
        _ = n.factorial := by
          rw [mul_assoc,H.index_mul_card,two_mul_nat_card_alternatingGroup,Nat.card_perm,Nat.card_fin]
    · obtain ⟨a,b,ha,hb,hab,hd⟩ := alternating_imprimitive_order_dvd H hp
      rw [Nat.card_fin] at hab
      have hn₂ : a*2 ≤ n := (Nat.mul_le_mul_left a hb).trans_eq hab
      have hdiv : a ∣ n := ⟨b,hab.symm⟩
      have hq : n/a = b := by rw [← hab,Nat.mul_div_cancel_left b (by omega)]
      refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha,by omega⟩,hdiv⟩,?_⟩))
      rw [hq]
      exact Nat.mem_divisors.mpr ⟨hd,(alternatingEqualBlockOrder_pos ha hb).ne'⟩
  · obtain ⟨k,hk,hhalf,hi,_⟩ := alternating_intransitive_index_cover
      (by rw [Nat.card_fin]; omega) H ht
    rw [Nat.card_fin] at hhalf hi
    have hc : 0 < n.choose k := Nat.choose_pos (by omega)
    have hd : n.choose k * Nat.card H ∣ n.choose k * alternatingSetStabilizerOrder n k := by
      rw [alternatingSetStabilizerOrder_mul_choose (by omega) hhalf, ← hA,
        ← H.index_mul_card]
      exact mul_dvd_mul_right hi _
    have horder : Nat.card H ∣ alternatingSetStabilizerOrder n k :=
      (Nat.mul_dvd_mul_iff_left hc).mp hd
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
      ⟨k,Finset.mem_Icc.mpr ⟨hk,by omega⟩,Nat.mem_divisors.mpr
        ⟨horder,(alternatingSetStabilizerOrder_pos (by omega) hhalf).ne'⟩⟩))

theorem alternatingPrimitiveOrderTail_sum_bound (n : ℕ) :
    alternatingHalfFactorial n * (alternatingPrimitiveOrderTail n).sum id ≤
      (finiteAlternatingOrder n).divisors.card * n.factorial := by
  let s := alternatingPrimitiveOrderTail n
  have hcard : s.card ≤ (finiteAlternatingOrder n).divisors.card := Finset.card_filter_le _ _
  have hmass : alternatingHalfFactorial n*s.sum id ≤ s.card*n.factorial := by
    rw [Finset.mul_sum]
    have h : (∑ d ∈ s, alternatingHalfFactorial n*d) ≤ ∑ _ ∈ s, n.factorial :=
      Finset.sum_le_sum (fun d hd => (Finset.mem_filter.mp hd).2)
    simpa using h
  exact hmass.trans (Nat.mul_le_mul_right _ hcard)

theorem alternatingOrderEnvelope_sum_bound (n : ℕ) :
    (alternatingOrderEnvelope n).sum id ≤
      (∑ k ∈ alternatingSetSizes n, (alternatingSetStabilizerOrder n k).divisors.sum id) +
      (∑ a ∈ alternatingBlockSizes n, (alternatingEqualBlockOrder a (n/a)).divisors.sum id) +
      (alternatingPrimitiveOrderTail n).sum id := by
  have hu (s t : Finset ℕ) : (s ∪ t).sum id ≤ s.sum id + t.sum id := by
    have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := id)
    change (s ∪ t).sum id + (s ∩ t).sum id = s.sum id + t.sum id at h
    omega
  unfold alternatingOrderEnvelope
  refine (hu _ _).trans (Nat.add_le_add_right ((hu _ _).trans ?_) _)
  exact Nat.add_le_add (sum_biUnion_id_le _ _) (sum_biUnion_id_le _ _)

theorem alternating_and_symmetric_repetition_of_orderEnvelope {n : ℕ} (hn : 19 ≤ n)
    (h : 3*(alternatingOrderEnvelope n).sum id < n.factorial) :
    CosetIndexRepetition (alternatingGroup (Fin n)) ∧ CosetIndexRepetition (Perm (Fin n)) := by
  letI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have ha : CosetIndexRepetition (alternatingGroup (Fin n)) := by
    intro m hm H g hp
    apply partition_repetition_of_order_envelope hm H g hp (alternatingOrderEnvelope n)
      (fun i hi => alternatingOrderEnvelope_covers hn (H i) hi)
    rw [nat_card_alternatingGroup,Nat.card_fin]
    have hpos : 2 ≤ n.factorial := Nat.factorial_le (by omega : 2 ≤ n)
    omega
  refine ⟨ha,?_⟩
  intro m hm H g hp
  by_cases hi : ∃ i, (H i).index = 2
  · obtain ⟨i,hi⟩ := hi
    have he := Equiv.Perm.eq_alternatingGroup_of_index_eq_two hi
    exact repetition_of_index_two_part_general hm H g hp i hi (he.symm ▸ ha)
  · apply partition_repetition_of_order_envelope hm H g hp (doubledOrderSet (alternatingOrderEnvelope n))
      (fun i hi' => symmetric_order_cover_except_index_two _ (alternatingOrderEnvelope_covers hn)
        (H i) hi' (fun he => hi ⟨i,he⟩))
    rw [Nat.card_perm,Nat.card_fin]
    exact (doubledOrderSet_sum_le _).trans_lt h

#print axioms alternatingOrderEnvelope_covers
#print axioms alternating_and_symmetric_repetition_of_orderEnvelope

end HS.AlmostSimple
