module

public import Witness.QuadSupport

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

open BinaryMass Finset
variable {n q m p r d : ℕ}


theorem peak_room (hd : 3≤d) (hn : 2*d≤n) (hu : n≤2*d+2) (hm : 100 ≤ m)
    (he : 2*d-4 ≤ m) :
    (1+∑ i∈upper n,(i+1))*2 ≤ (2*d-4)*(m+1) := by
  have hsum (k : ℕ) : (∑ i∈range k,(i+1))*2=k*(k+1) := by
    rw [sum_add_distrib,Nat.add_mul,sum_range_id_mul_two,sum_const,card_range,smul_eq_mul]
    cases k with
    | zero => simp
    | succ k => rw [Nat.add_sub_cancel]; ring
  have ha := Finset.sum_sdiff (f:=fun i => i+1) (range_mono (show n/2≤n by omega))
  have hb : (∑ i∈upper n, (i+1))*2+(n/2)*(n/2+1)=n*(n+1) := by
    rw [←hsum,←Nat.add_mul,upper,ha,hsum]
  have h1 := Nat.mul_le_mul hu (Nat.add_le_add_right hu 1)
  have ht : d ≤ n/2 := by omega
  have h2 := Nat.mul_le_mul ht (Nat.add_le_add_right ht 1)
  have h3 : 2*d-4+4=2*d := by omega
  by_cases h : 23≤d
  · refine le_trans ?_ (Nat.mul_le_mul_left (2*d-4) (Nat.add_le_add_right he 1))
    nlinarith [Nat.mul_le_mul_left d h]
  refine le_trans ?_ (Nat.mul_le_mul_left (2*d-4) (Nat.add_le_add_right hm 1))
  nlinarith [Nat.mul_le_mul_left d (by omega : d≤22)]

theorem peak_count (hd : 3≤d) (hn : 2*d≤n) (hu : n≤2*d+2) (hm : 100 ≤ m)
    (hq : 1<q) (hr : r∣linearSize q n) (hl : q^(2*d-4)<2^m) :
    20*(largePrimes r).card ≤ m*(m+1) := by
  have hs : largePrimes r ⊆ (peak q n).primeFactors := by
    intro p hh
    obtain ⟨hp,hp',_⟩ := Nat.mem_primeFactors.mp (mem_filter.mp hh).1
    exact Nat.mem_primeFactors.mpr ⟨hp,peak_dvd hq hp (hp'.trans hr),(peak_pos hq n).ne'⟩
  have hdiv := (prod_dvd_prod_of_subset _ _ (fun i => i) hs).trans (Nat.prod_primeFactors_dvd _)
  have hb : 1024^(largePrimes r).card ≤ peak q n := by
    refine le_trans ?_ (Nat.le_of_dvd (peak_pos hq n) hdiv)
    simpa only [prod_const] using (Finset.prod_le_prod' (s:=largePrimes r)
      (f:=fun _ => 1024) (g:=fun p => p) (fun _ h => (big_spec h).1))
  have he : 2*d-4 ≤ m := ((Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp
    ((Nat.pow_le_pow_left hq _).trans_lt hl)).le
  apply (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp
  rw [show 20*(largePrimes r).card=10*(largePrimes r).card*2 by ring,pow_mul,pow_mul]
  refine (Nat.pow_le_pow_left (hb.trans (peak_bound q n)) 2).trans ?_
  rw [←pow_mul]
  refine (Nat.pow_le_pow_right (by omega : 0<q) (peak_room hd hn hu hm he)).trans ?_
  rw [pow_mul,pow_mul]
  exact Nat.pow_le_pow_left hl.le _

#print axioms peak_count

end
end HS.AlmostSimple.Quadratic
