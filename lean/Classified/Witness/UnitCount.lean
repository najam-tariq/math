module

public import Witness.UnitRadical

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open BinaryMass Finset
variable {n q : ℕ} [Finite K]

def lengthBits (q n : ℕ) := (q^exponent n).log2+1

theorem prime_count (h : FieldSize K q) (hn : 6≤n) (hm : 100 ≤ lengthBits q n) :
    20*(largePrimes (Nat.card (PSU K n))).card ≤ lengthBits q n*(lengthBits q n+1) := by
  let r := Nat.card (PSU K n)
  let m := lengthBits q n
  have hp := h.two
  have hs : largePrimes r ⊆ (support q n).primeFactors := by
    intro p hh
    obtain ⟨hp',hd,_⟩ := Nat.mem_primeFactors.mp (mem_filter.mp hh).1
    exact Nat.mem_primeFactors.mpr
      ⟨hp',support_dvd h (by omega : 3≤n) hp' hd,(support_pos hp n).ne'⟩
  have hd := (prod_dvd_prod_of_subset _ _ (fun i => i) hs).trans (Nat.prod_primeFactors_dvd _)
  have hb : 1024^(largePrimes r).card ≤ support q n := by
    refine le_trans ?_ (Nat.le_of_dvd (support_pos hp n) hd)
    simpa only [prod_const] using (Finset.prod_le_prod' (s:=largePrimes r)
      (f:=fun _ => 1024) (g:=fun p => p) (fun _ h => (big_spec h).1))
  have hu : q^exponent n<2^m := Nat.lt_log2_self
  have he : exponent n ≤ m := ((Nat.pow_lt_pow_iff_right (by decide : (1:ℕ)<2)).mp
    ((Nat.pow_le_pow_left hp _).trans_lt hu)).le
  apply (Nat.pow_le_pow_iff_right (by decide : (1:ℕ)<2)).mp
  change 2^(20*(largePrimes r).card) ≤ 2^(m*(m+1))
  rw [show 20*(largePrimes r).card=10*(largePrimes r).card*2 by ring,pow_mul,pow_mul]
  refine (Nat.pow_le_pow_left (hb.trans (support_bound hp n)) 2).trans ?_
  rw [←pow_mul]
  refine (Nat.pow_le_pow_right (by omega : 0<q) (support_room hn hm he)).trans ?_
  rw [pow_mul,pow_mul]
  exact Nat.pow_le_pow_left hu.le _

#print axioms prime_count

end
end HS.AlmostSimple.Hermitian
