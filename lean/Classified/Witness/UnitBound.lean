module

public import Witness.UnitDegree
public import Witness.ProjectiveFieldSolvable

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open BinaryMass Finset
variable {n q m r : ℕ}

theorem ambient [Finite K] (h : FieldSize K q) (n : ℕ) :
    Nat.card (PSU K n) ≤ q^(2*n*n) := by
  have h1 : Nat.card (PSU K n) ≤ Nat.card (SU K n) :=
    Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective _)
  have h2 : Nat.card (SU K n) ≤ Nat.card (Fin n → Fin n → K) :=
    Nat.card_le_card_of_injective (fun g : SU K n => g.val)
      (fun _ _ e => Subtype.ext e)
  rw [Nat.card_fun,Nat.card_fun,Nat.card_fin,h.card,←pow_mul,←pow_mul,←mul_assoc] at h2
  exact h1.trans h2

theorem unit_count (hr : 0<r) (he : r≤q^(2*n*n)) (hu : q<2^m) (hm : 4*n*n ≤ m+1) :
    20*(largePrimes r).card ≤ m*(m+1) := by
  have hd : (∏ p ∈ largePrimes r, p) ∣ r :=
    (prod_dvd_prod_of_subset _ _ (fun i => i) (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd _)
  have hb : 1024^(largePrimes r).card ≤ r := by
    refine le_trans ?_ (Nat.le_of_dvd hr hd)
    simpa only [prod_const] using (Finset.prod_le_prod' (s:=largePrimes r)
      (f:=fun _ => 1024) (g:=fun p => p) (fun _ h => (big_spec h).1))
  apply (Nat.pow_le_pow_iff_right (by decide : (1:ℕ)<2)).mp
  rw [show 20*(largePrimes r).card=10*(largePrimes r).card*2 by ring,pow_mul,pow_mul]
  refine (Nat.pow_le_pow_left (hb.trans (he.trans (Nat.pow_le_pow_left hu.le _))) 2).trans ?_
  rw [←pow_mul,←pow_mul,show m*(2*n*n*2)=m*(4*n*n) by ring]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hm)

#print axioms ambient
#print axioms unit_count

end
end HS.AlmostSimple.Hermitian
