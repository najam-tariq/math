module

public import Witness.UnitPrices

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open FieldGeometry BinaryMass Finset Real
variable {q n w D c Q : ℕ}

theorem Enough.expand (h : Enough n Q w D c) (hq : 1<q) (hw : 0<w) (hl : Q≤q) :
    (2^c*w^D)^2 * q^charge n < (q^exponent n)^D := by
  unfold Enough at h
  have hc : charge n ≤ exponent n*D := by
    by_contra! hlt
    rw [Nat.sub_eq_zero_of_le hlt.le,pow_zero] at h
    exact Nat.not_lt_of_le (show 0 < (2^c*w^D)^2 by positivity) h
  rw [←pow_mul,←Nat.sub_add_cancel hc,pow_add q (_-_) ]
  exact Nat.mul_lt_mul_of_pos_right (h.trans_le (Nat.pow_le_pow_left hl _)) (pow_pos (by omega) _)

theorem unit_radical [Finite K] (h : FieldSize K q) (hn : 3≤n) :
    (∏ p∈(Nat.card (PSU K n)).primeFactors,p)^2 ≤ q^charge n := by
  have hs : (Nat.card (PSU K n)).primeFactors ⊆ (support q n).primeFactors := by
    intro p hh
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hh
    exact Nat.mem_primeFactors.mpr ⟨hp,support_dvd h hn hp hd,(support_pos h.two n).ne'⟩
  have hd := (prod_dvd_prod_of_subset _ _ (fun i => i) hs).trans (Nat.prod_primeFactors_dvd _)
  rw [charge,pow_mul]
  exact Nat.pow_le_pow_left ((Nat.le_of_dvd (support_pos h.two n) hd).trans (support_bound h.two n)) 2

theorem estimate_at {m r k : ℕ} (hc : Accept D k c) (hk : k≤10)
    (hr : (∏ p∈r.primeFactors,p)^2 ≤ q^charge n)
    (ht : (2^c*w^D)^2 * q^charge n < m^D) :
    (∏ p∈r.primeFactors, factor p)*(w:ℝ) < √((m:ℕ):ℝ) := by
  let R := ∏ p∈r.primeFactors,p
  have hnum : (2^c*w^D)^2 * R^2 < (m)^D :=
    (Nat.mul_le_mul_left _ hr).trans_lt ht
  have hnum' : ((2:ℝ)^c*(w:ℝ)^D)^2 * (R:ℝ)^2 < ((m:ℕ):ℝ)^D := by exact_mod_cast hnum
  by_contra! ht'
  have hp := pow_le_pow_left₀ (Real.sqrt_nonneg _) ht' D
  rw [mul_pow] at hp
  have hp' := hp.trans (mul_le_mul_of_nonneg_right (weighted_bound hc hk) (by positivity))
  have hz := pow_le_pow_left₀ (by positivity) hp' 2
  rw [←pow_mul,mul_comm D 2,pow_mul,Real.sq_sqrt (by positivity)] at hz
  exact hnum'.not_ge (hz.trans_eq (by unfold R; ring))

theorem estimate {r k : ℕ} (hc : Accept D k c) (hk : k≤10)
    (hq : 1<q) (hr : (∏ p∈r.primeFactors,p)^2 ≤ q^charge n)
    (ht : Enough n Q w D c) (hw : 0<w) (hl : Q≤q) :
    (∏ p∈r.primeFactors, factor p)*(w:ℝ) < √((q^exponent n:ℕ):ℝ) :=
  estimate_at hc hk hr (ht.expand hq hw hl)

#print axioms estimate_at
#print axioms estimate
#print axioms unit_radical

end
end HS.AlmostSimple.Hermitian
