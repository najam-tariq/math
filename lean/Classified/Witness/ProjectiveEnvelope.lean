module

public import Witness.ProjectiveRadical

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators Pointwise commutatorElement
namespace HS.AlmostSimple.FieldGeometry

open FieldRankOne
variable {K : Type} [Field K] {n : ℕ}

open BinaryMass Finset Real
noncomputable section

def Test (n q w D c : ℕ) : Prop :=
  (2^c * w^D)^2 < q^((n-1)*D-(n*(n+1)+2))

instance (n q w D c : ℕ) : Decidable (Test n q w D c) := by unfold Test; infer_instance

theorem Test.mono {q w D c Q : ℕ} (h : Test n q w D c) (hq : q≤Q) : Test n Q w D c :=
  Nat.lt_of_lt_of_le h (Nat.pow_le_pow_left hq _)

theorem Test.expand {q w D c : ℕ} (h : Test n q w D c) (hq : 1<q) (hw : 0<w) :
    (2^c * w^D)^2 * q^(n*(n+1)+2) < (q^(n-1))^D := by
  unfold Test at h
  have hc : n*(n+1)+2 ≤ (n-1)*D := by
    by_contra! hlt
    rw [Nat.sub_eq_zero_of_le hlt.le,pow_zero] at h
    exact Nat.not_lt_of_le (show 0 < (2^c*w^D)^2 by positivity) h
  rw [←pow_mul,←Nat.sub_add_cancel hc,pow_add q (_-_) ]
  exact Nat.mul_lt_mul_of_pos_right h (pow_pos (show 0<q by omega) _)

theorem weighted_bound {r D k c : ℕ} (hc : Accept D k c) (hk : k≤10) :
    (∏ p∈r.primeFactors, factor p)^D ≤ 2^c * ((∏ p∈r.primeFactors,p : ℕ):ℝ) := by
  rw [←Finset.prod_pow,Nat.cast_prod]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (excess_bound hc hk r) (by positivity))
  rw [←Finset.prod_mul_distrib]
  apply prod_le_prod₀
  · intro p hp
    exact pow_nonneg (zero_le_one.trans (one_le_factor (Nat.mem_primeFactors.mp hp).1.two_le)) _
  intro p hp
  exact (div_le_iff₀ (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.pos)).mp (le_max_right _ _)

theorem priced_radical {r q w D k c m : ℕ} (hc : Accept D k c) (hk : k≤10)
    (hq : 1<q) (hr : r ∣ linearSize q n)
    (ht : (2^c*w^D)^2 * q^(n*(n+1)+2) < m^D) :
    (∏ p∈r.primeFactors, factor p)*(w:ℝ) < √(m:ℝ) := by
  let R := ∏ p∈r.primeFactors,p
  have hnum : (2^c*w^D)^2 * R^2 < m^D :=
    (Nat.mul_le_mul_left _ (radical_bound hq hr)).trans_lt ht
  have hnum' : ((2:ℝ)^c*(w:ℝ)^D)^2 * (R:ℝ)^2 < (m:ℝ)^D := by exact_mod_cast hnum
  by_contra! h
  have hp := pow_le_pow_left₀ (Real.sqrt_nonneg _) h D
  rw [mul_pow] at hp
  have hp' := hp.trans (mul_le_mul_of_nonneg_right (weighted_bound hc hk) (by positivity))
  have hz := pow_le_pow_left₀ (by positivity) hp' 2
  rw [←pow_mul,mul_comm D 2,pow_mul,Real.sq_sqrt (by positivity)] at hz
  apply hnum'.not_ge
  exact hz.trans_eq (by unfold R; ring)

theorem envelope {r q w D k c : ℕ} (hc : Accept D k c) (hk : k≤10)
    (hq : 1<q) (hr : r ∣ linearSize q n) (hw : 0<w) (ht : Test n q w D c) :
    (∏ p∈r.primeFactors, factor p)*(w:ℝ) < √((q^(n-1):ℕ):ℝ) := by
  exact priced_radical hc hk hq hr (ht.expand hq hw)

#print axioms priced_radical
#print axioms envelope
end

end HS.AlmostSimple.FieldGeometry
