module

public import Witness.UnitLowCover

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open FieldGeometry BinaryMass Finset Real
variable {q n w p f Q : ℕ}

theorem price_low (hq : 1<q) (hw : 0<w) (hl : Q≤q)
    (ht : (2^208*w^32)^2 < Q^((n-1)*32-charge n)) :
    (2^208*w^32)^2 * q^charge n < (q^(n-1))^32 := by
  have hc : charge n ≤ (n-1)*32 := by
    by_contra! hlt
    rw [Nat.sub_eq_zero_of_le hlt.le,pow_zero] at ht
    exact Nat.not_lt_of_le (show 0 < (2^208*w^32)^2 by positivity) ht
  rw [←pow_mul,←Nat.sub_add_cancel hc,pow_add q (_-_) ]
  exact Nat.mul_lt_mul_of_pos_right (ht.trans_le (Nat.pow_le_pow_left hl _)) (pow_pos (by omega) _)

theorem low_budget (hp : p.Prime) (he : q=p^f) (hn : 3≤n) (hn' : n≤5)
    (hf : f<99) (hq : 1<q)
    (hc : Low.cut n ≤ q ∨ (n=3 ∧ f=1 ∧ 1025≤q)) :
    ∃ w : ℕ, quotientMassBound (weight n q f) ≤ (w:ℚ) ∧
      (2^208*w^32)^2 * q^charge n < (q^(n-1))^32 := by
  have hg : Nat.gcd (q+1) n ≤ 5 := (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ n)).trans hn'
  rcases hc with hc|⟨rfl,rfl,hc⟩
  · by_cases h : f<35
    · refine ⟨6,?_,?_⟩
      · have hi : f*Nat.gcd (q+1) n < 176 := by nlinarith
        rw [weight,mul_assoc,Nat.cast_ofNat]
        exact cap ⟨_,hi⟩
      interval_cases n <;> apply price_low hq (by decide) hc <;> decide +kernel
    have hl : 2^35≤q := by
      rw [he]
      exact (Nat.pow_le_pow_left hp.two_le 35).trans (Nat.pow_le_pow_right hp.pos (by omega))
    refine ⟨64,?_,?_⟩
    · have ht : weight n q f ≤ 1024 := by unfold weight; nlinarith
      have hu := rat_quotientMassBound_le_real_sqrt (weight n q f)
      have hv : √(weight n q f:ℝ) ≤ 32 := by
        rw [Real.sqrt_le_iff]
        exact ⟨by norm_num,by exact_mod_cast ht⟩
      have hz : (quotientMassBound (weight n q f):ℝ) ≤ 64 := hu.trans (by linarith)
      exact_mod_cast hz
    interval_cases n <;> apply price_low hq (by decide) hl <;> decide +kernel
  refine ⟨2,?_,price_low hq (by decide) hc (by decide +kernel)⟩
  have h3 := Nat.le_of_dvd (by decide : 0<3) (Nat.gcd_dvd_right (q+1) 3)
  rw [Nat.cast_ofNat]
  exact cap_two _ (by unfold weight; omega)

#print axioms low_budget

end
end HS.AlmostSimple.Hermitian
