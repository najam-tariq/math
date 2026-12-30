import Witness.LanfordForwardColumns

namespace FeigenbaumTangency
noncomputable section
namespace LanfordGrid

/-- Add an uncertainty term in the same units as the rounded radius. -/
def Ball.inflate (a : Ball) (extra : ℤ) : Ball := ⟨a.center,a.radius+extra⟩

theorem Ball.inflate_sound {a : Ball} {u v : WienerCoeffs} {extra : ℤ}
    (ha : a.Encloses u) (h : ‖v-u‖≤(extra:ℝ)/(unit:ℝ)) :
    (a.inflate extra).Encloses v := by
  change ‖v-a.rep‖≤(((a.radius+extra:ℤ):ℝ)/(unit:ℝ))
  rw [Int.cast_add,add_div,add_comm]
  have ht := norm_add_le (v-u) (u-a.rep)
  rw [sub_add_sub_cancel] at ht
  exact ht.trans (add_le_add h ha)

/-- When the scale is enclosed by a real interval around a rational,
the additional propagated radius is its error times the input norm. -/
def Ball.scaleUncertain (cap : ℕ) (k d error : ℤ) (a : Ball) : Ball :=
  (a.scale cap k d).inflate (quotientUpper (error*a.size) unit)

theorem Ball.scaleUncertain_sound (cap : ℕ) (k : ℤ) {d error : ℤ} (hd : 0 < d)
    {a : Ball} {u : WienerCoeffs} {x : ℝ} (ha : a.Encloses u)
    (hx : |x-(k:ℝ)/(d:ℝ)|≤(error:ℝ)/(unit:ℝ)) :
    (a.scaleUncertain cap k d error).Encloses (x • u) := by
  let z := (k:ℝ)/(d:ℝ)
  have he := (abs_nonneg (x-z)).trans hx
  have hMul := mul_le_mul hx (Ball.normUpper ha) (norm_nonneg _) he
  have hRound := div_le_div_of_nonneg_right (quotientUpper_sound (error*a.size) unit unit_pos) unitR_pos.le
  refine Ball.inflate_sound (Ball.scale_sound cap k hd ha) ?_
  rw [←sub_smul,norm_smul,Real.norm_eq_abs]
  refine hMul.trans ?_
  refine hRound.trans_eq' ?_
  push_cast [Ball.size]
  ring

/-- The outer series itself may vary over a full Wiener ball.
Only its finite center is evaluated by Horner. -/
def Ball.compUncertain (cap : ℕ) (a z : Ball) : Ball :=
  (z.horner cap a.center).inflate a.radius

theorem Ball.compUncertain_sound (cap : ℕ) {a z : Ball} {u v : WienerCoeffs}
    (ha : a.Encloses u) (hz : z.Encloses v) (hv : ‖v‖≤1) :
    (a.compUncertain cap z).Encloses (wienerComp u v) := by
  refine Ball.inflate_sound (Ball.horner_sound cap hz hv a.center) ?_
  change ‖wienerComp u v-wienerComp a.rep v‖≤_
  rw [←wienerComp_sub_outer hv]
  exact (wienerComp_norm_le _ _ hv).trans ha

/-- The error of the derivative of the outer series grows by the reciprocal
disk margin. A certified integer majorant suffices for the rounded radius. -/
def Ball.innerDerivativeUncertain (cap : ℕ) (a z : Ball) (K : ℤ) : Ball :=
  (z.horner cap (derivativeRow a.center)).inflate (K*a.radius)

theorem Ball.innerDerivativeUncertain_sound (cap : ℕ) {a z : Ball} {u v : WienerCoeffs}
    {R : ℝ} {K : ℤ}
    (ha : a.Encloses u) (hz : z.Encloses v) (hv : ‖v‖≤R) (hR : R<1)
    (hK : 1/(1-R)≤(K:ℝ)) :
    (a.innerDerivativeUncertain cap z K).Encloses (wienerCompInnerDerivative u v) := by
  have h := Ball.horner_sound cap hz (hv.trans hR.le) (derivativeRow a.center)
  rw [row_innerDerivative] at h
  refine Ball.inflate_sound h ?_
  change ‖wienerCompInnerDerivative u v-wienerCompInnerDerivative a.rep v‖≤_
  rw [←wienerCompInnerDerivative_sub_outer (hv.trans_lt hR),Int.cast_mul,mul_div_assoc]
  refine (wienerCompInnerDerivative_norm_le hv hR).trans ?_
  exact mul_le_mul hK ((wienerTail_sum_le_norm _).trans ha) (tsum_nonneg fun _ => abs_nonneg _)
    ((by positivity [sub_pos.mpr hR] : 0≤1/(1-R)).trans hK)

#print axioms Ball.scaleUncertain_sound
#print axioms Ball.compUncertain_sound
#print axioms Ball.innerDerivativeUncertain_sound

end LanfordGrid
end
end FeigenbaumTangency
