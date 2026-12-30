import NT.DynamicalSystems.BasinCrisis.NewtonSlowMultiplierRemainderRotation

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

set_option maxHeartbeats 900000 in
/-- The actual unnormalized linear multiplier response changes with
the block increment and with the old frame. The frame cost
multiplies the size of the old direction. -/
theorem slow_linear_multiplier_response_rotation {R t s α β V d E : ℝ}
    (ht : t < R) (hs : s < t) {F : NewtonSlowOperatorFrame R α} {F' : NewtonSlowOperatorFrame R β}
    (hL : F'.L = F.L) (hF : NewtonLogRotationInputs F F' V)
    {H K : NewtonBlockIncrement R}
    (hd : NormalBlockBound (newtonIncrementBlock K) d)
    (he : NormalBlockBound (newtonIncrementBlock (H-K)) E) :
    let C := 8*E+64*d*(V+‖F'.P.val‖/((R-t)/2)*|α-β|+(((t-s)/2)⁻¹)*|α-β|)
    ‖(newtonRestrict (hs.trans ht).le
      (slowLinearMultiplierResponse F H-slowLinearMultiplierResponse F' K)).val‖ ≤
      2*C+(10/3)*V*d := by
  let r := newtonRestrict (hs.trans ht).le
  let C := 8*E+64*d*(V+‖F'.P.val‖/((R-t)/2)*|α-β|+(((t-s)/2)⁻¹)*|α-β|)
  have hl : ‖(r (F.logBlockResponse H-F'.logBlockResponse K)).val‖ ≤ C :=
    slow_log_response_rotation_variation ht hs F F' hL hF.normal hd he
  have hl' : ‖(r (F'.logBlockResponse K)).val‖ ≤ (5/3)*d :=
    (newtonRestrict_val_norm_le _ _).trans (F'.logBlockResponse_bound K hd)
  have hN : ‖F.nSlow.val‖ ≤ 2 := by
    apply (BoundedContinuousFunction.norm_le (by norm_num)).2
    intro z
    have h := norm_sub_norm_le (F.nSlow.val z) (1:ℂ)
    rw [norm_one] at h
    linarith [F.slowNear z]
  have hn : ‖(r F.nSlow).val‖ ≤ 2 := (newtonRestrict_val_norm_le _ _).trans hN
  have hnn : ‖(r F.nSlow-r F'.nSlow).val‖ ≤ 2*V := by
    rw [← map_sub r]
    exact (newtonRestrict_val_norm_le _ _).trans hF.multipliers.2
  rw [map_sub r] at hl
  change ‖(r (F.nSlow*F.logBlockResponse H-F'.nSlow*F'.logBlockResponse K)).val‖ ≤ _
  rw [map_sub r,map_mul r,map_mul r]
  exact (strip_product_difference hn hl' hnn hl).trans_eq (by ring)

set_option maxHeartbeats 1500000 in
/-- The actual pointwise multiplier prediction errors in the two
solved scale rows. The nonlinear part is controlled by the actual
slow graphs; the remaining input is the comparison of the errors
in the predicted ambient normal blocks. -/
theorem slow_actual_multiplier_prediction_rotation
    {R t s α β V d E d₀ E₀ : ℝ}
    (ht : t < R) (hs : s < t)
    {F G : NewtonSlowOperatorFrame R α} {F' G' : NewtonSlowOperatorFrame R β}
    (hL : F'.L = F.L) (hF : NewtonLogRotationInputs F F' V) (hG : NewtonLogRotationInputs G G' V)
    (hd : NormalBlockBound (newtonIncrementBlock (slowExactIncrement F G)) d)
    (hd' : NormalBlockBound (newtonIncrementBlock (slowExactIncrement F' G')) d)
    (he : NormalBlockBound (newtonIncrementBlock (slowExactIncrement F G-slowExactIncrement F' G')) E)
    (H K : NewtonBlockIncrement R)
    (hd₀ : NormalBlockBound (newtonIncrementBlock (slowExactIncrement F' G'-K)) d₀)
    (he₀ : NormalBlockBound (newtonIncrementBlock
      ((slowExactIncrement F G-H)-(slowExactIncrement F' G'-K))) E₀)
    (z : fourierStrip s) :
    let w := stripInclusion (hs.trans ht).le z
    let Bt := ((R-t)/2)⁻¹*|α-β|
    let Bs := ((t-s)/2)⁻¹*|α-β|
    let C := 8*E+132*d*V+4*d*Bt
    let Z := 12*d*C+20*d*E+336*d^2*V+5*d^2*Bs
    let Q := 8*E₀+64*d₀*(V+‖F'.P.val‖/((R-t)/2)*|α-β|+Bs)
    ‖newtonMultiplierPredictionError F G H w-newtonMultiplierPredictionError F' G' K w‖ ≤
      (d*C+2*d*E+Z/8+5*d^2*V)+(2*Q+(10/3)*V*d₀) := by
  let r := newtonRestrict (hs.trans ht).le
  let w := stripInclusion (hs.trans ht).le z
  let P := slowExactMultiplierRemainder F G
  let Q := slowExactMultiplierRemainder F' G'
  let J := slowLinearMultiplierResponse F (slowExactIncrement F G-H)
  let J' := slowLinearMultiplierResponse F' (slowExactIncrement F' G'-K)
  have hP := slow_exact_multiplier_remainder_rotation ht hs hF hG hd hd' he
  have hJ := slow_linear_multiplier_response_rotation ht hs hL hF hd₀ he₀
  have hP' := ((r (P-Q)).val.norm_coe_le_norm z).trans hP
  have hJ' := ((r (J-J')).val.norm_coe_le_norm z).trans hJ
  change ‖newtonMultiplierPredictionError F G H w-newtonMultiplierPredictionError F' G' K w‖ ≤ _
  rw [slow_multiplier_prediction_error_split F G H w,slow_multiplier_prediction_error_split F' G' K w]
  change ‖P.val w+J.val w-(Q.val w+J'.val w)‖ ≤ _
  rw [show P.val w+J.val w-(Q.val w+J'.val w) = (P.val w-Q.val w)+(J.val w-J'.val w) by ring]
  exact (norm_add_le _ _).trans (add_le_add hP' hJ')

set_option maxHeartbeats 1400000 in
/-- Apply the mixed prediction estimate to the actual solved scale
residuals. Only the ambient normal prediction discrepancy remains
as a second-order input to this comparison. -/
theorem slow_solved_scale_rotation_from_ambient_error
    {R t s α β V d E d₀ E₀ M : ℝ}
    (ht : t < R) (hs : s < t)
    {F G : NewtonSlowOperatorFrame R α} {F' G' : NewtonSlowOperatorFrame R β}
    (hL : F'.L = F.L) (hF : NewtonLogRotationInputs F F' V) (hG : NewtonLogRotationInputs G G' V)
    (hd : NormalBlockBound (newtonIncrementBlock (slowExactIncrement F G)) d)
    (hd' : NormalBlockBound (newtonIncrementBlock (slowExactIncrement F' G')) d)
    (he : NormalBlockBound (newtonIncrementBlock (slowExactIncrement F G-slowExactIncrement F' G')) E)
    (H K : NewtonBlockIncrement R) (u v η ζ : NewtonAnalytic R)
    (hd₀ : NormalBlockBound (newtonIncrementBlock (slowExactIncrement F' G'-K)) d₀)
    (he₀ : NormalBlockBound (newtonIncrementBlock
      ((slowExactIncrement F G-H)-(slowExactIncrement F' G'-K))) E₀)
    (hFrow : newtonCohomology R α η+F.logBlockResponse H = -newtonSampleScaleDefect F u)
    (hGrow : newtonCohomology R β ζ+F'.logBlockResponse K = -newtonSampleScaleDefect F' v)
    (z : fourierStrip s) (hM : M ≤ 11/32)
    (hw : ‖G.nSlow.val (stripInclusion (hs.trans ht).le z)-
      F.nSlow.val (stripInclusion (hs.trans ht).le z)‖ ≤ M)
    (hv : ‖G'.nSlow.val (stripInclusion (hs.trans ht).le z)-
      F'.nSlow.val (stripInclusion (hs.trans ht).le z)‖ ≤ M) :
    let w := stripInclusion (hs.trans ht).le z
    let x := F.nSlow.val w
    let y := F'.nSlow.val w
    let a := G.nSlow.val w-x
    let b := G'.nSlow.val w-y
    let C := 8*E+132*d*V+4*d*(((R-t)/2)⁻¹*|α-β|)
    let Z := 12*d*C+20*d*E+336*d^2*V+5*d^2*(((t-s)/2)⁻¹*|α-β|)
    let Q := 8*E₀+64*d₀*(V+‖F'.P.val‖/((R-t)/2)*|α-β|+(((t-s)/2)⁻¹)*|α-β|)
    let P := (d*C+2*d*E+Z/8+5*d^2*V)+(2*Q+(10/3)*V*d₀)
    ‖(newtonSampleScaleDefect G (u+η)).val w-(newtonSampleScaleDefect G' (v+ζ)).val w‖ ≤
      (4*M*‖a-b‖+16*‖b‖^2*‖x-y‖)+(2*P+4*‖newtonMultiplierPredictionError F' G' K w‖*‖x-y‖) := by
  let w := stripInclusion (hs.trans ht).le z
  have p := slow_actual_multiplier_prediction_rotation ht hs hL hF hG hd hd' he H K hd₀ he₀ z
  exact (newton_actual_scale_mixed_bound F G F' G' u v η ζ H K hFrow hGrow w hM hw hv).trans
    (add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left p (by norm_num)) le_rfl))

#print axioms slow_linear_multiplier_response_rotation
#print axioms slow_actual_multiplier_prediction_rotation
#print axioms slow_solved_scale_rotation_from_ambient_error

end
end CoupledNewtonData
end BasinCrisis
