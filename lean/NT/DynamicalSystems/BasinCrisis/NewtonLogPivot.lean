import NT.DynamicalSystems.BasinCrisis.NewtonLogBlockOperator
import NT.DynamicalSystems.BasinCrisis.CoupledNewtonReference

namespace BasinCrisis

noncomputable section

namespace NewtonSlowOperatorFrame

private theorem mulBound {s : ℝ} {a b : StripFunction s} {c d : ℝ} (ha : ‖a‖ ≤ c) (hb : ‖b‖ ≤ d) :
    ‖a*b‖ ≤ c*d :=
  (norm_mul_le _ _).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

/-- Compare the full log response with a reference height response.
This separates the change in the direct slow derivative, the retained
slow graph response, and the change of the inverse multiplier. -/
theorem logBlockResponse_reference_error {s α b d e δ : ℝ} (F : NewtonSlowOperatorFrame s α)
    (H : NewtonBlockIncrement s) (r : NewtonAnalytic s)
    (hH : NormalBlockBound (newtonIncrementBlock H) d) (hr : ‖r.val‖ ≤ b)
    (hDirect : ‖H.2.2.2.val - r.val‖ ≤ e) (hn : ‖F.nSlow.val - 1‖ ≤ δ) :
    ‖(F.logBlockResponse H).val - r.val‖ ≤ (32/27)*(e+(13/32)*d+δ*b) := by
  let n := F.nSlow.val
  let inv := F.invSlow.val
  let v := (F.slopeResponse H).val
  let u := H.2.2.2.val + F.P.val*H.2.2.1.val + F.N.c.val*v
  have hi : ‖inv‖ ≤ (32/27 : ℝ) := by
    simpa [inv, invSlow] using newtonAnalyticReciprocal_bound F.nSlow (by norm_num)
      (fun z => slow_multiplier_lower (F.slowNear z))
  have hc : ‖F.N.c.val‖ ≤ 1/8 :=
    (BoundedContinuousFunction.norm_le (by norm_num)).2 fun z => (F.near z).c
  have hProd : inv * n = 1 := by
    ext z
    have h : n z ≠ 0 := slow_multiplier_nonzero (F.slowNear z)
    change (n z)⁻¹ * n z = (1:ℂ)
    exact inv_mul_cancel₀ h
  have hid : inv*u-r.val = inv*(u-n*r.val) := by
    rw [mul_sub, ← mul_assoc, hProd, one_mul]
  have hsplit : u-n*r.val =
      (H.2.2.2.val-r.val) + (F.P.val*H.2.2.1.val + F.N.c.val*v) - (n-1)*r.val := by
    dsimp only [u]
    ring
  have hp : ‖F.P.val*H.2.2.1.val‖ ≤ (1/4)*d := mulBound F.small hH.c
  have hv : ‖F.N.c.val*v‖ ≤ (1/8)*((5/4)*d) := mulBound hc (F.slopeResponse_bound H hH)
  have hs : ‖F.P.val*H.2.2.1.val + F.N.c.val*v‖ ≤ (13/32)*d :=
    (norm_add_le _ _).trans ((add_le_add hp hv).trans_eq (by ring))
  have hB : ‖u-n*r.val‖ ≤ e+(13/32)*d+δ*b := by
    rw [hsplit]
    exact (norm_sub_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add hDirect hs)) (mulBound hn hr))
  change ‖inv*u-r.val‖ ≤ _
  rw [hid]
  exact mulBound hi hB

/-- A sufficient bound for the actual logarithmic pivot when the slow
component of its free direction is normalized to have mean one. -/
theorem logBlockResponse_third_pivot {s α ε b d e δ : ℝ} (hs : 0 < s) (hε : 0 < ε)
    (F : NewtonSlowOperatorFrame s α) (H : NewtonBlockIncrement s) (y : NewtonAnalytic s)
    (hm : newtonMean hs y = 1)
    (hH : NormalBlockBound (newtonIncrementBlock H) d)
    (hr : ‖((-(2*(ε:ℂ))) • y).val‖ ≤ b)
    (hDirect : ‖H.2.2.2.val - ((-(2*(ε:ℂ))) • y).val‖ ≤ e)
    (hn : ‖F.nSlow.val - 1‖ ≤ δ)
    (hclose : (32/27)*(e+(13/32)*d+δ*b) ≤ ε) :
    ε ≤ ‖newtonMean hs (F.logBlockResponse H)‖ := by
  let r := (-(2*(ε:ℂ))) • y
  have hm' : newtonMean hs r = -(2*(ε:ℂ)) := by
    change newtonMean hs ((-(2*(ε:ℂ))) • y) = _
    rw [map_smul, hm, smul_eq_mul, mul_one]
  have hE := (F.logBlockResponse_reference_error H r hH hr hDirect hn).trans hclose
  have he : ‖newtonMean hs (F.logBlockResponse H) - (-(2*(ε:ℂ)))‖ ≤ ε := by
    rw [← hm', ← map_sub]
    exact (norm_stripMean_le hs ((F.logBlockResponse H)-r).val).trans hE
  have hh := norm_sub_norm_le (-(2*(ε:ℂ))) (newtonMean hs (F.logBlockResponse H))
  have hr2 : (2*(ε:ℂ)) = ((2*ε:ℝ):ℂ) := by push_cast; rfl
  rw [norm_sub_rev, norm_neg, hr2, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hh
  rw [← hr2] at hh
  linarith

#print axioms logBlockResponse_reference_error
#print axioms logBlockResponse_third_pivot

end NewtonSlowOperatorFrame
end
end BasinCrisis
