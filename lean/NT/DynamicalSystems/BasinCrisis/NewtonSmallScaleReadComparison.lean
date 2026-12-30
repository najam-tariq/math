import NT.DynamicalSystems.BasinCrisis.NewtonStageRawPairBounds

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

/-- A sufficiently small log scale has a uniformly bounded actual
analytic exponential. -/
theorem newton_exp_small_log_norm {s : ℝ} (u : NewtonAnalytic s)
    (h : ‖u.val‖ ≤ 1/16) : ‖(newtonAnalyticExp u).val‖ ≤ 2 := by
  apply (BoundedContinuousFunction.norm_le (by norm_num)).2
  intro z
  have hu := (u.val.norm_coe_le_norm z).trans h
  have hh := Complex.norm_exp_sub_one_le (hu.trans (by norm_num))
  have h₂ := norm_sub_norm_le (Complex.exp (u.val z)) (1:ℂ)
  rw [norm_one] at h₂
  rw [newtonAnalyticExp_eval]
  linarith

theorem newton_exp_difference_of_small_logs {s : ℝ} (u v : NewtonAnalytic s)
    (hu : ‖u.val‖ ≤ 1/16) (hv : ‖v.val‖ ≤ 1/16) :
    ‖(newtonAnalyticExp u-newtonAnalyticExp v).val‖ ≤ 4*‖(u-v).val‖ := by
  have hd : ‖(u-v).val‖ < 1 := by
    have h := (norm_sub_le u.val v.val).trans (add_le_add hu hv)
    exact h.trans_lt (by norm_num)
  exact newton_analytic_exp_difference u v hd (newton_exp_small_log_norm v hv)

/-- Supply the frame comparison from the bounded primitive
coefficients and the two actual shifted log scales. -/
theorem read_frame_comparison_of_small_logs {s α β K D : ℝ}
    (X : NewtonCoefficientInput s α) (Y : NewtonCoefficientInput s β)
    (hK : 2 ≤ K) (hD : 0 ≤ D)
    (hk : ‖X.k.val‖ ≤ K) (hl : ‖Y.k.val‖ ≤ K) (hdk : ‖(X.k-Y.k).val‖ ≤ D)
    (ht : newtonVectorSup X.raw.tangent ≤ K) (ht' : newtonVectorSup Y.raw.tangent ≤ K)
    (hdt : newtonVectorSup (X.raw.tangent-Y.raw.tangent) ≤ D)
    (hP : ‖X.tilt.val‖ ≤ 1/4) (hQ : ‖Y.tilt.val‖ ≤ 1/4)
    (hDP : ‖(X.tilt-Y.tilt).val‖ ≤ D) (hDS : ‖(X.tiltShift-Y.tiltShift).val‖ ≤ D)
    (hu : ‖X.logScale.val‖ ≤ 1/16) (hv : ‖Y.logScale.val‖ ≤ 1/16)
    (hdu : ‖(X.logScale-Y.logScale).val‖ ≤ D)
    (hds : ‖(X.logShift-Y.logShift).val‖ ≤ D) :
    NewtonReadFrameComparison X Y K (4*D) := by
  have hD₁ : D ≤ 4*D := by linarith
  have hK₁ : (1/4:ℝ) ≤ K := by linarith
  have hP' : ‖X.tiltShift.val‖ ≤ 1/4 := (stripShift_norm_le α _).trans hP
  have hU : ‖(-X.logShift).val‖ ≤ 1/16 := by
    change ‖-X.logShift.val‖ ≤ _
    rw [norm_neg]
    exact (stripShift_norm_le α _).trans hu
  have hV : ‖(-Y.logShift).val‖ ≤ 1/16 := by
    change ‖-Y.logShift.val‖ ≤ _
    rw [norm_neg]
    exact (stripShift_norm_le β _).trans hv
  have hdS : ‖((-X.logShift)-(-Y.logShift)).val‖ ≤ D := by
    change ‖-X.logShift.val- -Y.logShift.val‖ ≤ _
    rw [show -X.logShift.val- -Y.logShift.val=-(X.logShift.val-Y.logShift.val) by ring,norm_neg]
    exact hds
  exact ⟨by linarith,hk,hl,hdk.trans hD₁,ht,ht',hdt.trans hD₁,hP.trans hK₁,hQ.trans hK₁,
    hDP.trans hD₁,hP'.trans hK₁,hDS.trans hD₁,(newton_exp_small_log_norm _ hu).trans hK,
    (newton_exp_difference_of_small_logs _ _ hu hv).trans (mul_le_mul_of_nonneg_left hdu (by norm_num)),
    (newton_exp_small_log_norm _ hU).trans hK,
    (newton_exp_difference_of_small_logs _ _ hU hV).trans (mul_le_mul_of_nonneg_left hdS (by norm_num))⟩

#print axioms read_frame_comparison_of_small_logs

end
end CoupledNewtonData
end BasinCrisis
