import NT.DynamicalSystems.BasinCrisis.NewtonLiteralHessianTables

namespace BasinCrisis
namespace CoupledNewtonData
namespace NewtonOldState

noncomputable section

variable {R s α δ ε ρ C e T H : ℝ} {I : NewtonAdmissiblePath R} {h : s < R}

private theorem literal_log_first_bounds (X : NewtonOldState I h α)
    (A : NewtonLiteralFrameNeighborhood I h α X.L δ ε ρ) (hlog : ‖X.scaleLog.val‖ ≤ ρ) :
    ‖X.raw.tangent.2.1.val‖ ≤ ρ ∧ ‖X.raw.tangent.2.2.val‖ ≤ ρ ∧
      ‖X.raw.fast.1.val‖ ≤ 2*ρ ∧ ‖X.raw.slow.1.val‖ ≤ 2*ρ := by
  have hf := X.literal_frame_near A hlog
  have hr := A.radius_nonneg
  refine ⟨(BoundedContinuousFunction.norm_le hr).2 ?_,(BoundedContinuousFunction.norm_le hr).2 ?_,
    (BoundedContinuousFunction.norm_le (by positivity)).2 ?_,
    (BoundedContinuousFunction.norm_le (by positivity)).2 ?_⟩
  · intro z
    have e := ((le_max_left _ _).trans (le_max_right _ _)).trans (hf.tangent z)
    simpa only [NewtonOldState.samples,newtonLiteralFrameSamples,newtonVectorEval,newtonTangentUnit,
      Prod.snd_sub,Prod.fst_sub,sub_zero] using e
  · intro z
    have e := ((le_max_right _ _).trans (le_max_right _ _)).trans (hf.tangent z)
    simpa only [NewtonOldState.samples,newtonLiteralFrameSamples,newtonVectorEval,newtonTangentUnit,
      Prod.snd_sub,sub_zero] using e
  · intro z
    have eq := congrArg Prod.fst (I.sampleFirst_eval h.le ambientFastDirection z)
    change X.raw.fast.1.val z = (X.samples.derivative z newtonFastUnit).1 at eq
    rw [eq]
    exact hf.fastPhase z
  · intro z
    have eq := congrArg Prod.fst (I.sampleFirst_eval h.le ambientSlowDirection z)
    change X.raw.slow.1.val z = (X.samples.derivative z newtonSlowUnit).1 at eq
    rw [eq]
    exact (hf.slowPhase z).trans (by linarith)

private theorem literal_log_scale_bounds (X : NewtonOldState I h α)
    (A : NewtonLiteralFrameNeighborhood I h α X.L δ ε ρ) (hlog : ‖X.scaleLog.val‖ ≤ ρ) :
    ‖(newtonAnalyticExp X.scaleLog-1).val‖ ≤ 2*ρ ∧ ‖(newtonAnalyticExp X.scaleLog).val‖ ≤ 2 := by
  have hpoint (z : fourierStrip s) : ‖Complex.exp (X.scaleLog.val z)-1‖ ≤ 2*ρ := by
    have h := (X.scaleLog.val.norm_coe_le_norm z).trans hlog
    exact (Complex.norm_exp_sub_one_le (h.trans (A.radius_small.trans (by norm_num)))).trans
      (mul_le_mul_of_nonneg_left h (by norm_num))
  constructor
  · apply (BoundedContinuousFunction.norm_le (by linarith [A.radius_nonneg])).2
    intro z
    change ‖(newtonAnalyticExp X.scaleLog).val z-1‖ ≤ 2*ρ
    rw [newtonAnalyticExp_eval]
    exact hpoint z
  · apply (BoundedContinuousFunction.norm_le (by norm_num)).2
    intro z
    rw [newtonAnalyticExp_eval]
    have e := norm_sub_norm_le (Complex.exp (X.scaleLog.val z)) (1:ℂ)
    rw [norm_one] at e
    linarith [hpoint z,A.radius_small]

private theorem literal_log_multiplier_bounds (X : NewtonOldState I h α)
    (A : NewtonLiteralFrameNeighborhood I h α X.L δ ε ρ) (hH : H ≤ s) :
    ‖(X.slowFrame.restrict hH).nSlow.val-1‖ ≤ 2*ρ ∧
      ‖(X.slowFrame.restrict hH).N.c.val‖ ≤ 2*ρ := by
  have hρ := A.radius_nonneg
  have hs := mul_le_mul_of_nonneg_right A.radius_small hρ
  have hc₀ : ρ+4*ρ^2 ≤ (5/4)*ρ := by nlinarith
  have ha₀ : ρ+2*ρ^2 ≤ (9/8)*ρ := by nlinarith
  have hP := X.literal_slope_small A
  constructor
  · apply (BoundedContinuousFunction.norm_le (by positivity)).2
    intro z
    let w := stripInclusion hH z
    let N := X.slowFrame.N
    let P := X.slowFrame.P
    have e := A.normal_entries X.tangentLower w
    have ha : ‖N.a.val w-1‖ ≤ (9/8)*ρ := e.2.2.2.trans ha₀
    have hc : ‖N.c.val w‖ ≤ (5/4)*ρ := e.2.2.1.trans hc₀
    have hp : ‖P.val w‖ ≤ ρ := (P.val.norm_coe_le_norm w).trans hP
    have hb : ‖N.c.val w * P.val w‖ ≤ (5/4)*ρ*ρ := by
      rw [norm_mul]
      exact mul_le_mul hc hp (norm_nonneg _) (by positivity)
    change ‖N.a.val w + N.c.val w*P.val w-1‖ ≤ _
    rw [show N.a.val w + N.c.val w*P.val w-1 =
      (N.a.val w-1)+N.c.val w*P.val w by ring]
    exact (norm_add_le _ _).trans ((add_le_add ha hb).trans (by nlinarith))
  · apply (BoundedContinuousFunction.norm_le (by positivity)).2
    intro z
    exact ((A.normal_entries X.tangentLower (stripInclusion hH z)).2.2.1.trans hc₀).trans
      (by linarith)

set_option maxHeartbeats 1300000 in
/-- Every non-Hessian entry of the actual pure slow test is controlled
by the same moving-frame radius. The only Hessian comparisons needed
are the two checked vertical columns. -/
theorem literal_logPurePivotBounds (X : NewtonOldState I h α)
    (A : NewtonLiteralFrameNeighborhood I h α X.L δ ε ρ) (hlog : ‖X.scaleLog.val‖ ≤ ρ)
    (hT : T ≤ s) (hH : H ≤ s) (he : 0 ≤ e)
    (hHessian : let J := X.logInputs hT hH
      NewtonAmbientColumnTableBound J.fastTable C ∧ NewtonAmbientColumnTableBound J.slowTable C ∧
        newtonVectorSup J.fastTable.stateSlow ≤ e ∧
        newtonVectorSup (J.slowTable.stateSlow -
          ((0,0,(-(2*(ε:ℂ))) • 1):NewtonAnalyticVector H)) ≤ e) :
    AmbientPurePivotBounds (X.logInputs hT hH) ε (2*ρ) C (2*ρ) e e (2*ρ) := by
  let J := X.logInputs hT hH
  have hr := A.radius_nonneg
  obtain ⟨ht₁,ht₂,hf,hg⟩ := X.literal_log_first_bounds A hlog
  obtain ⟨hScale,hExp⟩ := X.literal_log_scale_bounds A hlog
  obtain ⟨hslow,hc⟩ := X.literal_log_multiplier_bounds A hH
  have hk : ‖X.input.k.val‖ ≤ 2 :=
    (newtonAnalyticReciprocal_bound X.raw.tangent.1 (by norm_num : (0:ℝ) < 1/2) X.tangentLower).trans_eq
      (by norm_num)
  have hp := X.literal_slope_small A
  have htilt : ‖(J.PWide*J.scaleWide).val‖ ≤ 2*ρ := by
    have hp' : ‖J.PWide.val‖ ≤ ρ := (newtonRestrict_val_norm_le hT _).trans hp
    have hs' : ‖J.scaleWide.val‖ ≤ 2 := (newtonRestrict_val_norm_le hT _).trans hExp
    exact (norm_mul_le _ _).trans ((mul_le_mul hp' hs' (norm_nonneg _) hr).trans_eq (mul_comm _ _))
  have hscale : ‖(J.scaleWide-1).val‖ ≤ 2*ρ := by
    have e := (newtonRestrict_val_norm_le hT (newtonAnalyticExp X.scaleLog-1)).trans hScale
    rwa [map_sub,map_one] at e
  have hρ₁ : ρ ≤ 1 := A.radius_small.trans (by norm_num)
  exact ⟨by positivity,by positivity,by positivity,(newtonRestrict_val_norm_le hH _).trans hk,
    ((newtonRestrict_val_norm_le hH _).trans ht₁).trans hρ₁,
    ((newtonRestrict_val_norm_le hH _).trans ht₂).trans hρ₁,
    (newtonRestrict_val_norm_le hH _).trans hf,(newtonRestrict_val_norm_le hH _).trans hg,
    hHessian.1,hHessian.2.1,htilt,hscale,hHessian.2.2.1,hHessian.2.2.2,hslow,hc⟩

#print axioms literal_logPurePivotBounds

end
end NewtonOldState
end CoupledNewtonData
end BasinCrisis
