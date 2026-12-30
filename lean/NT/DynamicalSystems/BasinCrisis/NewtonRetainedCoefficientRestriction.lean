import NT.DynamicalSystems.BasinCrisis.NewtonTopCoefficientVariation

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

theorem newtonAnalyticExp_restrict {R s : ℝ} (h : s ≤ R) (f : NewtonAnalytic R) :
    newtonAnalyticExp (newtonRestrict h f) = newtonRestrict h (newtonAnalyticExp f) := by
  apply Subtype.ext
  ext z
  change (newtonAnalyticExp (newtonRestrict h f)).val z =
      (newtonAnalyticExp f).val (stripInclusion h z)
  rw [newtonAnalyticExp_eval,newtonAnalyticExp_eval]
  rfl

namespace NewtonCoefficientInput

def restrict {R s α : ℝ} (X : NewtonCoefficientInput R α) (h : s ≤ R) :
    NewtonCoefficientInput s α :=
  ⟨X.raw.restrict h,newtonRestrict h X.k,newtonRestrict h X.tilt,
    newtonRestrict h X.logScale,newtonAnalyticVectorRestrict h X.defect⟩

theorem exp_logShift_restrict {R s α : ℝ} (X : NewtonCoefficientInput R α) (h : s ≤ R) :
    newtonAnalyticExp (-(X.restrict h).logShift) =
      newtonRestrict h (newtonAnalyticExp (-X.logShift)) := by
  change newtonAnalyticExp (-(newtonRestrict h X.logShift)) = _
  rw [← map_neg,newtonAnalyticExp_restrict]

theorem shiftedRead_restrict {R s α : ℝ} (X : NewtonCoefficientInput R α) (h : s ≤ R)
    (u : NewtonAnalyticVector R) :
    (X.restrict h).shiftedRead (newtonAnalyticVectorRestrict h u) =
      newtonAnalyticVectorRestrict h (X.shiftedRead u) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change newtonAnalyticExp (-(X.restrict h).logShift)*
      newtonRestrict h (newtonBaseReadAnalytic X.k X.raw.tangent u).2.2 =
    newtonRestrict h (newtonAnalyticExp (-X.logShift)*(newtonBaseReadAnalytic X.k X.raw.tangent u).2.2)
  rw [exp_logShift_restrict,map_mul]

theorem fastDiagonal_restrict {R s α : ℝ} (X : NewtonCoefficientInput R α) (h : s ≤ R) :
    (X.restrict h).fastDiagonal = newtonRestrict h X.fastDiagonal := rfl

set_option maxHeartbeats 700000 in
/-- Restriction commutes with every retained coefficient, including
the exponential scale read. The independent fourth residual is
supplied by the sampled scale equation, outside this read. -/
theorem coefficients_restrict {R s α : ℝ} (X : NewtonCoefficientInput R α) (h : s ≤ R) :
    (X.restrict h).coefficients = X.coefficients.map (newtonRestrict h) := by
  have hm := X.shiftedRead_restrict h X.raw.height
  have hn := X.shiftedRead_restrict h X.raw.angle
  have he := X.shiftedRead_restrict h X.defect
  change (X.restrict h).shiftedRead (X.restrict h).raw.height =
    newtonAnalyticVectorRestrict h (X.shiftedRead X.raw.height) at hm
  change (X.restrict h).shiftedRead (X.restrict h).raw.angle =
    newtonAnalyticVectorRestrict h (X.shiftedRead X.raw.angle) at hn
  change (X.restrict h).shiftedRead (X.restrict h).defect =
    newtonAnalyticVectorRestrict h (X.shiftedRead X.defect) at he
  unfold coefficients CoupledNewtonData.map
  dsimp only
  rw [hm,hn,he,exp_logShift_restrict]
  have hScale : newtonAnalyticExp (X.restrict h).logScale =
      newtonRestrict h (newtonAnalyticExp X.logScale) := newtonAnalyticExp_restrict h X.logScale
  rw [hScale]
  rfl

end NewtonCoefficientInput

/-- The old state's actual fourth residual commutes with restriction
of the slow frame and log scale together. -/
theorem newton_oldState_scaleRhs_restrict {R s t α : ℝ}
    {I : NewtonAdmissiblePath R} {hs : s < R}
    (X : NewtonOldState I hs α) (h : t ≤ s) :
    newtonRestrict h X.coefficients.heightRhs =
      -newtonSampleScaleDefect (X.slowFrame.restrict h) (newtonRestrict h X.scaleLog) := by
  change newtonRestrict h (-newtonSampleScaleDefect X.slowFrame X.scaleLog) = _
  rw [map_neg,newtonSampleScaleDefect_restrict]

#print axioms NewtonCoefficientInput.coefficients_restrict
#print axioms newton_oldState_scaleRhs_restrict

end
end CoupledNewtonData
end BasinCrisis
