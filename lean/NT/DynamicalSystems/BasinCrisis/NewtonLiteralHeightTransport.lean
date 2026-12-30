import NT.DynamicalSystems.BasinCrisis.NewtonActualScaleRestriction
import NT.DynamicalSystems.BasinCrisis.NewtonOldStateSampling

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

/-- Transport a height solve between two checked representations of
the same smaller log input. The equality of input records carries the
old frozen graph as well as the response tables. -/
theorem literal_scale_row_at_residual_of_input_eq {T H U α : ℝ}
    (J : NewtonAmbientLogInputs T H α) (J' : NewtonAmbientLogInputs T U α)
    (hHT : H < T) (hUH : U ≤ H) (hInput : J.restrict (le_refl T) hUH = J')
    (p : NewtonDirections (NewtonAnalytic T)) (u : NewtonAnalytic H) (η : NewtonAnalytic U)
    (hrow : newtonCohomology U α η + newtonRestrict hUH (J.response hHT p) =
      newtonRestrict hUH (-newtonSampleScaleDefect J.F u)) :
    newtonCohomology U α η + J'.response (lt_of_le_of_lt hUH hHT) p =
      -newtonSampleScaleDefect J'.F (newtonRestrict hUH u) := by
  have hc := literal_scale_row_at_residual J hHT hUH p u η hrow
  exact hInput ▸ hc

theorem newtonRestrict_comp_apply {R H U : ℝ} (hH : H ≤ R) (hU : U ≤ H) (f : NewtonAnalytic R) :
    newtonRestrict hU (newtonRestrict hH f) = newtonRestrict (hU.trans hH) f := by
  apply Subtype.ext
  ext z
  rfl

namespace NewtonOldState

variable {R s α T H U : ℝ} {I : NewtonAdmissiblePath R} {h : s < R}

theorem literal_height_rhs_restrict (X : NewtonOldState I h α) (hH : H ≤ s) :
    newtonRestrict hH X.coefficients.heightRhs =
      -newtonSampleScaleDefect (X.slowFrame.restrict hH) (newtonRestrict hH X.scaleLog) := by
  change newtonRestrict hH (-newtonSampleScaleDefect X.slowFrame X.scaleLog) = _
  rw [map_neg,newtonSampleScaleDefect_restrict]

#print axioms literal_height_rhs_restrict

end NewtonOldState

#print axioms literal_scale_row_at_residual_of_input_eq

end
end CoupledNewtonData
end BasinCrisis
