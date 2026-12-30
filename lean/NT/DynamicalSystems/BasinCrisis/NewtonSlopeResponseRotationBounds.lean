import NT.DynamicalSystems.BasinCrisis.NewtonRotationInverseBounds
import NT.DynamicalSystems.BasinCrisis.NewtonLogRestriction

namespace BasinCrisis

noncomputable section

/-- Change the angle in the actual slow slope derivative, with changes
in its normalized coefficient and forcing measured on the outer strip.
The derivative itself is measured on the inner strip. -/
theorem NewtonSlowOperatorFrame.slopeResponse_rotation_variation
    {R s α β : ℝ} (h : s < R) (F : NewtonSlowOperatorFrame R α)
    (G : NewtonSlowOperatorFrame R β) (H K : NewtonBlockIncrement R) :
    ‖(newtonRestrict h.le (F.slopeResponse H-G.slopeResponse K)).val‖ ≤ 2*
      (‖(F.invFast*F.force H-G.invFast*G.force K).val‖ +
        ‖(F.invFast*F.nSlow-G.invFast*G.nSlow).val‖*‖(G.slopeResponse K).val‖ +
        (1/2)*(‖(G.slopeResponse K).val‖/((R-s)/2))*|α-β|) :=
  CoupledNewtonData.newton_affine_inverse_rotation_variation h _ _ _ _ _ _ F.coefBound
    (newtonAnalyticAffineInverse_equation α _ F.coefBound _)
    (newtonAnalyticAffineInverse_equation β _ G.coefBound _)

#print axioms NewtonSlowOperatorFrame.slopeResponse_rotation_variation

end
end BasinCrisis
