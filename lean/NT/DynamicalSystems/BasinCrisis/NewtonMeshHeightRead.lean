import NT.DynamicalSystems.BasinCrisis.NewtonRealMeshRowSolve

namespace BasinCrisis
namespace CoupledNewtonData

/-- Read the real height solve on the residual strip, with the
old scale written using its restricted analytic representative. -/
theorem mesh_height_rows_at_residual
    {T H U α K E : ℝ} (B : CoupledNewtonData (NewtonAnalytic T)) (Λ : NewtonAnalytic T)
    (JA : NewtonAmbientLogInputs T H α) (JU : NewtonAmbientLogInputs T U α)
    (hHT : H < T) (hUH : U ≤ H) (hU : 0 < U)
    (hJU : JA.restrict (le_refl T) hUH = JU)
    (uH : NewtonAnalytic H) (uU : NewtonAnalytic U) (hu : newtonRestrict hUH uH = uU)
    (rows : NewtonRealHeightRows (α:=α) B Λ (JA.response hHT)
      (-newtonSampleScaleDefect JA.F uH) hUH hU K E) :
    ∃ (p : NewtonDirections (NewtonAnalytic T)) (η : NewtonAnalytic U),
      newtonDirectionSize p ≤ K^46*E ∧ ‖η.val‖ ≤ K^48*E ∧
      NewtonDirectionReal p ∧ NewtonStripReal η ∧
      B.NewtonTopRows (newtonFast α Λ) (newtonCohomology T α) p ∧
      newtonCohomology U α η + JU.response (lt_of_le_of_lt hUH hHT) p = -newtonSampleScaleDefect JU.F uU ∧
      (∀ hT : 0 < T, newtonMean hT p.2.2.1 = 0) ∧ newtonMean hU η = 0 := by
  obtain ⟨p,η,hpr,hηr,ht,hmean,hr,hp,hη,hpT⟩ := rows
  have hrow := literal_scale_row_at_residual_of_input_eq JA JU hHT hUH hJU p uH η hr
  have hu' := congrArg (fun q : NewtonAnalytic U => -newtonSampleScaleDefect JU.F q) hu
  exact ⟨p,η,hp,hη,hpr,hηr,ht,hrow.trans hu',hpT,hmean⟩

#print axioms mesh_height_rows_at_residual

end CoupledNewtonData
end BasinCrisis
