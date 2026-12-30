import NT.DynamicalSystems.BasinCrisis.NewtonCanonicalScaleEquations

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

/-- The Taylor output is the actual near-one logarithmic residual of
the new normalized slow graph and of the sum of the two log scales. -/
theorem NewtonScaleFrameReads.newDefect_eq {s α : ℝ} {W : NewtonScaleData s α}
    {F G : NewtonSlowOperatorFrame s α} {b : NewtonBlockIncrement s}
    (A : NewtonScaleFrameReads W F G b) (eqs : NewtonScaleEquations W)
    (u η : NewtonAnalytic s) (hu : W.h = u.val) (hη : W.η = η.val) :
    W.newDefect eqs = (newtonSampleScaleDefect G (u+η)).val := by
  ext z
  unfold NewtonScaleData.newDefect
  rw [newtonSampleScaleDefect_eval]
  simp only [BoundedContinuousFunction.add_apply,BoundedContinuousFunction.sub_apply,
    stripSlowLog_apply,stripShift_apply,hu,hη,A.newBlock,A.newSlope]
  rfl

/-- The nonlinear bound on the new scale defect is stated on the
actual solved graph of the new sampled frame. -/
theorem actual_scale_defect_bound_of_reads {s α μ ν K E r : ℝ}
    {I : NewtonConjugacyData s α μ ν} (hc : NewtonConjugacyReads I)
    {W : NewtonScaleData s α} {F G : NewtonSlowOperatorFrame s α} {b : NewtonBlockIncrement s}
    (A : NewtonScaleFrameReads W F G b)
    (hX : HolomorphicMovingFrame W.X) (hY : HolomorphicMovingFrame W.Y)
    (u η : NewtonAnalytic s) (hu : W.h = u.val) (hη : W.η = η.val)
    (hrow : newtonCohomology s α η + F.logBlockResponse b = -newtonSampleScaleDefect F u)
    (reads : NewtonScaleAmbientReads I W)
    (hK : 2 ≤ K) (hE : 0 ≤ E) (hρ : K^49*E ≤ 1)
    (cost : NewtonScaleCosts reads K (K^49*E) r) :
    ‖(newtonSampleScaleDefect G (u+η)).val‖ ≤ K^114*E^2 := by
  let eqs := A.equations hX hY u η hu hη hrow
  calc
    _ = ‖W.newDefect eqs‖ :=
      (congrArg (fun f : StripFunction s => ‖f‖) (A.newDefect_eq eqs u η hu hη)).symm
    _ ≤ _ := newton_uniform_actual_scale hc W eqs reads hK hE hρ cost

#print axioms NewtonScaleFrameReads.newDefect_eq
#print axioms actual_scale_defect_bound_of_reads

end
end CoupledNewtonData
end BasinCrisis
