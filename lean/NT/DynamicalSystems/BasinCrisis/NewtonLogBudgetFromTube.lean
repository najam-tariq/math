import NT.DynamicalSystems.BasinCrisis.NewtonLiteralMeshSolver

namespace BasinCrisis
namespace CoupledNewtonData
namespace NewtonOldState

noncomputable section

set_option maxHeartbeats 500000 in
/-- Any narrower log input from this old path has the same seed-tube
bound, with the cost of its own direction-to-response gap. -/
theorem literal_log_cost_from_tube
    {R s a α δ ε r C σ σ₂ ρ D d t h' : ℝ}
    {I : NewtonAdmissiblePath R} {h : s < R}
    (X : NewtonOldState I h α)
    (B : NewtonLiteralTubeData I.ambient a α X.L δ ε r C σ σ₂ ρ D)
    (hs : s ≤ a) (hd₀ : 0 ≤ d) (hdD : d ≤ D)
    (hState : dist (newtonActiveSample h I.k X.scaleLog I.μ I.ν) (newtonActiveSeed s α) ≤ d)
    (ht : t ≤ s) (hh : h' ≤ s) (hht : h' < t) (p : NewtonDirections (NewtonAnalytic t)) :
    ‖((X.logInputs ht hh).response hht p).val‖ ≤ literalLogResponseCost t h' ρ C * newtonDirectionSize p := by
  let hTube := B.jets.seedTube B.first
  have hd := hdD.trans B.room
  obtain ⟨A,hlog,_,_⟩ := NewtonLiteralFrameNeighborhood.of_active_distance hTube hs hd (hdD.trans B.frameRoom)
    B.radius_nonneg B.radius_small
    ((add_le_add (le_refl σ) (mul_le_mul_of_nonneg_left hdD B.jets.bound_nonneg)).trans B.jetRoom)
    X.scaleLog hState B.shear
  have hB := (literal_logPivot_inputs_from_seed X B.Hessian hs hd hd₀ B.jets.bound_nonneg hState
    A hlog ht hh hht).2 p
  with_reducible exact hB

#print axioms literal_log_cost_from_tube

end
end NewtonOldState
end CoupledNewtonData
end BasinCrisis
