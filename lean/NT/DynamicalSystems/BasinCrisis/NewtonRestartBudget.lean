import NT.DynamicalSystems.BasinCrisis.NewtonRestartAdmittedStep

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

/-- A factor of two in the residual normalization can be absorbed
by padding the common step cost once, rather than at each iterate. -/
theorem paired_restart_budget_pad {K E : ℝ} (hK : 2 ≤ K) :
    2*(K^114*E^2) ≤ (2*K)^114*E^2 := by
  rw [mul_pow]
  have h2 : (2:ℝ) ≤ 2^114 := by norm_num
  have hK₀ : 0 ≤ K := by linarith
  calc
    _ ≤ (2:ℝ)^114*(K^114*E^2) :=
      mul_le_mul_of_nonneg_right h2 (mul_nonneg (pow_nonneg hK₀ _) (sq_nonneg E))
    _ = _ := by ring

namespace NewtonOldState
namespace NewtonAdmittedNext

variable {R s α δ ε T U V ρ D E' : ℝ} {I : NewtonAdmissiblePath R} {h : s < R}
    {X : NewtonOldState I h α} {hT : T ≤ s} {hUT : U < T}
    {p : NewtonDirections (NewtonAnalytic T)} {η : NewtonAnalytic U}
    (N : NewtonAdmittedNext (δ:=δ) (ε:=ε) X hT hUT p η ρ D E')

/-- Restrict the actual jets and tangent together with the path.
The near-frame radius does not grow at restart. -/
theorem restart_frame_near (hVU : V < U) :
    NewtonLiteralFrameNeighborhood N.restartPath hVU α X.L δ ε ρ := by
  refine ⟨N.near.radius_nonneg,N.near.radius_small,?_,?_,?_⟩
  · intro z
    rw [N.restart_raw hVU]
    exact N.near.tangent (stripInclusion hVU.le z)
  · intro z
    let w := stripInclusion hVU.le z
    change ‖N.path.ambient.first
      (newtonLiftPath (newtonAnalyticVectorRestrict hUT.le N.path.k) N.path.μ N.path.ν w) -
      complexReferenceAxisJet X.L δ ε w 0‖ ≤ ρ
    unfold newtonLiftPath
    rw [newtonLiftEmbedding_restrict_value hUT.le N.path.k w]
    exact N.near.jet w
  · exact fun z => N.near.shear (stripInclusion hVU.le z)

theorem restart_scale_small (hVU : V < U) : ‖(N.restartOldState hVU).scaleLog.val‖ ≤ ρ :=
  (newtonRestrict_val_norm_le _ _).trans N.scaleSmall

/-- On the next measured outer width and active inner width, the
normalized error budget controls the physical defect by half the
budget and the logarithmic scale defect by the whole budget. -/
theorem restart_normalized_budget (hVU : V < U) :
    (∀ z ∈ fourierStrip U,
      ‖newtonLiteralConjugacyDefect N.restartPath.ambient N.restartPath.k
        N.restartPath.μ N.restartPath.ν α z‖ ≤ (2*E')/2) ∧
    ‖(newtonSampleScaleDefect (N.restartOldState hVU).slowFrame
      (N.restartOldState hVU).scaleLog).val‖ ≤ 2*E' := by
  have hE : 0 ≤ E' := (norm_nonneg _).trans (N.restart_scale_defect_bound hVU)
  exact ⟨fun z hz => (N.restart_defect_bound z hz).trans_eq (by ring),
    (N.restart_scale_defect_bound hVU).trans (by linarith)⟩

#print axioms restart_frame_near
#print axioms restart_normalized_budget

end NewtonAdmittedNext
end NewtonOldState

#print axioms paired_restart_budget_pad

end
end CoupledNewtonData
end BasinCrisis
