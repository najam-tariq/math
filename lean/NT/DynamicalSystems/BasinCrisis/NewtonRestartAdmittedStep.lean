import NT.DynamicalSystems.BasinCrisis.NewtonCommonSeedStep
import NT.DynamicalSystems.BasinCrisis.NewtonSampledRestriction

namespace BasinCrisis
namespace CoupledNewtonData
namespace NewtonOldState

noncomputable section

variable {R s α δ ε T U V ρ D E' : ℝ} {I : NewtonAdmissiblePath R} {h : s < R}
    {X : NewtonOldState I h α} {hT : T ≤ s} {hUT : U < T}
    {p : NewtonDirections (NewtonAnalytic T)} {η : NewtonAnalytic U}

private theorem normal_congr_columns {s : ℝ} {Y Z : NewtonSampledColumns s} (e : Y = Z)
    (hy : ∀ z, (1/2:ℝ) ≤ ‖Y.tangent.1.val z‖) (hz : ∀ z, (1/2:ℝ) ≤ ‖Z.tangent.1.val z‖) :
    Y.normal hy = Z.normal hz := by
  subst Z
  rfl

namespace NewtonAdmittedNext

variable (N : NewtonAdmittedNext (δ:=δ) (ε:=ε) X hT hUT p η ρ D E')

/-- The path is now used only where the new defect has been measured.
Its active frame is computed on a strictly smaller strip, leaving
the next Cauchy gap explicit. -/
def restartPath : NewtonAdmissiblePath U := N.path.restrict hUT.le

theorem restart_raw (hVU : V < U) :
    newtonSampledColumns N.restartPath hVU α =
      (newtonSampledColumns N.path hUT α).restrict hVU.le := by
  change newtonSampledColumns (N.path.restrict hUT.le) hVU α = _
  rw [newtonSampledColumns_restrict_source,newtonSampledColumns_restrict_width N.path hUT hVU.le α]

theorem restart_tangent_lower (hVU : V < U) (z : fourierStrip V) :
    (1/2:ℝ) ≤ ‖(newtonSampledColumns N.restartPath hVU α).tangent.1.val z‖ := by
  rw [N.restart_raw hVU]
  exact N.near.tangentLower (stripInclusion hVU.le z)

theorem restart_normal (hVU : V < U) :
    (newtonSampledColumns N.restartPath hVU α).normal (N.restart_tangent_lower hVU) =
      newtonNormalRestrict hVU.le ((newtonSampledColumns N.path hUT α).normal N.near.tangentLower) := by
  let Y := newtonSampledColumns N.path hUT α
  exact (normal_congr_columns (N.restart_raw hVU) (N.restart_tangent_lower hVU)
    (fun z => N.near.tangentLower (stripInclusion hVU.le z))).trans
      (Y.normal_restrict hVU.le N.near.tangentLower)

theorem restart_defect_bound (z : ℂ) (hz : z ∈ fourierStrip U) :
    ‖newtonLiteralConjugacyDefect N.restartPath.ambient N.restartPath.k
      N.restartPath.μ N.restartPath.ν α z‖ ≤ E' := by
  have he := N.path.restrict_conjugacyDefect hUT.le α ⟨z,hz⟩
  change newtonLiteralConjugacyDefect N.restartPath.ambient N.restartPath.k
    N.restartPath.μ N.restartPath.ν α z =
      newtonLiteralConjugacyDefect N.path.ambient N.path.k N.path.μ N.path.ν α z at he
  rw [he]
  exact N.conjugacy ⟨z,hz⟩

def restartOldState (hVU : V < U) : NewtonOldState N.restartPath hVU α := by
  refine ⟨newtonRestrict hVU.le (X.correctedScaleLog (hUT.le.trans hT) η),E',N.restart_defect_bound,N.restart_tangent_lower hVU,X.L,X.large,?_⟩
  rw [N.restart_normal hVU]
  intro z
  exact N.near.normal_near N.near.tangentLower (stripInclusion hVU.le z)

theorem restart_path_real : N.restartPath.Real :=
  NewtonAdmissiblePath.restrict_real N.path_real hUT.le

theorem restart_scale_real (hVU : V < U) : NewtonStripReal (N.restartOldState hVU).scaleLog :=
  newtonStripReal_restrict hVU.le N.scale_real

theorem restart_active_distance (hVU : V < U) :
    dist (newtonActiveSample hVU N.restartPath.k (N.restartOldState hVU).scaleLog
      N.restartPath.μ N.restartPath.ν) (newtonActiveSeed V α) ≤ D := by
  have hb := newtonActiveRestrict_dist_le hVU.le
    (newtonActiveSample hUT N.path.k (X.correctedScaleLog (hUT.le.trans hT) η) N.path.μ N.path.ν)
    (newtonActiveSeed U α)
  rw [newtonActiveSample_restrict hUT hVU.le,newtonActiveSeed_restrict] at hb
  have he := newtonActiveSample_restrict_source hUT.le hVU N.path.k
    (newtonRestrict hVU.le (X.correctedScaleLog (hUT.le.trans hT) η)) N.path.μ N.path.ν
  exact ((congrArg (fun x : NewtonLimitState V => dist x (newtonActiveSeed V α)) he).le).trans
    (hb.trans N.distance)

set_option maxHeartbeats 1600000 in
/-- Resetting the outer width does not solve a different slow graph:
uniqueness identifies the recomputed graph with the restriction of
the checked graph at the residual width. -/
theorem restart_scale_defect_bound (hVU : V < U) :
    ‖(newtonSampleScaleDefect (N.restartOldState hVU).slowFrame
      (N.restartOldState hVU).scaleLog).val‖ ≤ E' := by
  obtain ⟨hy,hn,hScale⟩ := N.scale
  let F := (newtonSampledColumns N.path hUT α).solveSlowFrame α hy X.large hn
  let G := (N.restartOldState hVU).slowFrame
  have hN : G.N = (F.restrict hVU.le).N := N.restart_normal hVU
  let u := X.correctedScaleLog (hUT.le.trans hT) η
  have he := newtonSampleScaleDefect_congr_frame (α:=α) hN (newtonRestrict hVU.le u)
  have heval : newtonSampleScaleDefect G (N.restartOldState hVU).scaleLog =
      newtonRestrict hVU.le (newtonSampleScaleDefect F u) :=
    he.trans (newtonSampleScaleDefect_restrict hVU.le F u).symm
  rw [heval]
  exact (newtonRestrict_val_norm_le _ _).trans hScale

#print axioms restartOldState
#print axioms restart_active_distance
#print axioms restart_scale_defect_bound

end NewtonAdmittedNext
end
end NewtonOldState
end CoupledNewtonData
end BasinCrisis
