import NT.DynamicalSystems.BasinCrisis.NewtonUniformSeedJets
import NT.DynamicalSystems.BasinCrisis.NewtonCanonicalActiveStep
import NT.DynamicalSystems.BasinCrisis.NewtonSampledReality

namespace BasinCrisis
namespace CoupledNewtonData
namespace NewtonOldState

open Set Metric
open scoped ComplexConjugate
noncomputable section

variable {R s α δ ε ρ a r C d T U K E : ℝ} {I : NewtonAdmissiblePath R} {h : s < R}

/-- The current work-strip distance bounds actual ambient points at
every phase of any direction strip contained in it. -/
theorem active_path_seed_distance (X : NewtonOldState I h α) (hT : T ≤ s)
    (hState : dist (newtonActiveSample h I.k X.scaleLog I.μ I.ν) (newtonActiveSeed s α) ≤ d)
    (z : fourierStrip T) :
    dist (newtonLiftPath I.k I.μ I.ν z) (newtonSeedInput α z) ≤ d := by
  obtain ⟨hDisp,_,_,hμ,hν⟩ := newtonActiveSample_seed_bounds h I.k X.scaleLog I.μ I.ν α hState
  have e := newtonSeed_path_dist I.k I.μ I.ν α (stripInclusion (hT.trans h.le) z)
  exact e.trans_le (max_le (hDisp (stripInclusion hT z)) (max_le hμ hν))

theorem corrected_path_seed_distance (X : NewtonOldState I h α) (hT : T ≤ s)
    (hState : dist (newtonActiveSample h I.k X.scaleLog I.μ I.ν) (newtonActiveSeed s α) ≤ d)
    (A : NewtonLiteralFrameNeighborhood I h α X.L δ ε ρ) (hlog : ‖X.scaleLog.val‖ ≤ ρ)
    (hK : 2 ≤ K) (hE : 0 ≤ E)
    (p : NewtonDirections (NewtonAnalytic T)) (hp : newtonDirectionSize p ≤ K^46*E)
    (z : fourierStrip T) :
    dist (X.correctedPath hT p z) (newtonSeedInput α z) ≤ d+K^49*E := by
  have hdist : dist (X.correctedPath hT p z) (newtonLiftPath I.k I.μ I.ν z) ≤ K^49*E := by
    rw [X.correctedPath_value hT p z,dist_eq_norm,add_sub_cancel_left]
    exact X.literal_correctionVector_budget A hlog hT hK hE p hp z
  exact (dist_triangle _ (newtonLiftPath I.k I.μ I.ν z) _).trans
    ((add_le_add hdist (X.active_path_seed_distance hT hState z)).trans_eq (add_comm _ _))

/-- The canonical correction is an admissible path on its whole
direction strip. Derivative bounds are required only on the fixed
seed balls containing those points. -/
def correctedPathFromSeedJets (X : NewtonOldState I h α) (hT : T ≤ s)
    (jets : NewtonUniformSeedJets I.ambient a α r C) (hs : s ≤ a)
    (hState : dist (newtonActiveSample h I.k X.scaleLog I.μ I.ν) (newtonActiveSeed s α) ≤ d)
    (A : NewtonLiteralFrameNeighborhood I h α X.L δ ε ρ) (hlog : ‖X.scaleLog.val‖ ≤ ρ)
    (hK : 2 ≤ K) (hE : 0 ≤ E) (hRoom : K^49*E ≤ r-d)
    (p : NewtonDirections (NewtonAnalytic T)) (hp : newtonDirectionSize p ≤ K^46*E) :
    NewtonAdmissiblePath T := by
  have hz (z : fourierStrip T) : |(z:ℂ).im| ≤ a := z.property.le.trans (hT.trans hs)
  have hb (z : fourierStrip T) : X.correctedPath hT p z ∈ closedBall (newtonSeedInput α z) r :=
    (X.corrected_path_seed_distance hT hState A hlog hK hE p hp z).trans (by linarith)
  refine ⟨I.ambient,X.correctedDisplacement hT p,I.μ+p.2.2.2.1,I.ν+p.2.2.2.2,?_,C,C,?_,?_⟩
  · intro z hZ
    exact jets.tube z (hz ⟨z,hZ⟩) (hb ⟨z,hZ⟩)
  · intro z hZ
    exact jets.first z (hz ⟨z,hZ⟩) _ (hb ⟨z,hZ⟩)
  · intro z hZ
    exact jets.second z (hz ⟨z,hZ⟩) _ (hb ⟨z,hZ⟩)

theorem correctedPathFromSeedJets_real (X : NewtonOldState I h α) (hT : T ≤ s)
    (jets : NewtonUniformSeedJets I.ambient a α r C) (hs : s ≤ a)
    (hState : dist (newtonActiveSample h I.k X.scaleLog I.μ I.ν) (newtonActiveSeed s α) ≤ d)
    (A : NewtonLiteralFrameNeighborhood I h α X.L δ ε ρ) (hlog : ‖X.scaleLog.val‖ ≤ ρ)
    (hK : 2 ≤ K) (hE : 0 ≤ E) (hRoom : K^49*E ≤ r-d)
    (p : NewtonDirections (NewtonAnalytic T)) (hp : newtonDirectionSize p ≤ K^46*E)
    (hI : I.Real) (hu : NewtonStripReal X.scaleLog) (hpr : NewtonDirectionReal p) :
    (X.correctedPathFromSeedJets hT jets hs hState A hlog hK hE hRoom p hp).Real := by
  have hm : conj p.2.2.2.1 = p.2.2.2.1 :=
    congrArg (fun q : NewtonDirections (NewtonAnalytic T) => q.2.2.2.1) hpr
  have hv : conj p.2.2.2.2 = p.2.2.2.2 :=
    congrArg (fun q : NewtonDirections (NewtonAnalytic T) => q.2.2.2.2) hpr
  refine ⟨hI.ambient,?_,?_,?_⟩
  · exact newtonVectorReal_add (newtonVectorReal_restrict (hT.trans h.le) hI.embedding)
      (newtonEmbeddingDirection_real (newtonVectorReal_restrict hT (newtonLiftTangent_real h hI.embedding))
        (newtonStripReal_restrict hT (X.slowFrame.slope_real (X.slowFrame_real hI)))
        (newtonStripReal_restrict hT (newtonStripReal_exp hu)) hpr)
  · change conj (I.μ+p.2.2.2.1) = I.μ+p.2.2.2.1
    rw [map_add,hI.height,hm]
  · change conj (I.ν+p.2.2.2.2) = I.ν+p.2.2.2.2
    rw [map_add,hI.angle,hv]

/-- Add the canonical correction at the next width to the old
distance estimate, restricting the seed and old sample together. -/
theorem corrected_active_distance (X : NewtonOldState I h α)
    (hState : dist (newtonActiveSample h I.k X.scaleLog I.μ I.ν) (newtonActiveSeed s α) ≤ d)
    (A : NewtonLiteralFrameNeighborhood I h α X.L δ ε ρ) (hlog : ‖X.scaleLog.val‖ ≤ ρ)
    (hT : T ≤ s) (hUT : U < T) (hK : 2 ≤ K) (hE : 0 ≤ E) (hGap : 1/((T-U)/2) ≤ K)
    (p : NewtonDirections (NewtonAnalytic T)) (hp : newtonDirectionSize p ≤ K^46*E)
    (η : NewtonAnalytic U) (hη : ‖η.val‖ ≤ K^48*E) :
    dist (newtonActiveSample hUT (X.correctedDisplacement hT p)
      (X.correctedScaleLog (hUT.le.trans hT) η) (I.μ+p.2.2.2.1) (I.ν+p.2.2.2.2))
      (newtonActiveSeed U α) ≤ d+K^50*E := by
  let hU := hUT.le.trans hT
  let x := newtonActiveSample h I.k X.scaleLog I.μ I.ν
  let y := newtonActiveSample hUT (X.correctedDisplacement hT p)
    (X.correctedScaleLog hU η) (I.μ+p.2.2.2.1) (I.ν+p.2.2.2.2)
  have he := newtonActiveRestrict_dist_le hU x (newtonActiveSeed s α)
  have hOld : dist (newtonActiveRestrict hU x) (newtonActiveSeed U α) ≤ d := by
    rw [newtonActiveSeed_restrict hU α] at he
    exact he.trans hState
  have hStep := X.literal_active_step_displacement A hlog hT hUT hK hE hGap p hp η hη
  have hc : dist (newtonActiveRestrict hU x) y ≤ K^50*E := by
    change dist (newtonActiveRestrict hU (newtonActiveSample h I.k X.scaleLog I.μ I.ν)) y ≤ _
    rw [newtonActiveSample_restrict]
    exact hStep
  have hc' : dist y (newtonActiveRestrict hU x) ≤ K^50*E := by rwa [dist_comm]
  exact (dist_triangle y (newtonActiveRestrict hU x) (newtonActiveSeed U α)).trans
    ((add_le_add hc' hOld).trans_eq (add_comm _ _))

#print axioms active_path_seed_distance
#print axioms correctedPathFromSeedJets_real
#print axioms corrected_active_distance

end
end NewtonOldState
end CoupledNewtonData
end BasinCrisis
