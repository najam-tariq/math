import NT.DynamicalSystems.BasinCrisis.NewtonUniformOldState

namespace BasinCrisis

open Set Metric
noncomputable section

theorem NewtonDeckAmbient.first_variation_on_ball (A : NewtonDeckAmbient)
    {x y z : NewtonParameterizedState} {r M : ℝ}
    (hball : closedBall x r ⊆ A.tube)
    (hM : ∀ u ∈ closedBall x r, ‖A.second u‖ ≤ M)
    (hy : y ∈ closedBall x r) (hz : z ∈ closedBall x r) :
    ‖A.first z - A.first y‖ ≤ M*‖z-y‖ :=
  Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun u hu => (A.first_analytic u (hball hu)).differentiableAt.hasFDerivAt.hasFDerivWithinAt)
    hM (convex_closedBall x r) hy hz

/-- The physical distance of a perturbed phase point to its literal
seed is exactly the max norm of the periodic displacement and the two
physical parameter changes. -/
theorem newtonSeed_path_dist {s : ℝ} (k : NewtonAnalyticVector s) (μ ν : ℂ) (α : ℝ)
    (z : fourierStrip s) :
    dist (newtonLiftPath k μ ν z) (newtonSeedInput α z) =
      max ‖newtonVectorEval k z‖ (max ‖μ‖ ‖ν-(α:ℂ)‖) := by
  rw [dist_eq_norm]
  simp only [newtonLiftPath,newtonLiftEmbedding,newtonSeedInput,newtonReferenceCircle,
    stripExtend_apply _ z.property,Prod.mk_sub_mk,add_sub_cancel_left,sub_zero]
  rfl

/-- A single fixed family of seed balls, containing the nearby
embeddings and leaving room for every small subsequent update. -/
structure NewtonSeedTubeBounds (A : NewtonDeckAmbient)
    (W α L δ ε r M σ : ℝ) : Prop where
  radius : 0 ≤ r
  second_nonneg : 0 ≤ M
  tube : ∀ z ∈ fourierStrip W, closedBall (newtonSeedInput α z) r ⊆ A.tube
  second : ∀ z ∈ fourierStrip W, ∀ u ∈ closedBall (newtonSeedInput α z) r, ‖A.second u‖ ≤ M
  seedJet : ∀ z ∈ fourierStrip W,
    ‖A.first (newtonSeedInput α z)-complexReferenceAxisJet L δ ε z 0‖ ≤ σ

namespace NewtonSeedTubeBounds

variable {A : NewtonDeckAmbient} {W α L δ ε r M σ d : ℝ}

theorem first_near (B : NewtonSeedTubeBounds A W α L δ ε r M σ)
    {z : ℂ} (hz : z ∈ fourierStrip W) {y : NewtonParameterizedState}
    (hy : dist y (newtonSeedInput α z) ≤ d) (hd : d ≤ r) :
    ‖A.first y-complexReferenceAxisJet L δ ε z 0‖ ≤ σ+M*d := by
  have hv := A.first_variation_on_ball (B.tube z hz) (B.second z hz)
    (mem_closedBall_self B.radius) (hy.trans hd)
  have hh : ‖A.first y-A.first (newtonSeedInput α z)‖ ≤ M*d := by
    rw [dist_eq_norm] at hy
    exact hv.trans (mul_le_mul_of_nonneg_left hy B.second_nonneg)
  calc
    _ = ‖(A.first y - A.first (newtonSeedInput α z)) +
      (A.first (newtonSeedInput α z)-complexReferenceAxisJet L δ ε z 0)‖ := by
        rw [sub_add_sub_cancel]
    _ ≤ M*d+σ := (norm_add_le _ _).trans (add_le_add hh (B.seedJet z hz))
    _ = _ := add_comm _ _

private theorem moving_ball {z : ℂ} {y : NewtonParameterizedState}
    (hy : dist y (newtonSeedInput α z) ≤ d) :
    closedBall y (r-d) ⊆ closedBall (newtonSeedInput α z) r :=
  closedBall_subset_closedBall' (by linarith)

theorem moving_ball_in_tube (B : NewtonSeedTubeBounds A W α L δ ε r M σ)
    {z : ℂ} (hz : z ∈ fourierStrip W) {y : NewtonParameterizedState}
    (hy : dist y (newtonSeedInput α z) ≤ d) :
    closedBall y (r-d) ⊆ A.tube :=
  (moving_ball hy).trans (B.tube z hz)

theorem moving_first_variation (B : NewtonSeedTubeBounds A W α L δ ε r M σ)
    {z : ℂ} (hz : z ∈ fourierStrip W) {y u : NewtonParameterizedState}
    (hy : dist y (newtonSeedInput α z) ≤ d) (hd : d ≤ r) (hu : u ∈ closedBall y (r-d)) :
    ‖A.first u-A.first y‖ ≤ M*‖u-y‖ :=
  A.first_variation_on_ball (B.moving_ball_in_tube hz hy)
    (fun w hw => B.second z hz w (moving_ball hy hw))
    (mem_closedBall_self (sub_nonneg.mpr hd)) hu

end NewtonSeedTubeBounds

/-- The same seed tube provides the uniform work-strip jet estimates
for a nearby path, and the ball and Hessian bound
for applying the actual Taylor estimate at that path. -/
theorem CoupledNewtonData.NewtonLiteralFrameNeighborhood.of_seed_tube
    {R s W α L δ ε r M σ d ρ : ℝ} {I : NewtonAdmissiblePath R} {h : s < R}
    (B : NewtonSeedTubeBounds I.ambient W α L δ ε r M σ) (hsW : s ≤ W)
    (hd : d ≤ r) (hρ₀ : 0 ≤ ρ) (hρ : ρ ≤ 1/16) (hjet : σ+M*d ≤ ρ)
    (ht : ∀ z : fourierStrip s,
      ‖newtonVectorEval (newtonSampledColumns I h α).tangent z-newtonTangentUnit‖ ≤ ρ)
    (hDisp : ∀ z : fourierStrip s, ‖newtonVectorEval I.k (stripInclusion h.le z)‖ ≤ d)
    (hμ : ‖I.μ‖ ≤ d) (hν : ‖I.ν-(α:ℂ)‖ ≤ d)
    (hU : ∀ z ∈ fourierStrip W, ‖complexReferenceShear δ z‖ ≤ ρ) :
    CoupledNewtonData.NewtonLiteralFrameNeighborhood I h α L δ ε ρ ∧
    (∀ z : fourierStrip s, closedBall (newtonLiftPath I.k I.μ I.ν z) (r-d) ⊆ I.ambient.tube) ∧
    (∀ (z : fourierStrip s) (u : NewtonParameterizedState),
      u ∈ closedBall (newtonLiftPath I.k I.μ I.ν z) (r-d) →
      ‖I.ambient.first u-I.ambient.first (newtonLiftPath I.k I.μ I.ν z)‖ ≤
        M*‖u-newtonLiftPath I.k I.μ I.ν z‖) := by
  have hz (z : fourierStrip s) : (z:ℂ) ∈ fourierStrip W := lt_of_lt_of_le z.property hsW
  have hdist (z : fourierStrip s) :
      dist (newtonLiftPath I.k I.μ I.ν z) (newtonSeedInput α z) ≤ d := by
    have he := newtonSeed_path_dist I.k I.μ I.ν α (stripInclusion h.le z)
    exact he.trans_le (max_le (hDisp z) (max_le hμ hν))
  exact ⟨⟨hρ₀,hρ,ht,fun z => (B.first_near (hz z) (hdist z) hd).trans hjet,
    fun z => hU z (hz z)⟩,fun z => B.moving_ball_in_tube (hz z) (hdist z),
    fun z _ hu => B.moving_first_variation (hz z) (hdist z) hd hu⟩

#print axioms NewtonDeckAmbient.first_variation_on_ball
#print axioms newtonSeed_path_dist
#print axioms NewtonSeedTubeBounds.moving_first_variation
#print axioms CoupledNewtonData.NewtonLiteralFrameNeighborhood.of_seed_tube

end
end BasinCrisis
