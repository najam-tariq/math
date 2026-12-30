import NT.DynamicalSystems.BasinCrisis.NewtonActiveStripState
import NT.DynamicalSystems.BasinCrisis.NewtonSeedTubeNeighborhood

namespace BasinCrisis
namespace CoupledNewtonData

open Set Metric
noncomputable section

def newtonActiveSeed (s α : ℝ) : NewtonLimitState s :=
  (0,BoundedContinuousFunction.const (fourierStrip s) newtonTangentUnit,0,0,(α:ℂ))

theorem newtonActiveSeed_restrict {R s : ℝ} (h : s ≤ R) (α : ℝ) :
    newtonActiveRestrict h (newtonActiveSeed R α) = newtonActiveSeed s α := by
  refine Prod.ext (BoundedContinuousFunction.ext fun _ => rfl) (Prod.ext
    (BoundedContinuousFunction.ext fun _ => rfl) (Prod.ext
      (BoundedContinuousFunction.ext fun _ => rfl) rfl))

theorem newtonActiveSample_seed {R s : ℝ} (h : s < R) (α : ℝ) :
    newtonActiveSample h 0 0 0 (α:ℂ) = newtonActiveSeed s α := by
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · apply BoundedContinuousFunction.ext
    intro z
    change newtonVectorEval (newtonAnalyticVectorRestrict h.le (0:NewtonAnalyticVector R)) z =
      (0:NewtonFrameVec)
    change ((newtonRestrict h.le (0:NewtonAnalytic R)).val z,
      (newtonRestrict h.le (0:NewtonAnalytic R)).val z,
      (newtonRestrict h.le (0:NewtonAnalytic R)).val z) = _
    rw [map_zero]
    rfl
  · apply BoundedContinuousFunction.ext
    intro z
    change newtonVectorEval (newtonLiftTangent h (0:NewtonAnalyticVector R)) z = newtonTangentUnit
    change ((1+newtonAnalyticDerivative h 0).val z,(newtonAnalyticDerivative h 0).val z,
      (newtonAnalyticDerivative h 0).val z) = _
    rw [map_zero,add_zero]
    rfl

theorem newtonActive_dist_components {s d : ℝ} {x y : NewtonLimitState s} (h : dist x y ≤ d) :
    ‖x.1-y.1‖ ≤ d ∧ ‖x.2.1-y.2.1‖ ≤ d ∧ ‖x.2.2.1-y.2.2.1‖ ≤ d ∧
      ‖x.2.2.2.1-y.2.2.2.1‖ ≤ d ∧ ‖x.2.2.2.2-y.2.2.2.2‖ ≤ d := by
  rw [dist_eq_norm] at h
  change max ‖x.1-y.1‖ (max ‖x.2.1-y.2.1‖ (max ‖x.2.2.1-y.2.2.1‖
      (max ‖x.2.2.2.1-y.2.2.2.1‖ ‖x.2.2.2.2-y.2.2.2.2‖))) ≤ d at h
  simpa only [max_le_iff] using h

theorem newtonActiveSample_seed_bounds {R s d : ℝ} (h : s < R) (k : NewtonAnalyticVector R)
    (u : NewtonAnalytic s) (μ ν : ℂ) (α : ℝ)
    (hd : dist (newtonActiveSample h k u μ ν) (newtonActiveSeed s α) ≤ d) :
    (∀ z : fourierStrip s, ‖newtonVectorEval k (stripInclusion h.le z)‖ ≤ d) ∧
    (∀ z : fourierStrip s,
      ‖newtonVectorEval (newtonLiftTangent h k) z-newtonTangentUnit‖ ≤ d) ∧
    ‖u.val‖ ≤ d ∧ ‖μ‖ ≤ d ∧ ‖ν-(α:ℂ)‖ ≤ d := by
  obtain ⟨hk,ht,hu,hm,hv⟩ := newtonActive_dist_components hd
  change ‖newtonVectorBounded (newtonAnalyticVectorRestrict h.le k)-0‖ ≤ d at hk
  change ‖newtonVectorBounded (newtonLiftTangent h k) -
    BoundedContinuousFunction.const (fourierStrip s) newtonTangentUnit‖ ≤ d at ht
  change ‖u.val-0‖ ≤ d at hu
  change ‖μ-0‖ ≤ d at hm
  refine ⟨?_,?_,?_,?_,hv⟩
  · intro z
    rw [sub_zero] at hk
    exact ((newtonVectorBounded _).norm_coe_le_norm z).trans hk
  · intro z
    exact ((newtonVectorBounded (newtonLiftTangent h k) -
      BoundedContinuousFunction.const (fourierStrip s) newtonTangentUnit).norm_coe_le_norm z).trans ht
  · simpa only [sub_zero] using hu
  · simpa only [sub_zero] using hm

/-- The radius in the active-strip iteration gives the actual moving
frame, the scale bound and the room for the ambient Taylor ball.
The shifted tangent uses exactly the strip already controlled by the
metric state. -/
theorem NewtonLiteralFrameNeighborhood.of_active_distance
    {R s W α L δ ε r M σ d ρ : ℝ} {I : NewtonAdmissiblePath R} {h : s < R}
    (B : NewtonSeedTubeBounds I.ambient W α L δ ε r M σ) (hsW : s ≤ W)
    (hd : d ≤ r) (hdρ : d ≤ ρ) (hρ₀ : 0 ≤ ρ) (hρ : ρ ≤ 1/16) (hjet : σ+M*d ≤ ρ)
    (u : NewtonAnalytic s)
    (hstate : dist (newtonActiveSample h I.k u I.μ I.ν) (newtonActiveSeed s α) ≤ d)
    (hU : ∀ z ∈ fourierStrip W, ‖complexReferenceShear δ z‖ ≤ ρ) :
    NewtonLiteralFrameNeighborhood I h α L δ ε ρ ∧ ‖u.val‖ ≤ ρ ∧
    (∀ z : fourierStrip s, closedBall (newtonLiftPath I.k I.μ I.ν z) (r-d) ⊆ I.ambient.tube) ∧
    (∀ (z : fourierStrip s) (v : NewtonParameterizedState),
      v ∈ closedBall (newtonLiftPath I.k I.μ I.ν z) (r-d) →
      ‖I.ambient.first v-I.ambient.first (newtonLiftPath I.k I.μ I.ν z)‖ ≤
        M*‖v-newtonLiftPath I.k I.μ I.ν z‖) := by
  obtain ⟨hDisp,hT,hu,hμ,hν⟩ := newtonActiveSample_seed_bounds h I.k u I.μ I.ν α hstate
  have ht (z : fourierStrip s) :
      ‖newtonVectorEval (newtonSampledColumns I h α).tangent z-newtonTangentUnit‖ ≤ ρ :=
    (hT (stripTranslation s α z)).trans hdρ
  obtain ⟨hN,hBall,hVar⟩ := of_seed_tube B hsW hd hρ₀ hρ hjet ht hDisp hμ hν hU
  exact ⟨hN,hu.trans hdρ,hBall,hVar⟩

#print axioms newtonActiveSample_seed
#print axioms newtonActiveSample_seed_bounds
#print axioms NewtonLiteralFrameNeighborhood.of_active_distance

end
end CoupledNewtonData
end BasinCrisis
