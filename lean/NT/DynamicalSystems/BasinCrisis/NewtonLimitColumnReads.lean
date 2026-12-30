import NT.DynamicalSystems.BasinCrisis.NewtonAdmittedAnalyticLimit

namespace BasinCrisis
namespace CoupledNewtonData

open Filter Set Metric
open scoped Topology
noncomputable section

/-- The three actual samples at an inner work width, read from the
tracked observations on the common limiting strip. -/
structure NewtonLimitColumnReads {s t : ℝ} (A : NewtonDeckAmbient) (α : ℝ)
    (h : t ≤ s) (x : NewtonLimitState s) (X : NewtonSampledColumns t) : Prop where
  tangent : ∀ z, newtonVectorEval X.tangent z = x.2.1 (stripTranslation s α (stripInclusion h z))
  fast : ∀ z, newtonVectorEval X.fast z = A.first (x.tracePath (stripInclusion h z)) ambientFastDirection
  slow : ∀ z, newtonVectorEval X.slow z = A.first (x.tracePath (stripInclusion h z)) ambientSlowDirection

private theorem bounded_tendsto_of_uniform_norm_le {s : ℝ} {E : Type*} [NormedAddCommGroup E]
    (f : ℕ → BoundedContinuousFunction (fourierStrip s) E)
    (g : BoundedContinuousFunction (fourierStrip s) E) {d : ℕ → ℝ}
    (hd : Tendsto d atTop (𝓝 0)) (h₀ : ∀ i, 0 ≤ d i)
    (h : ∀ i z, ‖f i z-g z‖ ≤ d i) : Tendsto f atTop (𝓝 g) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hd ε hε] with i hi
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (h₀ i)] at hi
  have hb : ‖f i-g‖ ≤ d i := (BoundedContinuousFunction.norm_le (h₀ i)).2 (h i)
  rw [dist_eq_norm]
  exact hb.trans_lt hi

/-- Uniform convergence of realized observations gives uniform
convergence of their actual ambient fast/slow columns and shifted
tangent. Both ambient points lie in the same convex seed ball. -/
theorem NewtonLimitColumnReads.tendsto {s t a α r C D : ℝ} {A : NewtonDeckAmbient}
    (jets : NewtonUniformSeedJets A a α r C) (hsa : s ≤ a) (hD : D ≤ r)
    {h : t ≤ s} {x : ℕ → NewtonLimitState s} {y : NewtonLimitState s}
    {X : ℕ → NewtonSampledColumns t} {Y : NewtonSampledColumns t}
    (hX : ∀ i, NewtonLimitColumnReads A α h (x i) (X i))
    (hY : NewtonLimitColumnReads A α h y Y)
    (hlim : Tendsto x atTop (𝓝 y))
    (hNear : ∀ i, dist (x i) (newtonActiveSeed s α) ≤ D)
    (hNearY : dist y (newtonActiveSeed s α) ≤ D) :
    Tendsto (fun i => newtonVectorBounded (X i).tangent) atTop (𝓝 (newtonVectorBounded Y.tangent)) ∧
    Tendsto (fun i => newtonVectorBounded (X i).fast) atTop (𝓝 (newtonVectorBounded Y.fast)) ∧
    Tendsto (fun i => newtonVectorBounded (X i).slow) atTop (𝓝 (newtonVectorBounded Y.slow)) := by
  let d (i : ℕ) := dist (x i) y
  have ht0 : Tendsto d atTop (𝓝 0) := by
    simpa only [dist_self] using hlim.dist
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => y) atTop (𝓝 y))
  have hc : Tendsto (fun i => C*d i) atTop (𝓝 0) := by simpa only [mul_zero] using ht0.const_mul C
  have hCol (i : ℕ) (z : fourierStrip t) (u : NewtonParameterizedState) (hu : ‖u‖ = 1) :
      ‖A.first ((x i).tracePath (stripInclusion h z)) u-A.first (y.tracePath (stripInclusion h z)) u‖ ≤ C*d i := by
    let w := stripInclusion h z
    have hw : |(w:ℂ).im| ≤ a := w.property.le.trans hsa
    have hxi : (x i).tracePath w ∈ closedBall (newtonSeedInput α w) r :=
      ((x i).tracePath_seed_dist (hNear i) w).trans hD
    have hy : y.tracePath w ∈ closedBall (newtonSeedInput α w) r :=
      (y.tracePath_seed_dist hNearY w).trans hD
    have he := A.first_variation_on_ball (jets.tube w hw) (jets.second w hw) hy hxi
    have hd := NewtonLimitState.tracePath_dist_le (x i) y w
    rw [dist_eq_norm] at hd
    have hv := (A.first ((x i).tracePath w)-A.first (y.tracePath w)).le_opNorm u
    rw [hu,mul_one] at hv
    exact hv.trans (he.trans (mul_le_mul_of_nonneg_left hd jets.bound_nonneg))
  refine ⟨bounded_tendsto_of_uniform_norm_le _ _ ht0 (fun _ => dist_nonneg) ?_,
    bounded_tendsto_of_uniform_norm_le _ _ hc (fun _ => mul_nonneg jets.bound_nonneg dist_nonneg) ?_,
    bounded_tendsto_of_uniform_norm_le _ _ hc (fun _ => mul_nonneg jets.bound_nonneg dist_nonneg) ?_⟩
  · intro i z
    change ‖newtonVectorEval (X i).tangent z-newtonVectorEval Y.tangent z‖ ≤ d i
    rw [(hX i).tangent,hY.tangent]
    exact (((x i).2.1-y.2.1).norm_coe_le_norm _).trans
      (newtonActive_dist_components (x:=x i) (y:=y) le_rfl).2.1
  · intro i z
    change ‖newtonVectorEval (X i).fast z-newtonVectorEval Y.fast z‖ ≤ C*d i
    rw [(hX i).fast,hY.fast]
    exact hCol i z ambientFastDirection (newtonAmbientBasis_norm (1:Fin 5))
  · intro i z
    change ‖newtonVectorEval (X i).slow z-newtonVectorEval Y.slow z‖ ≤ C*d i
    rw [(hX i).slow,hY.slow]
    exact hCol i z ambientSlowDirection (newtonAmbientBasis_norm (2:Fin 5))


#print axioms NewtonLimitColumnReads.tendsto

end
end CoupledNewtonData
end BasinCrisis
