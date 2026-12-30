/- Frozen reference for family 027. Keep separate from the candidate import graph. -/
import NT.MetricGeometry.SparseBranches.FullBaseDifferentiation
import NT.MetricGeometry.SparseBranches.TowerGeodesic

open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal BoundedContinuousFunction
namespace SparseBranching
noncomputable section

/-- The explicit model and measured convergence used for a
non-normed tangent of the square rescalings. -/
def HasNonNormedMeasuredSquareTangent (p : TowerLimit) : Prop :=
  ∃ Y : Type, ∃ d : MetricSpace Y, letI := d; letI : MeasurableSpace Y := borel Y
    ∃ o : Y, ProperSpace Y ∧ ∃ A : BorelSquareSequence Y p o,
      ∃ (m : ℕ→ℕ) (ξ : Measure Y), StrictMono m ∧ IsLocallyFiniteMeasure ξ ∧
        (∀ y : Y, ∀ r : ℝ, 0<r → 0<ξ (Metric.ball y r)) ∧
        (∀ (f : Y →ᵇ ℝ≥0), HasCompactSupport f →
          Tendsto (fun k => ∫⁻ x, (f x:ℝ≥0∞) ∂(A.localPush (m k))) atTop
            (𝓝 (∫⁻ x, (f x:ℝ≥0∞) ∂ξ))) ∧
        ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
          IsEmpty (Y ≃ᵢ E)

/-- Concrete counterexample data for Cheeger 4.65 in the source's
Lipschitz-test formulation of the weak Poincaré hypothesis. The
single chart is the projection to the unit interval. Both predicted
conclusions fail for the actual inverse limit and reference law. -/
theorem cheeger_4_65_squareBranching_counterexample :
    (∀ p q : TowerLimit, ∃ γ : RealPosition→TowerLimit,
      γ ⟨0,by norm_num⟩=p ∧ γ ⟨1,by norm_num⟩=q ∧
        ∀ s t, dist (γ s) (γ t)=dist p q*dist s t) ∧
    IsProbabilityMeasure limitLaw ∧
    (∀ (p : TowerLimit) (r : ℝ), 0<r →
      0<limitLaw (Metric.ball p r) ∧
      limitLaw (Metric.ball p (2*r))≤128*limitLaw (Metric.ball p r)) ∧
    WeakPoincareForLipschitz 2 ∧
    LipschitzWith 1 limitBase ∧
    (∀ (f : TowerLimit→ℝ) (K : ℝ≥0), LipschitzWith K f →
      Measurable (baseSlopeField f K) ∧
      ∀ᵐ p ∂limitLaw, HasBaseDifferential f p (baseSlopeField f K p) ∧
        ∀ a, HasBaseDifferential f p a → a=baseSlopeField f K p) ∧
    (∀ E : Set TowerLimit, 0<limitLaw E → dimH E=1) ∧
    ¬CoveredByCountablyManyCurves ∧
    ∀ p : TowerLimit, HasNonNormedMeasuredSquareTangent p := by
  refine ⟨towerLimit_geodesic,inferInstance,?_,limitLaw_weakPoincare_two,limitBase_lipschitz,?_,
    fun _ h => dimH_eq_one_of_positive_limitLaw h,not_coveredByCountablyManyCurves,
    exists_measured_non_normed_square_limit⟩
  · intro p r hr
    exact ⟨limitLaw_open_ball_pos p hr,limitLaw_openBall_doubling p hr⟩
  · intro f K hf
    refine ⟨baseSlopeField_measurable hf.continuous K,?_⟩
    filter_upwards [baseSlopeField_full_differential_ae hf] with p hp
    exact ⟨hp,fun a ha => hasBaseDifferential_unique ha hp⟩

#print axioms cheeger_4_65_squareBranching_counterexample

end
end SparseBranching
