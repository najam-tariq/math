import NT.DiscreteGeometry.MixedPackings.SuspensionVariance

open Set Real MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace TSStack
noncomputable section

/-- The checked stationary nonhyperuniformity witness. The geometry
is saturated and the ball count grows super-volume in variance under
the very same normalized law that is stationary. No global
strict-jamming or ergodicity premise is asserted here. -/
theorem stationary_saturated_ball_count_lower :
    (∀ x : SuspensionAmbient,
      (ambientStack x).euclideanCenters.Pairwise (fun p q => sqrt 2 ≤ dist p q) ∧
      ∀ p : EuclideanSpace ℝ (Fin 4), ∃ q∈(ambientStack x).euclideanCenters, dist p q < sqrt 2) ∧
    (∀ (t : ℝ) (a : R3) (F : Set (EuclideanSpace ℝ (Fin 4)) → ℝ≥0∞),
      (∫⁻ x, F ((fun z => z+toEuclidean (a,t)) '' (ambientStack x).euclideanCenters) ∂suspensionLaw) =
        ∫⁻ x, F (ambientStack x).euclideanCenters ∂suspensionLaw) ∧
    ∃ c>0, ∀ R : ℝ, 16*Stacking.maxHeight ≤ R →
      c*R^7 ≤ Var[suspendedBallCount R;suspensionLaw] :=
  ⟨fun x => (ambientStack x).strictly_saturated_packing,
    suspended_packing_stationary,
    Stacking.ballVarianceCoeff,Stacking.ballVarianceCoeff_pos,
    fun _ hR => suspended_ball_count_variance hR⟩

#print axioms stationary_saturated_ball_count_lower

end
end TSStack
