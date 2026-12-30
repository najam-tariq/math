import NT.StatisticsAndLearning.LeastAngleRegression.FamilyMoment
import NT.StatisticsAndLearning.LeastAngleRegression.FamilyExact

namespace LastLasso

open MeasureTheory Filter Set
open scoped Topology BigOperators

noncomputable section

/-- The literal archived fixed-design covariance witness for the
last-size-two approximation in the source's Section 4, printed page 426. -/
def ArchivedCounterexample : Prop :=
    FullRank design ∧
    (∀ i : Fin 4, (∑ j : Fin 5, design i j)=0 ∧ (∑ j : Fin 5, (design i j)^2)=1) ∧
    (25000 < covarianceDegrees globallySelectedFit (1/1000000)) ∧
    (∀ σ : ℝ, 0<σ → ∀ᵐ z ∂gaussianNoise,
      FirstTwoFit (shifted σ z) (selectedPenalty (scores (shifted σ z)))
        (selectedCoefficients (scores (shifted σ z)))) ∧
    Tendsto (covarianceDegrees globallySelectedFit) (𝓝[>] (0:ℝ)) atTop ∧
    (∀ σ : ℝ, 0<σ → ∀ᵐ z ∂gaussianNoise, DistinctKnotEvents (shifted σ z))

/-- The same strict bound holds on an open neighborhood of the finite
example, with an exact size-two model almost surely in every experiment. -/
def ArchivedNeighborhood : Prop :=
    ∃ U : Set FamilyPoint,
      IsOpen U ∧ atDesign (shiftedMean (1/1000000)) ∈ U ∧
      ∀ x∈U, 25000 < familyCovariance (1/1000000) x ∧
        ∀ᵐ z ∂gaussianNoise,
          FamilyFirstTwo (noisyAt (1/1000000) z x)
            (familyPenalty (noisyAt (1/1000000) z x))
            (familySelected (noisyAt (1/1000000) z x))

end
end LastLasso
