/- Frozen reference for family 045. Keep separate from the candidate import graph. -/
import NT.DynamicalSystems.InformationDimension.BakerAttractor
import NT.DynamicalSystems.InformationDimension.BranchRates

open Set Filter Real MeasureTheory
open scoped Topology ENNReal

namespace FOY
noncomputable section

theorem goodBakerParams_nonempty : goodBakerParams.Nonempty := by
  let x : BakerSpace := (((1/3,1/8),1/8),(1/8,3/4))
  have hx : x ∈ bakerDomain := by
    norm_num [x,bakerDomain,shapeDomain,placements,cutting,width₀,width₁,offset₀,offset₁]
  exact closure_nonempty_iff.mp ⟨x,bakerDomain_subset_closure_good hx⟩

/-- Farmer–Ott–Yorke, Eq. (28) and Conjecture 4, for the separated
generalized-baker family. On the stated full-measure parameter subset,
the same ergodic probability that is obtained from the positive-area
physical basin violates the relative Gaussian estimate for its actual
Euclidean grid masses, using its own information mean and variance. -/
theorem geometric_conjecture4_counterexample {x : BakerSpace} (hx : x ∈ goodBakerParams) :
    let B := orderedGeometricStrips x hx.1
    let H := geometricPlacement x hx.1
    let T := H.planarBaker
    Function.Bijective T ∧ Ergodic T B.annularLaw ∧
    IsCompact B.annularAttractor ∧ T '' B.annularAttractor = B.annularAttractor ∧
    B.annularLaw B.annularAttractor=1 ∧
    (∀ z ∈ Strips.halfOpenTrap, Tendsto
      (fun n => Metric.infDist ((T^[n]) (polarPoint z)) B.annularAttractor) atTop (𝓝 0)) ∧
    0 < (volume : Measure ℂ) openAnnulus ∧
    (∀ᵐ z ∂(volume : Measure ℂ).restrict openAnnulus, ∀ F : ℂ → ℝ, Continuous F →
      Tendsto (finiteAverage (fun n => F ((T^[n]) z))) atTop
        (𝓝 (∫ w, F w ∂B.annularLaw))) ∧
    ∃ C L c : ℝ, 1≤C ∧ 0<L ∧ 0<c ∧ ∀ η>0, ∀ᶠ r in atTop,
      (∀ y∈Icc (B.rareLower C r) (B.rareUpper C L r),
        (y - B.lawMean (comparisonEps C r))^2 / B.lawVariance (comparisonEps C r) ≤
          η*log (1/comparisonEps C r)) ∧
      exp (c*r) ≤ (B.informationLaw (comparisonEps C r)
        (Icc (B.rareLower C r) (B.rareUpper C L r))).toReal /
        normalMass (B.lawMean (comparisonEps C r)) (B.lawVariance (comparisonEps C r))
          (B.rareLower C r) (B.rareUpper C L r) := by
  let B := orderedGeometricStrips x hx.1
  let H := geometricPlacement x hx.1
  obtain ⟨_,hBij,hVol,hBasin,hFail⟩ := geometric_baker_basin_and_window hx
  exact ⟨hBij,H.planarBaker_ergodic,B.annularAttractor_compact,H.annularAttractor_invariant,
    B.annularLaw_supported_on_attractor,fun _ hz => H.annularAttractor_attracts hz,hVol,hBasin,hFail⟩

#print axioms goodBakerParams_nonempty
#print axioms geometric_conjecture4_counterexample

end
end FOY
