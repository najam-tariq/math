import NT.DynamicalSystems.InformationDimension.GeometricComparison
import NT.DynamicalSystems.InformationDimension.PlanarBasin

open Set Filter Real MeasureTheory
open scoped Topology ENNReal

namespace FOY
noncomputable section

theorem geometricStrips_strict {x : BakerSpace} (hx : x ∈ bakerDomain) :
    (∀ i, 0<(geometricStrips x hx).offset i) ∧
    ∀ i, (geometricStrips x hx).offset i+(geometricStrips x hx).scale i<1 := by
  have h₀ : rexp (-(-log (width₀ x)))=width₀ x := by rw [neg_neg,exp_log hx.1.2.1.1]
  have h₁ : rexp (-(-log (width₁ x)))=width₁ x := by rw [neg_neg,exp_log hx.1.2.2.1]
  constructor
  · intro i
    cases i
    · exact hx.2.1.1
    · exact hx.2.2.1.1
  · intro i
    cases i
    · change offset₀ x + rexp (-(-log (width₀ x))) < 1
      rw [h₀]
      exact hx.2.1.2
    · change offset₁ x + rexp (-(-log (width₁ x))) < 1
      rw [h₁]
      exact hx.2.2.1.2

theorem orderedGeometricStrips_strict {x : BakerSpace} (hx : x ∈ bakerDomain) :
    (∀ i, 0<(orderedGeometricStrips x hx).offset i) ∧
    ∀ i, (orderedGeometricStrips x hx).offset i+(orderedGeometricStrips x hx).scale i<1 := by
  let G := geometricStrips x hx
  have h := geometricStrips_strict hx
  change (∀ i, 0<(if 0≤G.param.d then G else G.reverseBranches).offset i) ∧
    ∀ i, (if 0≤G.param.d then G else G.reverseBranches).offset i+
      (if 0≤G.param.d then G else G.reverseBranches).scale i<1
  by_cases hd : 0≤G.param.d
  · rw [if_pos hd]
    exact h
  · simp only [if_neg hd]
    constructor
    · exact fun i => h.1 (!i)
    · intro i
      cases i
      · exact h.2 true
      · exact h.2 false

namespace Strips

variable (B : Strips)

def interiorPlacementOf (h₀ : ∀ i, 0<B.offset i)
    (h₁ : ∀ i, B.offset i+B.scale i<1) : B.InteriorPlacement := by
  by_cases h : B.offset false+B.scale false<B.offset true
  · exact ⟨false,h₀ false,h,h₁ true⟩
  · have hs := B.separated
    change B.offset false+B.scale false+B.gap≤B.offset true ∨
      B.offset true+B.scale true+B.gap≤B.offset false at hs
    have hh := hs.resolve_left (fun q => h (by linarith only [q,B.gap_pos]))
    have h' : B.offset true+B.scale true<B.offset false := by linarith only [hh,B.gap_pos]
    exact ⟨true,h₀ true,h',h₁ false⟩

namespace InteriorPlacement

variable {B}

theorem outsideRadial_measurable (H : B.InteriorPlacement) :
    Measurable (outsideRadial H.a H.b H.c H.d) := by
  unfold outsideRadial
  apply Measurable.piecewise measurableSet_Iio
  · fun_prop
  · apply Measurable.piecewise measurableSet_Iio <;> fun_prop

theorem extendedChart_measurable (H : B.InteriorPlacement) : Measurable H.extendedChart :=
  B.chartStep_measurable.piecewise (measurable_fst measurableSet_Ico)
    ((H.outsideRadial_measurable.comp measurable_fst).prodMk measurable_snd)

theorem planarBaker_measurable (H : B.InteriorPlacement) : Measurable H.planarBaker := by
  unfold planarBaker
  exact measurable_const.piecewise (MeasurableSet.singleton (0:ℂ))
    (polarPoint_continuous.measurable.comp (H.extendedChart_measurable.comp polarRead_measurable))

end InteriorPlacement
end Strips

def geometricPlacement (x : BakerSpace) (hx : x ∈ bakerDomain) :
    (orderedGeometricStrips x hx).InteriorPlacement :=
  (orderedGeometricStrips x hx).interiorPlacementOf (orderedGeometricStrips_strict hx).1
    (orderedGeometricStrips_strict hx).2

/-- On the open dense full-measure parameter subset, the same annular
law is a basin limit for an explicit invertible planar baker and fails
the published relative Gaussian estimate for its actual fixed squares. -/
theorem geometric_baker_basin_and_window {x : BakerSpace} (hx : x ∈ goodBakerParams) :
    let B := orderedGeometricStrips x hx.1
    let T := (geometricPlacement x hx.1).planarBaker
    Measurable T ∧ Function.Bijective T ∧ 0 < (volume : Measure ℂ) openAnnulus ∧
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
  exact ⟨(geometricPlacement x hx.1).planarBaker_measurable,
    (geometricPlacement x hx.1).planarBaker_bijective,openAnnulus_volume_pos,
    (geometricPlacement x hx.1).planar_physical_basin,geometric_gaussian_window hx⟩

#print axioms geometric_baker_basin_and_window

end
end FOY
