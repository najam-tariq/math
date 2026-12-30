import NT.DynamicalSystems.AutonomousAttractor.BoundedPointwiseErgodic
import NT.DynamicalSystems.AutonomousAttractor.ResponseRotationEmpirical

namespace AutonomousStrange.BaseProjective

open Filter Function Set MeasureTheory
open scoped Topology

noncomputable section

theorem sectionRotation_pointwise_bounded (d : ClockDenominators) (α : ℝ)
    (hDense : DenseRange (fun k : ℤ => k • ((d.beta:UnitAddCircle),(α:UnitAddCircle))))
    (g : RotationBase→ℝ) (hg : Measurable g) (hBound : ∃ A : ℝ, ∀ a, |g a|≤A) :
    ∀ᵐ a ∂ClockDenominators.sectionHaar,
      Tendsto (realOrbitAverage (d.sectionRotation α) g a) atTop
        (𝓝 (∫ b, g b ∂ClockDenominators.sectionHaar)) := by
  letI : IsProbabilityMeasure ClockDenominators.sectionHaar := ⟨by
    change ((volume : Measure UnitAddCircle).prod (volume : Measure UnitAddCircle)) univ=1
    rw [← univ_prod_univ,Measure.prod_prod,UnitAddCircle.measure_univ,one_mul]⟩
  obtain ⟨A,hA⟩ := hBound
  filter_upwards [birkhoffAverage_ae_tendsto_integral_of_ergodic
    (d.sectionRotation_ergodic_of_dense α hDense) hg hA] with a ha
  exact ha.congr (fun n => real_birkhoffAverage_eq_div (d.sectionRotation α) g n a)

variable (p : Parameter) (i : SmoothResponseChoice) (d : ClockDenominators)
  (line : UnitAddCircle→UnitAddCircle) (c : ℝ) {B : ℝ} (hB : 0≤B)
  (hPulse : ∀ s, sectionPulse s≤B)
  (hR : ∀ x, |cosineRoof d.q c x-1|≤(2*(B+1))⁻¹)

open ResponseTriangular

/-- The rotation's pointwise ergodic input follows from density of its
integer orbit. Measurable covariant splitting data are still required
for the actual projective cocycle. -/
theorem invariantProductMeasure_physical_ae_cover_of_dense_split
    (hmeas : Measurable line)
    (hβ : Irrational d.beta)
    (hDense : DenseRange (fun k : ℤ => k • ((d.beta:UnitAddCircle),(p.1:UnitAddCircle))))
    (stable : UnitAddCircle→UnitAddCircle) (hStable : Measurable stable)
    (hCov : ∀ᵐ θ ∂(volume : Measure UnitAddCircle),
      line (θ+(p.1:UnitAddCircle))=(baseReturn p (θ,line θ)).2)
    (hSplit : ∀ᵐ θ ∂(volume : Measure UnitAddCircle),
      ∃ (u s : ℂ) (hu : u≠0) (hs : s≠0) (Lu Ls : ℝ),
        wedge u s≠0 ∧ circleLine u hu=line θ ∧ circleLine s hs=stable θ ∧
        0<Lu ∧ Ls<0 ∧ growthLimit p θ u Lu ∧ growthLimit p θ s Ls) :
    ∀ᵐ z ∂(volume : Measure (ℝ×V)),
      ∀ f : ProductPhaseSpace→ℝ, Continuous f → (∃ A : ℝ, ∀ w, |f w|≤A) →
        Tendsto (fun t : ℝ =>
          (∫ s in (0:ℝ)..t, f (productTime p d.beta i d.strict c hB hPulse hR s (passageProject z)))/t)
          atTop (𝓝 (∫ w, f w ∂(invariantProductMeasure p i d line c hB hPulse hR))) :=
  invariantProductMeasure_physical_ae_cover_of_pointwise p i d line c hB hPulse hR hmeas hβ stable
    hStable hCov hSplit (sectionRotation_pointwise_bounded d p.1 hDense)

#print axioms sectionRotation_pointwise_bounded
#print axioms invariantProductMeasure_physical_ae_cover_of_dense_split

end
end AutonomousStrange.BaseProjective
