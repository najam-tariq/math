import NT.DynamicalSystems.AutonomousAttractor.ProductSpectralNoTorusFactor
import NT.DynamicalSystems.AutonomousAttractor.ResponseProductAmbientMeasure
import NT.DynamicalSystems.AutonomousAttractor.ResponseProductNoPiecewiseSurface
import NT.DynamicalSystems.AutonomousAttractor.ResponseProductPositiveExponent

namespace AutonomousStrange.BaseProjective

open Filter Function Set MeasureTheory
open scoped Topology
noncomputable section

open ResponseTriangular

/-- The checked dynamical conclusions for one product, keeping the
attractor, field and the same physical probability in one statement. -/
structure CertifiedProductDynamics
    (T : ℝ→ProductPhaseSpace→ProductPhaseSpace) (K : Set ProductPhaseSpace)
    (field : ProductPhaseSpace→(ℝ×V)) (signedMap : VT→ProductPhaseSpace)
    (zeroExponent : ProductPhaseSpace→Prop) (ν : Measure ProductPhaseSpace) : Prop where
  followsField : ∀ z : (ℝ×V), ∃ γ : ℝ→(ℝ×V),
    γ 0=z ∧ ∀ t, T t (passageProject z)=passageProject (γ t) ∧
      HasDerivAt (fun r => (productChartInv (γ t)).symm (T r (passageProject z)))
        (field (T t (passageProject z))) t
  compact : IsCompact K
  invariant : ∀ t, T t '' K=K
  fullForwardLimit : ∀ z : ProductPhaseSpace,
    {x | MapClusterPt x atTop (fun t : ℝ => T t z)}=K
  denseForwardOrbit : ∀ z∈K, closure ((fun t : ℝ => T t z) '' Ici 0)=K
  infinite : K.Infinite
  emptyInterior : interior K=∅
  noRegularCover : ∀ pieces : ℕ→ProductRegularPiece, K≠⋃ n, (pieces n).image
  signedGraph : ∃ h : SignedAttractorBase→ℝ, Continuous h ∧ (∀ x, ¬ LipschitzNear h x) ∧
    ∀ q : VT, signedMap q∈K ↔ (signedGraphCoordinates q).2=h (signedGraphCoordinates q).1
  signedGraphNull : (volume : Measure (SignedAttractorBase×ℝ))
    (signedGraphCoordinates '' (signedMap ⁻¹' K))=0
  zeroTopExponent : ∀ᵐ z ∂(volume : Measure ProductPhaseSpace), zeroExponent z
  probability : ν univ=1
  preserves : ∀ t, MeasurePreserving (T t) ν ν
  fullSupport : ν.support=K
  physicalAverages : ∀ᵐ z ∂(volume : Measure ProductPhaseSpace),
    ∀ f : ProductPhaseSpace→ℝ, Continuous f → (∃ A : ℝ, ∀ w, |f w|≤A) →
      Tendsto (fun t : ℝ => (∫ s in (0:ℝ)..t, f (T s z))/t)
        atTop (𝓝 (∫ w, f w ∂ν))
  spectralWeakMixing : ProductSpectrallyWeakMixing T ν
  noTorusFactor : ∀ k : ℕ, 0<k → ¬ Nonempty (ProductTorusFactor T ν k)

variable (p : Parameter) (i : SmoothResponseChoice) (d : ClockDenominators)
  (c : ℝ) {B : ℝ} (hB : 0≤B) (hPulse : ∀ s, sectionPulse s≤B)
  (hR : ∀ x, |cosineRoof d.q c x-1|≤(2*(B+1))⁻¹)

local notation "ψ" => responseGraph (baseReturn p) (responseChoiceRho i) (responseChoiceOn i Prod.fst Prod.snd)
local notation "K" => productAttractor p d.beta i d.strict c hB hPulse hR
local notation "T" => productTime p d.beta i d.strict c hB hPulse hR
local notation "P" => signedProjection p d.beta i d.strict c (fun x => roof_mem_of_close hB (hR x))
local notation "F" => roofToProduct p d.beta i d.strict c hB hPulse hR

/-- The specified product flow, measured with the ordinary product of
the four circle Haar measures and the real response Lebesgue measure. -/
def VerifiedAutonomousOutcome : Prop :=
  ∃ ν : Measure ProductPhaseSpace, CertifiedProductDynamics T K
    (productVectorCoefficients p d.beta i d.q c) (F ∘ P)
    (fun z => Tendsto (fun t : ℝ => Real.log ‖fderiv ℝ
      (productFlatTimeMap p d.beta i d.strict c hB hPulse hR (canonicalFlatLift z) t)
      (canonicalFlatLift z)‖/t) atTop (𝓝 0)) ν

set_option maxHeartbeats 950000 in
/-- The original product-flow conclusions share a single explicitly
constructed probability under the checked scalar parameter hypotheses. -/
theorem verifiedAutonomousOutcome (hα : Irrational p.1) (hβ : Irrational d.beta)
    (hDense : DenseRange (fun k : ℤ => k • ((d.beta:UnitAddCircle),(p.1:UnitAddCircle))))
    (hMin : ForwardMinimal (ClockMinimalSet.turn (baseReturn p) (d.beta:UnitAddCircle)))
    (hRough : ∀ x, ¬ LipschitzNear ψ x) (hc : c≠0)
    (hPos : 0<averagedPlaneExponent p) :
    VerifiedAutonomousOutcome p i d c hB hPulse hR := by
  have hNorm := operator_norm_exponents_ae_averaged p hα
  have hRates := two_sided_vector_decay_ae_of_operator_limits p hPos hPos hNorm.1 hNorm.2
  have hRates' : ∀ᵐ θ ∂(volume : Measure UnitAddCircle), ∃ (u s : ℂ) (Lu Ls : ℝ),
      wedge u s≠0 ∧ 0<Lu ∧ Ls<0 ∧ growthLimit p θ u Lu ∧ growthLimit p θ s Ls ∧
        Tendsto (fun n : ℕ => ‖planeBackOrbit p θ u n‖) atTop (𝓝 0) := by
    filter_upwards [hRates] with θ hθ
    obtain ⟨u,s,hw,hU,hS,_,hBack⟩ := hθ
    exact ⟨u,s,averagedPlaneExponent p,-averagedPlaneExponent p,hw,hPos,neg_lt_zero.mpr hPos,hU,hS,hBack⟩
  obtain ⟨line,stable,hlm,hsm,hCov,hSplit⟩ := measurable_covariant_lines_of_two_sided_decay p hRates'
  have hLine := hCov.mono fun _ h => h.1
  let ν := invariantProductMeasure p i d line c hB hPulse hR
  have hMass : ν univ=1 := invariantProductMeasure_univ p i d line c hB hPulse hR hlm
  letI : IsProbabilityMeasure ν := ⟨hMass⟩
  have hSpec : ProductSpectrallyWeakMixing T ν := by
    intro freq f hf hLp he
    exact invariantProductMeasure_eigenfunctions p i d line c hB hPulse hR
      hlm hLine hβ hDense hc f hf hLp he
  refine ⟨ν,?_⟩
  refine
    { followsField := ?_
      compact := isCompact_productAttractor p d.beta i d.strict c hB hPulse hR
      invariant := productAttractor_invariant p d.beta i d.strict c hB hPulse hR hMin
      fullForwardLimit := productAttractor_full_forward_limit p d.beta i d.strict c hB hPulse hR hMin
      denseForwardOrbit := productAttractor_forwardOrbit_closure p d.beta i d.strict c hB hPulse hR hMin
      infinite := productAttractor_infinite p d.beta i d.strict c hB hPulse hR
      emptyInterior := productAttractor_empty_interior p d.beta i d.strict c hB hPulse hR
      noRegularCover := productAttractor_not_piecewise_C1 p d.beta i d.strict c hB hPulse hR hRough
      signedGraph := ?_
      signedGraphNull := ?_
      zeroTopExponent := ?_
      probability := hMass
      preserves := invariantProductMeasure_preserved p i d line c hB hPulse hR hlm hLine
      fullSupport := invariantProductMeasure_support p i d line c hB hPulse hR hlm hLine hMin
      physicalAverages := ?_
      spectralWeakMixing := hSpec
      noTorusFactor := fun _ hk => no_productTorusFactor_of_spectral hSpec hk }
  · intro z
    refine ⟨completePassageTrajectory p d.beta i d.strict c hB hPulse hR z,
      completePassageTrajectory_zero p d.beta i d.strict c hB hPulse hR z,fun t => ⟨?_,?_⟩⟩
    · exact productTime_trajectory p d.beta i d.strict c hB hPulse hR z t
    · exact productTime_deriv_flat_chart p d.beta i d.strict c hB hPulse hR z t
  · exact ⟨signedAttractorResponse p i,continuous_signedAttractorResponse p i,
      signedAttractorResponse_nowhere_lipschitz p i hRough,
      productAttractor_mem_signed_response p i d.beta d.strict c hB hPulse hR⟩
  · apply measure_mono_null _ (heightGraph_product_measure_zero (signedAttractorResponse p i)
      (continuous_signedAttractorResponse p i).measurable (volume : Measure SignedAttractorBase))
    rintro _ ⟨q,hq,rfl⟩
    exact (productAttractor_mem_signed_response p i d.beta d.strict c hB hPulse hR q).1 hq
  · have hFiber : ∀ᵐ θ ∂(volume : Measure UnitAddCircle), ∃ u s Ls, u≠0 ∧ s≠0 ∧
        wedge u s≠0 ∧ Ls<0 ∧ growthLimit p θ u (averagedPlaneExponent p) ∧ growthLimit p θ s Ls := by
      filter_upwards [hRates] with θ hθ
      obtain ⟨u,s,hw,hU,hS,_,_⟩ := hθ
      have hu : u≠0 := fun he => hw (by simp [he,wedge])
      have hs : s≠0 := fun he => hw (by simp [he,wedge])
      exact ⟨u,s,-averagedPlaneExponent p,hu,hs,hw,neg_lt_zero.mpr hPos,hU,hS⟩
    exact ae_product_of_ae_flatLift
      (productFlow_flat_lyapunov_ae_volume_of_split p d.beta i d.strict c hB hPulse hR hPos hFiber)
  · have hCovA := invariantProductMeasure_physical_ae_cover_of_dense_split p i d line c hB hPulse hR
      hlm hβ hDense stable hsm hLine hSplit
    filter_upwards [ae_product_of_ae_flatLift hCovA] with z hz
    simpa only [canonicalFlatLift_projects] using hz

#print axioms verifiedAutonomousOutcome

end
end AutonomousStrange.BaseProjective
