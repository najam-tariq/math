import NT.DynamicalSystems.BasinCrisis.NewtonReferenceSeed
import NT.DynamicalSystems.BasinCrisis.NewtonSampledNeighborhood

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

private theorem ref_fast_unit_norm : ‖ambientFastDirection‖ = 1 := by
  norm_num [ambientFastDirection,newtonFastUnit,Prod.norm_def]
private theorem ref_slow_unit_norm : ‖ambientSlowDirection‖ = 1 := by
  norm_num [ambientSlowDirection,newtonSlowUnit,Prod.norm_def]
private theorem ref_mu_unit_norm : ‖((0,1,0):NewtonParameterizedState)‖ = 1 := by
  norm_num [Prod.norm_def]
private theorem ref_nu_unit_norm : ‖((0,0,1):NewtonParameterizedState)‖ = 1 := by
  norm_num [Prod.norm_def]

/-- Verify the sampled first-two-pivot neighborhood directly against
the literal reference ambient jet. The reference shear is measured
separately, so a near-diagonal condition does not identify it with
zero. This can be applied at moving points whose sampled jets
satisfy the uniform difference bound. -/
theorem sampled_near_literal_reference {s L δ ε ρ : ℝ}
    (X : NewtonFrameSamples s) (D : fourierStrip s → NewtonParameterizedState →L[ℂ] NewtonFrameVec)
    (hD : ∀ z, ‖D z-complexReferenceAxisJet L δ ε z 0‖ ≤ ρ)
    (hU : ∀ z : fourierStrip s, ‖complexReferenceShear δ z‖ ≤ ρ)
    (hf : ∀ z, X.derivative z = (newtonStatePartial (D z)).toLinearMap)
    (hμ : ∀ z, X.heightParameter z = newtonHeightParameterColumn (D z))
    (hν : ∀ z, X.angleParameter z = newtonAngleParameterColumn (D z))
    (htan : ∀ z, ‖X.tangent z-newtonTangentUnit‖ ≤ ρ)
    (ht : ∀ z, ‖X.tilt z‖ ≤ ρ) (ht' : ∀ z, ‖X.tiltShift z‖ ≤ ρ)
    (hh : ∀ z, ‖X.scaleLog z‖ ≤ ρ) (hh' : ∀ z, ‖X.scaleLogShift z‖ ≤ ρ) :
    NearNewtonFrameSamples X ε ρ := by
  have hCol (z : fourierStrip s) (u : NewtonParameterizedState) (hu : ‖u‖ = 1) :
      ‖D z u-complexReferenceAxisJet L δ ε z 0 u‖ ≤ ρ := by
    have h := (D z-complexReferenceAxisJet L δ ε z 0).le_opNorm u
    rw [hu,mul_one] at h
    exact h.trans (hD z)
  have hf' z : ‖X.derivative z newtonFastUnit-(complexReferenceShear δ z,(L:ℂ),0)‖ ≤ ρ := by
    have h := hCol z ambientFastDirection ref_fast_unit_norm
    rw [complexReferenceAxisJet_fast] at h
    rw [hf z]
    exact h
  have hs' z : ‖X.derivative z newtonSlowUnit-(0,0,1)‖ ≤ ρ := by
    have h := hCol z ambientSlowDirection ref_slow_unit_norm
    rw [complexReferenceAxisJet_slow,complexReferenceRadialDerivative_zero,mul_zero,sub_zero] at h
    rw [hf z]
    exact h
  have hp (p : NewtonFrameVec) : ‖p.1‖ ≤ ‖p‖ := le_max_left _ _
  have hz (p : NewtonFrameVec) : ‖p.2.2‖ ≤ ‖p‖ := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨htan,ht,ht',hh,hh',?_,?_,?_,?_,?_⟩
  · intro z
    have hs : ‖(X.derivative z newtonFastUnit).1-complexReferenceShear δ z‖ ≤ ρ :=
      (hp _).trans (hf' z)
    have ht := norm_sub_norm_le (X.derivative z newtonFastUnit).1 (complexReferenceShear δ z)
    linarith [hU z]
  · intro z
    simpa only [Prod.fst_sub,sub_zero] using (hp _).trans (hs' z)
  · intro z
    simpa only [Prod.snd_sub,sub_zero] using (hz _).trans (hf' z)
  · intro z
    have h := hCol z (0,1,0) ref_mu_unit_norm
    change ‖newtonHeightParameterColumn (D z)-newtonHeightParameterColumn (complexReferenceAxisJet L δ ε z 0)‖ ≤ _ at h
    rw [complexReferenceAxisJet_height_parameter] at h
    rwa [hμ]
  · intro z
    have h := hCol z (0,0,1) ref_nu_unit_norm
    change ‖newtonAngleParameterColumn (D z)-newtonAngleParameterColumn (complexReferenceAxisJet L δ ε z 0)‖ ≤ _ at h
    rw [complexReferenceAxisJet_angle_parameter] at h
    rwa [hν]

#print axioms sampled_near_literal_reference

end
end CoupledNewtonData
end BasinCrisis
