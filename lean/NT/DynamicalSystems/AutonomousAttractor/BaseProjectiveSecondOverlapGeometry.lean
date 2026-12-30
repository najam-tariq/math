import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveSecondStripWidths
import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveSecondOverlapCrossing

namespace AutonomousStrange.BaseProjective

open Set
noncomputable section

/-- On the same concrete positive-measure parameter set, the second
strips have their exponential fiber widths and their genuine overlap
projects into the interior of each first higher component. -/
theorem concrete_secondOverlap_geometry (σ : ℝ) (hσ : 0 < σ)
    (M L K : ℕ) (hM : 0 < M) (hL : 40*(M+2) ≤ L+1) (hK : 0 < K) :
    ∃ B : ℝ, 24 ≤ B ∧ ∀ b ≥ B, ∀ α : ℝ, (α:UnitAddCircle)∈BaseDiophantine.good σ →
      ∃ (hb : 24 ≤ b) (m : ℕ) (V : Set ℝ), M < m ∧ IsOpen V ∧
        0 < MeasureTheory.volume V ∧ V⊆Ioo (1/8) (3/8) ∧
        ∀ τ∈V,
          let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
          secondOverlap b p M m ⊆ firstOverlap b p M ∧
          stripFiberWidthLE (criticalForwardStrip b p (firstHigherCritical b p M) m) ((b⁻¹)^(m/2)/2) ∧
          stripFiberWidthLE (criticalBackwardStrip b p (firstHigherCritical b p M) m) ((b⁻¹)^(m/2)/2) ∧
          ∀ i : InitialArcLabel,
            (secondHigherCritical b p M m ∩ initialArc (initialBandRadius b) τ i).Nonempty := by
  obtain ⟨B,hB,h⟩ := concrete_secondStrips_width σ hσ M L K hM hL hK
  refine ⟨B,hB,?_⟩
  intro b hb α hα
  obtain ⟨hb',m,V,hm,_,hVo,hV,hsub,hgeo⟩ := h b hb α hα
  refine ⟨hb',m,V,hm,hVo,hV,hsub,?_⟩
  intro τ hτ
  obtain ⟨hc,hF,hE⟩ := hgeo τ hτ
  have hwin : τ∈initialTwistWindow := Ioo_subset_Icc_self (hsub hτ)
  exact ⟨hc.nested,hF,hE,
    fun i => secondHigherCritical_meets_first_component b α τ hb' hwin hM hm hc.initial i hc⟩

#print axioms concrete_secondOverlap_geometry

end
end AutonomousStrange.BaseProjective
