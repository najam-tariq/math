import NT.DynamicalSystems.BasinCrisis.NewtonScaleLimitContinuity
import NT.DynamicalSystems.BasinCrisis.NewtonSampledRestriction
import NT.DynamicalSystems.BasinCrisis.NewtonActiveStripState

namespace BasinCrisis

open Filter
open scoped Topology
noncomputable section

/-- Inversion is uniformly Lipschitz at the phase tangents used in
the actual normal read. The proof is pointwise and then takes the
strip supremum. -/
theorem stripReciprocal_diff_le_four {s : ℝ} (u v : StripFunction s)
    (hu : ∀ z, (1/2:ℝ) ≤ ‖u z‖) (hv : ∀ z, (1/2:ℝ) ≤ ‖v z‖) :
    ‖stripReciprocal u (by norm_num) hu - stripReciprocal v (by norm_num) hv‖ ≤ 4*‖u-v‖ := by
  apply (BoundedContinuousFunction.norm_le (by positivity)).2
  intro z
  have hu₀ : u z ≠ 0 := norm_pos_iff.mp ((by norm_num : (0:ℝ)<1/2).trans_le (hu z))
  have hv₀ : v z ≠ 0 := norm_pos_iff.mp ((by norm_num : (0:ℝ)<1/2).trans_le (hv z))
  have hDen : (1/4:ℝ) ≤ ‖u z*v z‖ := by
    rw [norm_mul]
    simpa only [show (1/2:ℝ)*(1/2)=1/4 by norm_num] using
      mul_le_mul (hu z) (hv z) (by norm_num : (0:ℝ) ≤ 1/2) (norm_nonneg _)
  change ‖(u z)⁻¹-(v z)⁻¹‖ ≤ _
  rw [show (u z)⁻¹-(v z)⁻¹ = (v z-u z)/(u z*v z) by field_simp <;> ring,norm_div,norm_sub_rev]
  refine (div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) hDen).trans ?_
  exact ((div_le_div_of_nonneg_right ((u-v).norm_coe_le_norm z) (by norm_num : (0:ℝ) ≤ 1/4))).trans_eq
    (by ring)

theorem stripReciprocal_tendsto_of_half_lower {s : ℝ}
    (u : ℕ → StripFunction s) (v : StripFunction s)
    (hu : ∀ i z, (1/2:ℝ) ≤ ‖u i z‖) (hv : ∀ z, (1/2:ℝ) ≤ ‖v z‖)
    (h : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun i => stripReciprocal (u i) (by norm_num) (hu i)) atTop
      (𝓝 (stripReciprocal v (by norm_num) hv)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp h (ε/4) (by positivity)] with i hi
  rw [dist_eq_norm] at hi ⊢
  exact (stripReciprocal_diff_le_four (u i) v (hu i) hv).trans_lt (by linarith)

namespace NewtonSampledColumns

variable {s : ℝ}

/-- Coefficient convergence for an actual normal block read. Both
columns and the shifted tangent are supplied as bounded strip
observations, so the inverse phase tangent is controlled uniformly. -/
theorem normal_tendsto (X : ℕ → NewtonSampledColumns s) (Y : NewtonSampledColumns s)
    (hx : ∀ i z, (1/2:ℝ) ≤ ‖(X i).tangent.1.val z‖) (hy : ∀ z, (1/2:ℝ) ≤ ‖Y.tangent.1.val z‖)
    (ht : Tendsto (fun i => CoupledNewtonData.newtonVectorBounded (X i).tangent) atTop
      (𝓝 (CoupledNewtonData.newtonVectorBounded Y.tangent)))
    (hf : Tendsto (fun i => CoupledNewtonData.newtonVectorBounded (X i).fast) atTop
      (𝓝 (CoupledNewtonData.newtonVectorBounded Y.fast)))
    (hg : Tendsto (fun i => CoupledNewtonData.newtonVectorBounded (X i).slow) atTop
      (𝓝 (CoupledNewtonData.newtonVectorBounded Y.slow))) :
    let N i := (X i).normal (hx i)
    let P := Y.normal hy
    Tendsto (fun i => (N i).lam.val) atTop (𝓝 P.lam.val) ∧
    Tendsto (fun i => (N i).b.val) atTop (𝓝 P.b.val) ∧
    Tendsto (fun i => (N i).c.val) atTop (𝓝 P.c.val) ∧
    Tendsto (fun i => (N i).a.val) atTop (𝓝 P.a.val) := by
  let A := ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)
  let Q := ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ)
  let B := (ContinuousLinearMap.fst ℂ ℂ ℂ).comp Q
  let C := (ContinuousLinearMap.snd ℂ ℂ ℂ).comp Q
  have hphase := (A.compLeftContinuousBounded (fourierStrip s)).continuous.continuousAt.tendsto.comp ht
  have ht₁ := (B.compLeftContinuousBounded (fourierStrip s)).continuous.continuousAt.tendsto.comp ht
  have ht₂ := (C.compLeftContinuousBounded (fourierStrip s)).continuous.continuousAt.tendsto.comp ht
  have hf₀ := (A.compLeftContinuousBounded (fourierStrip s)).continuous.continuousAt.tendsto.comp hf
  have hf₁ := (B.compLeftContinuousBounded (fourierStrip s)).continuous.continuousAt.tendsto.comp hf
  have hf₂ := (C.compLeftContinuousBounded (fourierStrip s)).continuous.continuousAt.tendsto.comp hf
  have hg₀ := (A.compLeftContinuousBounded (fourierStrip s)).continuous.continuousAt.tendsto.comp hg
  have hg₁ := (B.compLeftContinuousBounded (fourierStrip s)).continuous.continuousAt.tendsto.comp hg
  have hg₂ := (C.compLeftContinuousBounded (fourierStrip s)).continuous.continuousAt.tendsto.comp hg
  have e (v : NewtonAnalyticVector s) : A.compLeftContinuousBounded (fourierStrip s)
      (CoupledNewtonData.newtonVectorBounded v) = v.1.val := by ext z; rfl
  have e₁ (v : NewtonAnalyticVector s) : B.compLeftContinuousBounded (fourierStrip s)
      (CoupledNewtonData.newtonVectorBounded v) = v.2.1.val := by ext z; rfl
  have e₂ (v : NewtonAnalyticVector s) : C.compLeftContinuousBounded (fourierStrip s)
      (CoupledNewtonData.newtonVectorBounded v) = v.2.2.val := by ext z; rfl
  simp only [Function.comp_def,e,e₁,e₂] at hphase ht₁ ht₂ hf₀ hf₁ hf₂ hg₀ hg₁ hg₂
  have hq : Tendsto (fun i => ((X i).reciprocal (hx i)).val) atTop (𝓝 (Y.reciprocal hy).val) :=
    stripReciprocal_tendsto_of_half_lower (fun i => (X i).tangent.1.val) Y.tangent.1.val hx hy hphase
  exact ⟨hf₁.sub ((hq.mul hf₀).mul ht₁),hg₁.sub ((hq.mul hg₀).mul ht₁),
    hf₂.sub ((hq.mul hf₀).mul ht₂),hg₂.sub ((hq.mul hg₀).mul ht₂)⟩

end NewtonSampledColumns

#print axioms stripReciprocal_diff_le_four
#print axioms NewtonSampledColumns.normal_tendsto

end
end BasinCrisis
