import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveSingleOrbitExponent
import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveParameterFubini

namespace AutonomousStrange.BaseProjective

open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section

/-- Positive real twist slices give positive volume in the
literal frequency, anisotropy, and twist box. The measurable
property is asserted on parameters; the particular slices need
not have been selected measurably. -/
theorem realParameterBox_positive_of_real_slices {σ A : ℝ}
    (hA : 1<A) (hα : 0<volume (BaseDiophantine.realGood σ))
    (Good : Set Parameter) (hGood : MeasurableSet Good)
    (hSlice : ∀ α∈BaseDiophantine.realGood σ, ∀ a : Pos, A<a.1 →
      ∃ U : Set ℝ, 0<volume U ∧ U⊆Ioo 0 1 ∧ ∀ τ∈U, (α,a,τ)∈Good) :
    0<volume (realParameterBox σ A ∩ realParameter ⁻¹' Good) := by
  let μ : Measure ℝ := volume
  let S := realParameterBox σ A ∩ realParameter ⁻¹' Good
  have hS : MeasurableSet S :=
    (realParameterBox_measurable σ A).inter (hGood.preimage continuous_realParameter.measurable)
  by_contra! hz
  have hZ : μ.prod (μ.prod μ) S=0 := nonpos_iff_eq_zero.mp hz
  have hOuter := (Measure.measure_prod_null hS).1 hZ
  have haFreq : ∃ᶠ α in ae μ, α∈BaseDiophantine.realGood σ := frequently_ae_iff.2 hα.ne'
  obtain ⟨α,hαIn,hαZero⟩ := (haFreq.and_eventually hOuter).exists
  let R : Set (ℝ×ℝ) := Prod.mk α ⁻¹' S
  have hR : MeasurableSet R := measurable_prodMk_left hS
  have hR0 : μ.prod μ R=0 := hαZero
  have hInner := (Measure.measure_prod_null hR).1 hR0
  have hbFreq : ∃ᶠ b in ae μ, b∈Ioo A (A+1) := by
    apply frequently_ae_iff.2
    change volume (Ioo A (A+1))≠0
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.2 (by linarith)).ne'
  obtain ⟨b,hb,hbZ⟩ := (hbFreq.and_eventually hInner).exists
  let a : Pos := ⟨b,(by norm_num : (0:ℝ)<1).trans (hA.trans hb.1)⟩
  obtain ⟨U,hUpos,hU,hConclusion⟩ := hSlice α hαIn a hb.1
  let T : Set ℝ := Prod.mk b ⁻¹' R
  have hSub : U⊆T := by
    intro τ hτ
    change (α,b,τ)∈S
    refine ⟨⟨hαIn,hb,hU hτ⟩,?_⟩
    change realParameter (α,b,τ)∈Good
    rw [realParameter_eq α b τ (hA.le.trans hb.1.le)]
    exact hConclusion τ hτ
  have h0 : μ T=0 := hbZ
  exact hUpos.ne' (measure_mono_null hSub h0)

/-- Use every sufficiently large original positive anisotropy,
via its positive square root in the multiscale bounds. -/
theorem concrete_positive_exponent_real_slices (σ : ℝ) (hσ : 0<σ) :
    ∃ A : ℝ, 1<A ∧
      ∀ α∈BaseDiophantine.realGood σ, ∀ a : Pos, A<a.1 →
        ∃ U : Set ℝ, MeasurableSet U ∧ 0<volume U ∧ U⊆Ioo 0 1 ∧
          ∀ τ∈U, 0<averagedPlaneExponent (α,a,τ) := by
  obtain ⟨B,hB,h⟩ := concrete_positive_exponent_twists σ hσ 1 1536 (by decide) (by decide)
  have hB₀ : 0≤B := by linarith
  refine ⟨B^2,by nlinarith,?_⟩
  intro α hα a ha
  let b := Real.sqrt a.1
  have hb : B≤b := (Real.le_sqrt hB₀ a.2.le).2 ha.le
  obtain ⟨hb₀,T,hMeas,hVol,hWin,hPos⟩ := h b hb α hα.2
  have hAnis : scaleAnisotropy b hb₀=a := Subtype.ext (Real.sq_sqrt a.2.le)
  refine ⟨T,hMeas,hVol,?_,?_⟩
  · intro τ hτ
    have hh : τ∈Icc (1/8:ℝ) (3/8) := hWin hτ
    exact ⟨by linarith only [hh.1],by linarith only [hh.2]⟩
  · intro τ hτ
    rw [←hAnis]
    exact (hPos τ hτ).1.trans_le (hPos τ hτ).2

/-- The actual projective cocycle has positive averaged top
exponent on a Borel set of positive three-dimensional Lebesgue
measure in the original parameters. -/
theorem concrete_positive_exponent_parameter_region :
    ∃ σ A : ℝ, 0<σ ∧ 1<A ∧
      let U := realParameterBox σ A ∩ realParameter ⁻¹' {p | 0<averagedPlaneExponent p}
      MeasurableSet U ∧ 0<volume U := by
  obtain ⟨σ,hσ,_,hFreq,_⟩ := BaseDiophantine.exists_large_good_real
  obtain ⟨A,hA,hSlice⟩ := concrete_positive_exponent_real_slices σ hσ
  have hMeas := (realParameterBox_measurable σ A).inter
    (measurableSet_positivePlaneExponent.preimage continuous_realParameter.measurable)
  refine ⟨σ,A,hσ,hA,hMeas,?_⟩
  apply realParameterBox_positive_of_real_slices hA ((by norm_num : (0:ℝ≥0∞)<1/2).trans hFreq)
    _ measurableSet_positivePlaneExponent
  intro α hα a ha
  obtain ⟨U,_,hU,hSub,hPos⟩ := hSlice α hα a ha
  exact ⟨U,hU,hSub,hPos⟩

#print axioms realParameterBox_positive_of_real_slices
#print axioms concrete_positive_exponent_real_slices
#print axioms concrete_positive_exponent_parameter_region

end
end AutonomousStrange.BaseProjective
