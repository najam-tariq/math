import NT.MathematicalPhysics.Aklt.DensityCoupling
import Mathlib.Probability.Kernel.Composition.MeasureComp

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace AKLT.Coupling

variable {A S X : Type*} [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace X]

/-- A measurable change of the parameter preserves density normalization. -/
def DensityFamily.precompose {ν : Measure S} (f : DensityFamily (Ω:=X) ν)
    {g : A → X} (hg : Measurable g) : DensityFamily (Ω:=A) ν where
  f a := f.f (g a)
  measurable_f := f.measurable_f.comp ((hg.comp measurable_fst).prodMk measurable_snd)
  nonneg_f a := f.nonneg_f (g a)
  integrable_f a := f.integrable_f (g a)
  integral_f a := f.integral_f (g a)

/-- In split coordinates, replacing the second coordinate by its
normalized conditional density leaves the joint density invariant.
The exterior density can vanish; neither it nor the original measure
needs to supply a conditional probability on those null slices. -/
theorem resampling_preserves_density
    (μ : Measure A) (ν : Measure S) [IsProbabilityMeasure ν]
    (τ : Measure X) (e : X ≃ᵐ A × S)
    (he : MeasurePreserving e.symm (μ.prod ν) τ)
    (D : X → ℝ≥0∞) (hD : Measurable D) (W : A → ℝ≥0∞)
    (f : DensityFamily (Ω:=A) ν)
    (hf : ∀ a w, D (e.symm (a,w)) = W a * ENNReal.ofReal (f.f a w))
    (K : Kernel X X)
    (hK : ∀ a w, K (e.symm (a,w)) = Measure.map (fun u => e.symm (a,u))
      (ν.withDensity (fun u => ENNReal.ofReal (f.f a u)))) :
    K ∘ₘ τ.withDensity D = τ.withDensity D := by
  ext t ht
  let g (x : X) := K x t
  let T : X → ℝ≥0∞ := t.indicator 1
  have hg : Measurable g := Kernel.measurable_coe K ht
  have hT : Measurable T := measurable_const.indicator ht
  have hTransport (k : X → ℝ≥0∞) (hk : Measurable k) :
      (∫⁻ x, D x * k x ∂τ) = ∫⁻ a, ∫⁻ w, D (e.symm (a,w)) * k (e.symm (a,w)) ∂ν ∂μ := by
    rw [←he.map_eq,lintegral_map (hD.mul hk) he.measurable]
    exact lintegral_prod _ ((hD.mul hk).comp he.measurable).aemeasurable
  rw [Measure.bind_apply ht K.aemeasurable,lintegral_withDensity_eq_lintegral_mul _ hD hg]
  change (∫⁻ x, D x * g x ∂τ) = _
  calc
    _ = ∫⁻ a, ∫⁻ w, D (e.symm (a,w)) * g (e.symm (a,w)) ∂ν ∂μ := hTransport g hg
    _ = ∫⁻ a, ∫⁻ w, D (e.symm (a,w)) * T (e.symm (a,w)) ∂ν ∂μ := by
      apply lintegral_congr
      intro a
      let sec (w : S) := e.symm (a,w)
      let F (w : S) := ENNReal.ofReal (f.f a w)
      let Q := ν.withDensity F
      have hS : Measurable sec := e.symm.measurable.comp measurable_prodMk_left
      have hF : Measurable F := f.measurable_f.of_uncurry_left.ennreal_ofReal
      have hm : (∫⁻ w, F w ∂ν) = 1 := by
        rw [← ofReal_integral_eq_lintegral_ofReal (f.integrable_f a) (ae_of_all _ (f.nonneg_f a)),
          f.integral_f,ENNReal.ofReal_one]
      have hrow (w : S) : g (sec w) = Q (sec ⁻¹' t) := by
        change K (e.symm (a,w)) t = _
        rw [hK a w,Measure.map_apply hS ht]
      have hsection : Q (sec ⁻¹' t) = ∫⁻ w, F w * T (sec w) ∂ν := by
        let J : S → ℝ≥0∞ := (sec ⁻¹' t).indicator 1
        have hJ : Measurable J := measurable_const.indicator (hS ht)
        calc
          _ = ∫⁻ w, J w ∂Q := (lintegral_indicator_one (hS ht)).symm
          _ = ∫⁻ w, F w * J w ∂ν := lintegral_withDensity_eq_lintegral_mul ν hF hJ
          _ = _ := by
            apply lintegral_congr
            intro w
            by_cases hw : sec w ∈ t
            · have hh : w ∈ sec ⁻¹' t := hw
              simp only [J,T,indicator_of_mem hw,indicator_of_mem hh,Pi.one_apply]
            · have hh : w ∉ sec ⁻¹' t := hw
              simp only [J,T,indicator_of_notMem hw,indicator_of_notMem hh]
      simp_rw [hf,show ∀ w, ENNReal.ofReal (f.f a w) = F w from fun _ => rfl]
      change (∫⁻ w, W a * F w * g (sec w) ∂ν) = ∫⁻ w, W a * F w * T (sec w) ∂ν
      simp_rw [hrow]
      calc
        _ = (W a * Q (sec ⁻¹' t)) * (∫⁻ w, F w ∂ν) := by
          simp_rw [mul_right_comm (W a) _ (Q (sec ⁻¹' t))]
          exact lintegral_const_mul _ hF
        _ = W a * Q (sec ⁻¹' t) := by rw [hm,mul_one]
        _ = _ := by
          rw [hsection]
          simp_rw [mul_assoc]
          exact (lintegral_const_mul _ (hF.mul (hT.comp hS))).symm
    _ = ∫⁻ x, D x * T x ∂τ := (hTransport T hT).symm
    _ = _ := (lintegral_withDensity_eq_lintegral_mul τ hD hT).symm.trans
      (lintegral_indicator_one ht)

#print axioms resampling_preserves_density

end AKLT.Coupling
