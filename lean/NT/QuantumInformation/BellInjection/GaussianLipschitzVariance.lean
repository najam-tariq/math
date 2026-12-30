import NT.QuantumInformation.BellInjection.GaussianRotationFTC

open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical NNReal ENNReal
namespace FastScramblers
noncomputable section

lemma sq_integral_le_mass_mul_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (hμ : 0<μ.real Set.univ)
    {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    (∫ x,f x ∂μ)^2 ≤ μ.real Set.univ*(∫ x,f x^2 ∂μ) := by
  let a := ∫ x,f x ∂μ
  let c := a/(μ.real Set.univ)
  let m := μ.real Set.univ
  have h₁ := hf.integrable (by norm_num)
  have h₂ := hf.integrable_sq
  have hi : (∫ x,(2*c)*f x ∂μ) ≤ (∫ x,f x^2+c^2 ∂μ) :=
    integral_mono (h₁.const_mul _) (h₂.add (integrable_const _))
      (fun x => by nlinarith only [sq_nonneg (f x-c)])
  have hl : (∫ x,(2*c)*f x ∂μ) = (2*c)*a := integral_const_mul (2*c) f
  have hr : (∫ x,f x^2+c^2 ∂μ) = (∫ x,f x^2 ∂μ)+m*c^2 :=
    (integral_add h₂ (integrable_const _)).trans (by simp [m,smul_eq_mul])
  rw [hl,hr] at hi
  have he : 2*c*a-m*c^2=a^2/m := by
    have hn : m≠0 := hμ.ne'
    dsimp only [c]
    change 2*(a/m)*a-m*(a/m)^2=a^2/m
    field_simp
    <;> ring
  apply (div_le_iff₀ hμ).mp
    (show a^2/m ≤ ∫ x,f x^2 ∂μ by rw [← he]; linarith only [hi]) |>.trans_eq
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

lemma measurable_uncurry_right_section {P : Type*} [MeasurableSpace P] {G : P → ℝ → ℝ}
    (hG : Measurable (Function.uncurry G)) (p : P) : Measurable (G p) := by
  have hp : Measurable (fun t : ℝ => (p,t)) := measurable_const.prodMk measurable_id
  exact hG.comp hp

set_option maxHeartbeats 1600000 in
/-- A dimension-free Gaussian variance bound by rotation interpolation.
The constant is π²/8; the estimate applies to nonsmooth Lipschitz
observables, using the almost-everywhere path identity. -/
theorem stdGaussian_variance_le_of_lipschitz {f : E → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (hf₂ : MemLp f 2 (stdGaussian E)) :
    variance f (stdGaussian E) ≤ (Real.pi/2)^2/2*(L:ℝ)^2 := by
  let μ := stdGaussian E
  let P := μ.prod μ
  let T : ℝ := Real.pi/2
  let ν := (volume : Measure ℝ).restrict (Ioc 0 T)
  let G (p : E×E) (t : ℝ) := fderiv ℝ f (gaussianRotatePair t p).1 (gaussianRotatePair t p).2
  let F (p : E×E) (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((G p t)^2)
  have hT : 0<T := by unfold T; positivity
  have hν : ν Set.univ=ENNReal.ofReal T := by
    simp [ν,Measure.restrict_apply,Real.volume_Ioc]
  letI : IsFiniteMeasure ν := ⟨by rw [hν]; exact ENNReal.ofReal_lt_top⟩
  have hm : ν.real Set.univ=T := by
    rw [Measure.real,hν,ENNReal.toReal_ofReal hT.le]
  have hrot : Measurable (fun z : (E×E)×ℝ => gaussianRotatePair z.2 z.1) := by
    unfold gaussianRotatePair
    fun_prop
  have hD : Measurable (fderiv ℝ f) := measurable_fderiv ℝ f
  have hEval : Continuous (fun z : (StrongDual ℝ E)×E => z.1 z.2) := by fun_prop
  have hG : Measurable (Function.uncurry G) :=
    hEval.measurable.comp ((hD.comp (measurable_fst.comp hrot)).prodMk (measurable_snd.comp hrot))
  have hF : Measurable (Function.uncurry F) := (hG.pow_const _).ennreal_ofReal
  have hEn : (∫⁻ p,∫⁻ t,F p t ∂ν ∂P) ≤ ENNReal.ofReal T*(L:ℝ≥0∞)^2 := by
    rw [lintegral_lintegral_swap hF.aemeasurable]
    calc
      _ ≤ ∫⁻ t,(L:ℝ≥0∞)^2 ∂ν :=
        lintegral_mono fun t => gaussianRotation_lipschitz_energy_le hf t
      _ = _ := by rw [lintegral_const,hν,mul_comm]
  have hfinite : ∀ᵐ p ∂P,(∫⁻ t,F p t ∂ν)<∞ :=
    ae_lt_top hF.lintegral_prod_right'
      (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)) hEn)
  have hpath := gaussian_arc_gradient_integral hf
  have hpt : ∀ᵐ p : E×E ∂P,
      ENNReal.ofReal ((f p.2-f p.1)^2) ≤
        ENNReal.ofReal T*(∫⁻ t,F p t ∂ν) := by
    filter_upwards [hfinite,hpath] with p hp hpath'
    have hfm : Measurable (G p) := measurable_uncurry_right_section (G := G) hG p
    have hi : Integrable (fun t => (G p t)^2) ν := by
      constructor
      · exact (hfm.pow_const _).aestronglyMeasurable
      · rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
        exact hp
    have hLp : MemLp (G p) 2 ν := (memLp_two_iff_integrable_sq hfm.aestronglyMeasurable).mpr hi
    have hcs := sq_integral_le_mass_mul_integral_sq ν (by rwa [hm]) hLp
    rw [hm] at hcs
    change (∫ t in (0:ℝ)..T,G p t) = f p.2-f p.1 at hpath'
    rw [intervalIntegral.integral_of_le hT.le] at hpath'
    change (∫ t,G p t ∂ν) = _ at hpath'
    rw [hpath'] at hcs
    calc
      _ ≤ ENNReal.ofReal (T*(∫ t,(G p t)^2 ∂ν)) := ENNReal.ofReal_le_ofReal hcs
      _ = _ := by rw [ENNReal.ofReal_mul hT.le,ofReal_integral_eq_lintegral_ofReal hi
        (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
  have hub : (∫⁻ p : E×E,ENNReal.ofReal ((f p.2-f p.1)^2) ∂P) ≤
      ENNReal.ofReal (T^2*(L:ℝ)^2) := by
    calc
      _ ≤ ∫⁻ p,ENNReal.ofReal T*(∫⁻ t,F p t ∂ν) ∂P := lintegral_mono_ae hpt
      _ = ENNReal.ofReal T*(∫⁻ p,∫⁻ t,F p t ∂ν ∂P) :=
        lintegral_const_mul _ hF.lintegral_prod_right'
      _ ≤ ENNReal.ofReal T*(ENNReal.ofReal T*(L:ℝ≥0∞)^2) := by gcongr
      _ = _ := by rw [ENNReal.ofReal_mul (sq_nonneg T),ENNReal.ofReal_pow hT.le,← mul_assoc,← pow_two,
        ENNReal.ofReal_pow L.coe_nonneg,ENNReal.ofReal_coe_nnreal]
  have h₁ : MemLp (fun p : E×E => f p.1) 2 P :=
    hf₂.comp_measurePreserving (measurePreserving_fst (μ := μ) (ν := μ))
  have h₂ : MemLp (fun p : E×E => f p.2) 2 P :=
    hf₂.comp_measurePreserving (measurePreserving_snd (μ := μ) (ν := μ))
  have hd : Integrable (fun p : E×E => (f p.2-f p.1)^2) P := (h₂.sub h₁).integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal hd (Filter.Eventually.of_forall fun _ => sq_nonneg _)] at hub
  have hbound := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hub
  have heq : (∫ p : E×E,(f p.2-f p.1)^2 ∂P)=2*variance f μ := by
    calc
      _ = ∫ p : E×E,(f p.1-f p.2)^2 ∂P :=
        integral_congr_ae (Filter.Eventually.of_forall fun p => by ring)
      _ = _ := iid_integral_sq_sub_eq_twice_variance μ hf₂
  rw [heq] at hbound
  change variance f μ ≤ T^2/2*(L:ℝ)^2
  linarith only [hbound]

#print axioms stdGaussian_variance_le_of_lipschitz

end
end FastScramblers
