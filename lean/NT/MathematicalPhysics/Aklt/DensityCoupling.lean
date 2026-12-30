import NT.MathematicalPhysics.Aklt.Influence
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Kernel.Composition.Prod

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace AKLT.Coupling

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]

/-- A jointly measurable family of real probability densities
against a fixed reference probability. -/
structure DensityFamily (μ : Measure S) where
  f : Ω → S → ℝ
  measurable_f : Measurable (Function.uncurry f)
  nonneg_f : ∀ a s, 0≤f a s
  integrable_f : ∀ a, Integrable (f a) μ
  integral_f : ∀ a, ∫ s, f a s ∂μ=1

variable (μ : Measure S) [hμ : IsProbabilityMeasure μ]

noncomputable def realDensityKernel (f : Ω → S → ℝ) : Kernel Ω S :=
  (Kernel.const Ω μ).withDensity (fun a s => ENNReal.ofReal (f a s))

instance (f : Ω → S → ℝ) : IsSFiniteKernel (realDensityKernel μ f) :=
  Kernel.IsSFiniteKernel.withDensity _ (fun _ _ => ENNReal.ofReal_ne_top)

theorem realDensityKernel_apply (f : Ω → S → ℝ)
    (hf : Measurable (Function.uncurry f)) (a : Ω) :
    realDensityKernel μ f a = μ.withDensity (fun s => ENNReal.ofReal (f a s)) := by
  rw [realDensityKernel,Kernel.withDensity_apply _ hf.ennreal_ofReal,Kernel.const_apply]

theorem realDensityKernel_mass (f : Ω → S → ℝ) (hf : Measurable (Function.uncurry f))
    (a : Ω) (hi : Integrable (f a) μ) (hn : ∀ s, 0≤f a s) :
    realDensityKernel μ f a univ = ENNReal.ofReal (∫ s, f a s ∂μ) := by
  rw [realDensityKernel_apply μ f hf,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn)]

theorem densityFamily_markov (f : DensityFamily (Ω:=Ω) μ) :
    IsMarkovKernel (realDensityKernel μ f.f) := by
  constructor
  intro a
  constructor
  rw [realDensityKernel_mass μ f.f f.measurable_f a (f.integrable_f a) (f.nonneg_f a),
    f.integral_f,ENNReal.ofReal_one]

variable {μ}
omit [IsProbabilityMeasure μ]

def shared (f g : DensityFamily (Ω:=Ω) μ) (a : Ω) (s : S) : ℝ := min (f.f a s) (g.f a s)

def residual (f g : DensityFamily (Ω:=Ω) μ) (a : Ω) (s : S) : ℝ := f.f a s-shared f g a s

theorem shared_measurable (f g : DensityFamily (Ω:=Ω) μ) :
    Measurable (Function.uncurry (shared f g)) := f.measurable_f.min g.measurable_f

theorem residual_measurable (f g : DensityFamily (Ω:=Ω) μ) :
    Measurable (Function.uncurry (residual f g)) := f.measurable_f.sub (shared_measurable f g)

theorem shared_nonneg (f g : DensityFamily (Ω:=Ω) μ) (a : Ω) (s : S) :
    0 ≤ shared f g a s := le_min (f.nonneg_f a s) (g.nonneg_f a s)

theorem residual_nonneg (f g : DensityFamily (Ω:=Ω) μ) (a : Ω) (s : S) :
    0 ≤ residual f g a s := sub_nonneg.mpr (min_le_left _ _)

theorem shared_integrable (f g : DensityFamily (Ω:=Ω) μ) (a : Ω) :
    Integrable (shared f g a) μ :=
  (f.integrable_f a).mono_nonneg ((shared_measurable f g).of_uncurry_left.aestronglyMeasurable)
    (ae_of_all _ (shared_nonneg f g a)) (ae_of_all _ (fun _ => min_le_left _ _))

theorem residual_integrable (f g : DensityFamily (Ω:=Ω) μ) (a : Ω) :
    Integrable (residual f g a) μ := (f.integrable_f a).sub (shared_integrable f g a)

theorem shared_comm (f g : DensityFamily (Ω:=Ω) μ) : shared f g=shared g f := by
  funext a s
  exact min_comm _ _

theorem residual_integral_eq (f g : DensityFamily (Ω:=Ω) μ) (a : Ω) :
    (∫ s, residual f g a s ∂μ) = ∫ s, residual g f a s ∂μ := by
  unfold residual
  rw [integral_sub (f.integrable_f a) (shared_integrable f g a),
    integral_sub (g.integrable_f a) (shared_integrable g f a),
    f.integral_f,g.integral_f,shared_comm f g]

theorem residual_integral_eq_variation (f g : DensityFamily (Ω:=Ω) μ) (a : Ω) :
    (∫ s, residual f g a s ∂μ) = normalizedVariation μ (f.f a) (g.f a) := by
  unfold normalizedVariation
  rw [f.integral_f,g.integral_f]
  simp only [div_one]
  have he (s : S) : |f.f a s-g.f a s| = residual f g a s+residual g f a s := by
    unfold residual shared
    rcases le_total (f.f a s) (g.f a s) with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h),min_eq_left h,min_eq_right h]
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h),min_eq_right h,min_eq_left h]
      ring
  simp_rw [he]
  rw [integral_add (residual_integrable f g a) (residual_integrable g f a),
    ←residual_integral_eq f g a]
  ring

variable (μ)
include hμ

omit [MeasurableSpace Ω] hμ in
private theorem measurable_diagonal : Measurable (fun s : S => (s,s)) :=
  measurable_id.prodMk measurable_id

theorem shared_residual_sum (f g : DensityFamily (Ω:=Ω) μ) (a : Ω) :
    realDensityKernel μ (shared f g) a + realDensityKernel μ (residual f g) a =
      realDensityKernel μ f.f a := by
  rw [realDensityKernel_apply μ _ (shared_measurable f g),
    realDensityKernel_apply μ _ (residual_measurable f g),
    realDensityKernel_apply μ _ f.measurable_f]
  rw [←withDensity_add_right _ ((residual_measurable f g).of_uncurry_left).ennreal_ofReal]
  congr 1
  funext s
  change ENNReal.ofReal (shared f g a s)+ENNReal.ofReal (residual f g a s) =
    ENNReal.ofReal (f.f a s)
  rw [←ENNReal.ofReal_add (shared_nonneg f g a s) (residual_nonneg f g a s)]
  congr 1
  unfold residual
  ring

noncomputable def residualMass (f g : DensityFamily (Ω:=Ω) μ) (a : Ω) : ℝ≥0∞ :=
  realDensityKernel μ (residual f g) a univ

theorem residualMass_eq (f g : DensityFamily (Ω:=Ω) μ) (a : Ω) :
    residualMass μ f g a = ENNReal.ofReal (normalizedVariation μ (f.f a) (g.f a)) := by
  rw [residualMass,realDensityKernel_mass μ _ (residual_measurable f g) a
    (residual_integrable f g a) (residual_nonneg f g a),residual_integral_eq_variation]

theorem residualMass_symm (f g : DensityFamily (Ω:=Ω) μ) (a : Ω) :
    residualMass μ f g a = residualMass μ g f a := by
  simp only [residualMass,realDensityKernel_mass μ _ (residual_measurable _ _) a
    (residual_integrable _ _ a) (residual_nonneg _ _ a)]
  rw [residual_integral_eq f g a]

theorem residualMass_finite (f g : DensityFamily (Ω:=Ω) μ) (a : Ω) :
    residualMass μ f g a ≠ ∞ := by rw [residualMass_eq]; exact ENNReal.ofReal_ne_top

noncomputable def inverseResidualMass (f g : DensityFamily (Ω:=Ω) μ) (a : Ω) : ℝ≥0∞ :=
  if residualMass μ f g a=0 then 0 else (residualMass μ f g a)⁻¹

theorem inverseResidualMass_measurable (f g : DensityFamily (Ω:=Ω) μ) :
    Measurable (inverseResidualMass μ f g) := by
  have h : Measurable (residualMass μ f g) := Kernel.measurable_coe _ MeasurableSet.univ
  exact Measurable.ite (measurableSet_eq_fun h measurable_const) measurable_const h.inv

/-- A measurable common-part coupling, with the two residuals
independent conditional on using the residual component. The zero
residual case contributes the zero measure, not a division by zero. -/
noncomputable def commonPartCoupling (f g : DensityFamily (Ω:=Ω) μ) : Kernel Ω (S×S) :=
  (realDensityKernel μ (shared f g)).map (fun s => (s,s)) +
    ((realDensityKernel μ (residual f g)) ×ₖ (realDensityKernel μ (residual g f))).withDensity
      (fun a _ => inverseResidualMass μ f g a)

theorem commonPartCoupling_apply (f g : DensityFamily (Ω:=Ω) μ) (a : Ω) :
    commonPartCoupling μ f g a =
      Measure.map (fun s => (s,s)) (realDensityKernel μ (shared f g) a) +
      inverseResidualMass μ f g a •
        ((realDensityKernel μ (residual f g) a).prod (realDensityKernel μ (residual g f) a)) := by
  have h : Measurable (Function.uncurry (fun a (_ : S×S) => inverseResidualMass μ f g a)) :=
    (inverseResidualMass_measurable μ f g).comp measurable_fst
  simp only [commonPartCoupling,Kernel.coe_add,Pi.add_apply,
    Kernel.map_apply _ (measurable_diagonal (S:=S)),Kernel.withDensity_apply _ h,
    Kernel.prod_apply,withDensity_const]

private theorem inverseResidual_mul (f g : DensityFamily (Ω:=Ω) μ) (a : Ω) :
    inverseResidualMass μ f g a*residualMass μ f g a =
      if residualMass μ f g a=0 then 0 else 1 := by
  by_cases h : residualMass μ f g a=0
  · simp [h]
  · simp only [inverseResidualMass,h,if_false]
    exact ENNReal.inv_mul_cancel h (residualMass_finite μ f g a)

private theorem zero_residual_of_mass_zero (f g : DensityFamily (Ω:=Ω) μ) (a : Ω)
    (h : residualMass μ f g a=0) : realDensityKernel μ (residual f g) a=0 :=
  Measure.measure_univ_eq_zero.mp h

theorem commonPartCoupling_fst (f g : DensityFamily (Ω:=Ω) μ) (a : Ω) :
    Measure.map Prod.fst (commonPartCoupling μ f g a)=realDensityKernel μ f.f a := by
  rw [commonPartCoupling_apply,Measure.map_add _ _ measurable_fst,Measure.map_smul _ _,
    Measure.map_fst_prod,Measure.map_map measurable_fst (measurable_diagonal (S:=S))]
  change Measure.map id (realDensityKernel μ (shared f g) a) +
    inverseResidualMass μ f g a • residualMass μ g f a • realDensityKernel μ (residual f g) a = _
  rw [Measure.map_id,←residualMass_symm μ f g a,smul_smul]
  change realDensityKernel μ (shared f g) a +
    (inverseResidualMass μ f g a*residualMass μ f g a) • realDensityKernel μ (residual f g) a = _
  rw [inverseResidual_mul]
  by_cases h : residualMass μ f g a=0
  · rw [if_pos h,zero_smul,add_zero,←shared_residual_sum μ f g a,zero_residual_of_mass_zero μ f g a h,add_zero]
  · rw [if_neg h,one_smul,shared_residual_sum]

theorem commonPartCoupling_snd (f g : DensityFamily (Ω:=Ω) μ) (a : Ω) :
    Measure.map Prod.snd (commonPartCoupling μ f g a)=realDensityKernel μ g.f a := by
  rw [commonPartCoupling_apply,Measure.map_add _ _ measurable_snd,Measure.map_smul _ _,
    Measure.map_snd_prod,Measure.map_map measurable_snd (measurable_diagonal (S:=S))]
  change Measure.map id (realDensityKernel μ (shared f g) a) +
    inverseResidualMass μ f g a • residualMass μ f g a • realDensityKernel μ (residual g f) a = _
  rw [Measure.map_id,smul_smul]
  change realDensityKernel μ (shared f g) a +
    (inverseResidualMass μ f g a*residualMass μ f g a) • realDensityKernel μ (residual g f) a = _
  rw [inverseResidual_mul,shared_comm f g]
  by_cases h : residualMass μ f g a=0
  · have h' : residualMass μ g f a=0 := (residualMass_symm μ f g a).symm.trans h
    rw [if_pos h,zero_smul,add_zero,←shared_residual_sum μ g f a,zero_residual_of_mass_zero μ g f a h',add_zero]
  · rw [if_neg h,one_smul,shared_residual_sum]

theorem commonPartCoupling_markov (f g : DensityFamily (Ω:=Ω) μ) :
    IsMarkovKernel (commonPartCoupling μ f g) := by
  constructor
  intro a
  constructor
  have h := congrArg (fun m : Measure S => m univ) (commonPartCoupling_fst μ f g a)
  dsimp only at h
  rwa [Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ,
    realDensityKernel_mass μ f.f f.measurable_f a (f.integrable_f a) (f.nonneg_f a),
    f.integral_f,ENNReal.ofReal_one] at h

/-- The two outputs disagree with probability at most their total
variation distance. The common component contributes no mass. -/
theorem commonPartCoupling_disagree [MeasurableEq S]
    (f g : DensityFamily (Ω:=Ω) μ) (a : Ω) :
    commonPartCoupling μ f g a {p | p.1≠p.2} ≤ ENNReal.ofReal
      (normalizedVariation μ (f.f a) (g.f a)) := by
  let D : Set (S×S) := {p | p.1≠p.2}
  have hD : MeasurableSet D := (measurableSet_eq_fun measurable_fst measurable_snd).compl
  have hpre : (fun s : S => (s,s)) ⁻¹' D = ∅ := by ext x; simp [D]
  change commonPartCoupling μ f g a D ≤ _
  rw [commonPartCoupling_apply,Measure.add_apply,
    Measure.map_apply (measurable_diagonal (S:=S)) hD,hpre,measure_empty,zero_add,
    Measure.smul_apply,smul_eq_mul,←residualMass_eq]
  apply le_trans (mul_le_mul_right (measure_mono (subset_univ D)) _)
  rw [← Set.univ_prod_univ,Measure.prod_prod]
  change inverseResidualMass μ f g a*(residualMass μ f g a*residualMass μ g f a) ≤ _
  rw [← residualMass_symm μ f g a,←mul_assoc,inverseResidual_mul]
  by_cases h : residualMass μ f g a=0
  · simp [h]
  · simp [h]

#print axioms residual_integral_eq_variation
#print axioms commonPartCoupling_fst
#print axioms commonPartCoupling_snd
#print axioms commonPartCoupling_markov
#print axioms commonPartCoupling_disagree

end AKLT.Coupling
