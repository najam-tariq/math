import Mathlib

namespace AutonomousStrange

open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal Filter

def clockInterval : Set ℝ := Icc 0 1

theorem clockInterval_volume : volume clockInterval=1 := by
  simp [clockInterval,Real.volume_Icc]

/-- Equality in the average norm of a continuous unit-modulus
function on the unit interval forces a constant phase. -/
theorem strict_average_of_nonconstant_unit {f : ℝ→ℂ} (hf : Continuous f)
    (hu : ∀ x∈clockInterval, ‖f x‖=1)
    (hn : ∃ x∈clockInterval, ∃ y∈clockInterval, f x≠f y) :
    ‖∫ x in clockInterval, f x‖<1 := by
  let a := ∫ x in clockInterval, f x
  have hvol : volume.real clockInterval=1 := by
    rw [measureReal_def,clockInterval_volume,ENNReal.toReal_one]
  have hfinite : volume clockInterval < ∞ := by rw [clockInterval_volume]; exact ENNReal.one_lt_top
  have hle : ‖a‖≤1 := by
    simpa [a,hvol] using norm_setIntegral_le_of_norm_le_const hfinite
      (fun x hx => le_of_eq (hu x hx))
  by_contra! hge
  have ha : ‖a‖=1 := le_antisymm hle hge
  let g := fun x => ‖f x-a‖^2
  let r := fun x => ⟪a, f x⟫
  have hcp : IsCompact clockInterval := isCompact_Icc
  have hmeas : MeasurableSet clockInterval := isClosed_Icc.measurableSet
  have hint : IntegrableOn f clockInterval := hf.continuousOn.integrableOn_compact hcp
  have hgr : Continuous g := (hf.sub continuous_const).norm.pow 2
  have hr : Continuous r := continuous_const.inner hf
  have hEq (x : ℝ) (hx : x∈clockInterval) : g x=2-2*r x := by
    change ‖f x-a‖^2=2-2*⟪a, f x⟫
    rw [norm_sub_sq_real,hu x hx,ha,real_inner_comm]
    ring
  have hinner : (∫ x in clockInterval, r x)=1 := by
    unfold r
    rw [integral_inner (𝕜:=ℝ) hint a,show (∫ x in clockInterval,f x)=a from rfl,
       real_inner_self_eq_norm_sq,ha,one_pow]
  have hzero : (∫ x in clockInterval, g x)=0 := by
    have hrInt : IntegrableOn r clockInterval := hr.continuousOn.integrableOn_compact hcp
    have hcInt : IntegrableOn (fun _ : ℝ => (2:ℝ)) clockInterval volume :=
      integrableOn_const hfinite.ne
    calc
      _ = ∫ x in clockInterval, (2:ℝ)-2*r x :=
        setIntegral_congr_fun (μ:=volume) hmeas hEq
      _ = _ := by
        rw [integral_sub hcInt (hrInt.const_mul 2)]
        rw [setIntegral_const,hvol,one_smul]
        have hmul : (∫ x in clockInterval, 2*r x)=2*(∫ x in clockInterval,r x) :=
          integral_const_mul (μ:=volume.restrict clockInterval) (2:ℝ) r
        rw [hmul,hinner]
        norm_num
  have hgAe := (setIntegral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall (fun x => sq_nonneg ‖f x-a‖)) (hgr.continuousOn.integrableOn_compact hcp)).mp hzero
  have hconst : f =ᵐ[volume.restrict clockInterval] fun _ => a := by
    filter_upwards [hgAe] with x hx
    have hz : ‖f x-a‖=0 := sq_eq_zero_iff.mp hx
    exact sub_eq_zero.mp (norm_eq_zero.mp hz)
  have he : EqOn f (fun _ => a) clockInterval :=
    Measure.eqOn_Icc_of_ae_eq volume (by norm_num : (0:ℝ)≠1) hconst hf.continuousOn continuousOn_const
  obtain ⟨x,hx,y,hy,hxy⟩ := hn
  exact hxy ((he hx).trans (he hy).symm)

noncomputable def cosineClockProfile (A x : ℝ) : ℂ :=
  Complex.exp (Complex.ofReal (A*Real.cos (2*Real.pi*x))*Complex.I)

/-- The exact cosine profile used in the roof obstruction has
mean modulus strictly below 1 at every nonzero frequency. -/
theorem cosineClockProfile_strict_average {A : ℝ} (hA : A≠0) :
    ‖∫ x in clockInterval, cosineClockProfile A x‖<1 := by
  have hc : Continuous (cosineClockProfile A) := by unfold cosineClockProfile; fun_prop
  apply strict_average_of_nonconstant_unit hc
  · intro x hx
    exact Complex.norm_exp_ofReal_mul_I _
  let b := (2*(1+|A|))⁻¹
  have hb : 0<b := by dsimp [b]; positivity
  have hB : b≤1 := by
    unfold b
    rw [inv_le_one_iff₀]
    exact Or.inr (by linarith only [abs_nonneg A])
  let x₀ : ℝ := 1/4
  let x₁ := Real.arccos b/(2*Real.pi)
  have hx₀ : x₀∈clockInterval := by norm_num [x₀,clockInterval]
  have hx₁ : x₁∈clockInterval := by
    unfold clockInterval x₁
    have hp : 0 < 2*Real.pi := by positivity
    exact ⟨div_nonneg (Real.arccos_nonneg _) hp.le,
      (div_le_one hp).mpr (by linarith [Real.arccos_le_pi b,Real.pi_pos])⟩
  have hcos₀ : Real.cos (2*Real.pi*x₀)=0 := by
    rw [show 2*Real.pi*x₀=Real.pi/2 by unfold x₀; ring,Real.cos_pi_div_two]
  have ha₀ : cosineClockProfile A x₀=1 := by
    rw [cosineClockProfile,hcos₀,mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero]
  have hcos₁ : Real.cos (2*Real.pi*x₁)=b := by
    have hp : 2*Real.pi≠0 := by positivity
    unfold x₁
    rw [mul_div_cancel₀ _ hp,Real.cos_arccos (by linarith only [hb]) hB]
  have hbSmall : |A*b|<1 := by
    rw [abs_mul,abs_of_pos hb]
    change |A| * (2*(1+|A|))⁻¹ < 1
    rw [← div_eq_mul_inv,div_lt_one (by positivity)]
    linarith only [abs_nonneg A]
  have hab : A*b≠0 := mul_ne_zero hA hb.ne'
  have hsin : Real.sin (A*b)≠0 := by
    have hlim : -Real.pi<A*b ∧ A*b<Real.pi := by
      have h := abs_lt.mp hbSmall
      constructor <;> linarith only [h.1,h.2,Real.pi_gt_three]
    obtain hn|hp := lt_or_gt_of_ne hab
    · exact (Real.sin_neg_of_neg_of_neg_pi_lt hn hlim.1).ne
    · exact (Real.sin_pos_of_pos_of_lt_pi hp hlim.2).ne'
  refine ⟨x₀,hx₀,x₁,hx₁,?_⟩
  intro he
  rw [ha₀,cosineClockProfile,hcos₁] at he
  have him := congrArg Complex.im he
  apply hsin
  simpa only [Complex.exp_ofReal_mul_I_im, Complex.one_im] using him.symm

#print axioms cosineClockProfile_strict_average

end AutonomousStrange
