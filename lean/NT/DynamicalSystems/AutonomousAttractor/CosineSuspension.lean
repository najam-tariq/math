import NT.DynamicalSystems.AutonomousAttractor.RoofFlowMeasure
import NT.DynamicalSystems.AutonomousAttractor.ClockRoofRegularity

namespace AutonomousStrange

open MeasureTheory Equiv Set Filter Function
open scoped Topology ENNReal BigOperators
noncomputable section

/-- An integer cosine has zero integral over the unit interval. -/
theorem integral_clock_cosine_mode {n : ℕ} (hn : 0<n) :
    (∫ x in (0:ℝ)..1, Real.cos (2*Real.pi*((n:ℝ)*x))) =0 := by
  let a := 2*Real.pi*(n:ℝ)
  have ha : 0<a := by
    have h : (0:ℝ)<n := by exact_mod_cast hn
    unfold a
    positivity
  have hsin : Real.sin a=0 := by
    simpa [a,mul_comm] using Real.sin_nat_mul_two_pi_sub 0 n
  simp_rw [← mul_assoc]
  change (∫ x in (0:ℝ)..1, Real.cos (a*x))=0
  rw [intervalIntegral.integral_comp_mul_left _ ha.ne',mul_zero,mul_one,integral_cos,
    hsin,Real.sin_zero,sub_zero,smul_zero]

theorem cosineRoof_mean_one {q : ℕ→ℕ} (hq : StrictMono q) (hpos : ∀ i, 0<q i) (c : ℝ) :
    (∫ x : UnitAddCircle, circleRoof q c x) =1 := by
  rw [← UnitAddCircle.intervalIntegral_preimage 0]
  simp only [zero_add,circleRoof_coe,intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  let ρ := (volume : Measure ℝ).restrict (Ioc 0 1)
  have hρ : ρ.real univ=1 := by
    rw [measureReal_def,Measure.restrict_apply_univ,Real.volume_Ioc]
    norm_num
  let F (i : ℕ) (x : ℝ) := clockWeight q i*Real.cos (2*Real.pi*((q i:ℝ)*x))
  have hF (i : ℕ) : Continuous (F i) := by unfold F; fun_prop
  have hI (i : ℕ) : Integrable (F i) ρ :=
    ((hF i).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hNorm (i : ℕ) : (∫ x, ‖F i x‖ ∂ρ)≤clockWeight q i := by
    have h := integral_mono_of_nonneg (ae_of_all _ fun x => norm_nonneg (F i x))
        (integrable_const (clockWeight q i) : Integrable (fun _ : ℝ => clockWeight q i) ρ)
        (ae_of_all _ fun x => by
          simp only [F,Real.norm_eq_abs,abs_mul,abs_of_pos (weight_pos q i)]
          exact mul_le_of_le_one_right (weight_pos q i).le (Real.abs_cos_le_one _))
    rwa [integral_const,hρ,one_smul] at h
  have hs : Summable (fun i => ∫ x, ‖F i x‖ ∂ρ) :=
    Summable.of_nonneg_of_le (fun i => integral_nonneg fun x => norm_nonneg _) hNorm
      (weight_summable hq)
  have hZ (i : ℕ) : (∫ x, F i x ∂ρ)=0 := by
    rw [show F i = (fun x => clockWeight q i*Real.cos (2*Real.pi*((q i:ℝ)*x))) from rfl,
      integral_const_mul]
    change clockWeight q i * (∫ x in Set.Ioc 0 1, Real.cos (2*Real.pi*((q i:ℝ)*x)))=0
    rw [← intervalIntegral.integral_of_le zero_le_one,integral_clock_cosine_mode (hpos i),mul_zero]
  have hsum : (∫ x, ∑' i, F i x ∂ρ)=0 := by
    rw [← integral_tsum_of_summable_integral_norm hI hs]
    simp only [hZ,tsum_zero]
  have hCont : Continuous (fun x => ∑' i, F i x) := by
    have h := (continuous_cosineRoof hq 1).sub (continuous_const (y := (1:ℝ)))
    simpa [cosineRoof,F] using h
  have hT : Integrable (fun x => ∑' i, F i x) ρ :=
    (hCont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  change (∫ x, (1:ℝ)+c*(∑' i, F i x) ∂ρ)=1
  rw [integral_add (integrable_const 1) (hT.const_mul c),integral_const,hρ,one_smul,
    integral_const_mul,hsum,mul_zero,add_zero]

/-- Sufficiently small nonzero coefficients are allowed by the lower bound
in the suspension construction. -/
theorem circleRoof_bounded_positive {q : ℕ→ℕ} (hq : StrictMono q) :
    ∃ c₀>0, ∀ c, |c|≤c₀ → ∀ φ : UnitAddCircle, circleRoof q c φ ∈ Icc (1/2) (3/2) := by
  rcases cosineRoof_bounded_positive hq with ⟨c₀,hc₀,h⟩
  refine ⟨c₀,hc₀,?_⟩
  intro c hc φ
  induction φ using QuotientAddGroup.induction_on with
  | H x => simpa only [circleRoof_coe] using h c hc x

namespace ClockDenominators

/-- The concrete measurable special flow of the cosine roof on the
two-circle rotation from the manuscript. -/
def suspensionClock (d : ClockDenominators) (α c b : ℝ) (hb : 0<b)
    (hR : ∀ φ, b≤circleRoof d.q c φ) : RoofClock (UnitAddCircle×UnitAddCircle) where
  base :=
    { toFun := d.sectionRotation α
      invFun := fun p => (p.1-(d.beta:UnitAddCircle),p.2-(α:UnitAddCircle))
      left_inv := by
        intro p
        simp [sectionRotation]
      right_inv := by
        intro p
        simp [sectionRotation] }
  base_measurable := (d.sectionRotation_measurePreserving α).measurable
  base_inv_measurable :=
    (measurable_fst.sub measurable_const).prodMk (measurable_snd.sub measurable_const)
  roof := fun p => circleRoof d.q c p.1
  roof_measurable := (continuous_circleRoof d.strict c).measurable.comp measurable_fst
  lower := b
  lower_pos := hb
  lower_le := fun x => hR x.1

theorem suspensionClock_preserves (d : ClockDenominators) (α c b : ℝ) (hb : 0<b)
    (hR : ∀ φ, b≤circleRoof d.q c φ) (r : ℝ) :
    let C := d.suspensionClock α c b hb hR
    MeasurePreserving (C.move r) ((sectionHaar.prod volume).restrict (roofStrip C.roof))
      ((sectionHaar.prod volume).restrict (roofStrip C.roof)) := by
  exact (d.suspensionClock α c b hb hR).move_preserves_strip sectionHaar
    (d.sectionRotation_measurePreserving α) r

theorem suspensionClock_measure_one (d : ClockDenominators) (α c b : ℝ) (hb : 0<b)
    (hR : ∀ φ, b≤circleRoof d.q c φ) :
    let C := d.suspensionClock α c b hb hR
    ((sectionHaar.prod volume).restrict (roofStrip C.roof)) univ = 1 := by
  let C := d.suspensionClock α c b hb hR
  change ((sectionHaar.prod volume).restrict (roofStrip C.roof)) univ = 1
  have hRint : Integrable C.roof sectionHaar :=
    ((continuous_circleRoof d.strict c).comp continuous_fst).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hRpos : 0 ≤ᵐ[sectionHaar] C.roof := ae_of_all _ (fun x => hb.le.trans (hR x.1))
  have hMean : (∫ x, C.roof x ∂sectionHaar) = 1 := by
    rw [integral_prod _ hRint]
    change (∫ φ : UnitAddCircle, ∫ _ : UnitAddCircle, circleRoof d.q c φ) = 1
    simp only [integral_const,measureReal_def,AddCircle.measure_univ,ENNReal.ofReal_one,
      ENNReal.toReal_one,one_smul]
    exact cosineRoof_mean_one d.strict d.pos c
  rw [Measure.restrict_apply_univ,C.measure_roofStrip,← ofReal_integral_eq_lintegral_ofReal hRint hRpos,
    hMean,ENNReal.ofReal_one]

/-- The actual measured cosine suspension has only constant eigenfunctions,
and none at a nonzero frequency. This is a spectral conclusion on the
constructed suspension, rather than a hypothesis on supplied motion maps. -/
theorem suspensionClock_eigenfunctions (d : ClockDenominators) (hβ : Irrational d.beta)
    (α : ℝ) (hDense : DenseRange (fun k : ℤ => k • ((d.beta:UnitAddCircle),(α:UnitAddCircle))))
    {c freq b : ℝ} (hc : c≠0) (hb : 0<b) (hR : ∀ φ, b≤circleRoof d.q c φ)
    (f : (UnitAddCircle×UnitAddCircle)×ℝ→ℂ) (hfmeas : Measurable f)
    (hf : MemLp f 2 ((sectionHaar.prod volume).restrict
      (roofStrip (d.suspensionClock α c b hb hR).roof)))
    (he : ∀ t, ∀ᵐ p ∂(sectionHaar.prod volume).restrict
          (roofStrip (d.suspensionClock α c b hb hR).roof),
        f ((d.suspensionClock α c b hb hR).move t p) = clockCharacter (freq*t)*f p) :
    ∃ z : ℂ, (f =ᵐ[(sectionHaar.prod volume).restrict (roofStrip (d.suspensionClock α c b hb hR).roof)]
      fun _ => z) ∧ (freq≠0 → z=0) :=
  d.roof_eigenfunctions_classified hβ α hDense hc hb hR
    (d.suspensionClock α c b hb hR).localRoofFlow f hfmeas hf he

end ClockDenominators

#print axioms cosineRoof_mean_one
#print axioms circleRoof_bounded_positive
#print axioms ClockDenominators.suspensionClock_measure_one
#print axioms ClockDenominators.suspensionClock_preserves
#print axioms ClockDenominators.suspensionClock_eigenfunctions

end
end AutonomousStrange
