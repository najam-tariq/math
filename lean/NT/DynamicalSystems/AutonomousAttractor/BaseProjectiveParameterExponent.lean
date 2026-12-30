import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveLogLimits

namespace AutonomousStrange.BaseProjective

open Filter Function Set MeasureTheory
open scoped Topology
noncomputable section

theorem continuous_planeStretchCLM : Continuous planeStretchCLM := by
  have h : Continuous (fun a : Pos => a.1) := continuous_subtype_val
  have hi : Continuous (fun a : Pos => a.1⁻¹) := h.inv₀ (fun a => a.2.ne')
  exact ((Complex.continuous_ofReal.comp hi).smul continuous_const).add
    (((Complex.continuous_ofReal.comp h).mul continuous_const).smul continuous_const)

theorem continuous_twistAngle_parameters :
    Continuous (fun z : Parameter×UnitAddCircle => twistAngle z.1 z.2) := by
  obtain ⟨K,hK⟩ := circleTest_lipschitz true
  exact continuous_const.mul ((hK.continuous.comp continuous_snd).add continuous_fst.snd.snd)

theorem continuous_planeStepCLM_parameters :
    Continuous (fun z : Parameter×UnitAddCircle => planeStepCLM z.1 z.2) := by
  have hR : Continuous (fun z : Parameter×UnitAddCircle =>
      (Circle.exp (twistAngle z.1 z.2):ℂ)) :=
    continuous_subtype_val.comp (Circle.exp.continuous.comp continuous_twistAngle_parameters)
  exact hR.smul (continuous_planeStretchCLM.comp continuous_fst.snd.fst)

theorem continuous_phaseOrbit_parameters (n : ℕ) :
    Continuous (fun z : Parameter×UnitAddCircle => phaseOrbit z.1 z.2 n) :=
  continuous_snd.add (((AddCircle.continuous_mk' (1:ℝ)).comp continuous_fst.fst).const_smul n)

theorem continuous_planeOrbitCLM_parameters (n : ℕ) :
    Continuous (fun z : Parameter×UnitAddCircle => planeOrbitCLM z.1 z.2 n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have hPhase := continuous_phaseOrbit_parameters n
    have hStep := continuous_planeStepCLM_parameters.comp (continuous_fst.prodMk hPhase)
    exact hStep.clm_comp ih

theorem measurable_forwardLogCost_parameters (n : ℕ) :
    Measurable (fun z : Parameter×UnitAddCircle => forwardLogCost z.1 n z.2) :=
  (continuous_planeOrbitCLM_parameters n).norm.measurable.log

theorem measurable_meanForwardLogCost (n : ℕ) :
    Measurable (fun p : Parameter => (∫ θ : UnitAddCircle, forwardLogCost p n θ)/(n:ℝ)) := by
  have h := (measurable_forwardLogCost_parameters n).stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure UnitAddCircle))
  exact h.measurable.div_const _

/-- The scalar averaged exponent is Borel as a countable infimum of
Borel means of finite-length log norms. -/
theorem measurable_averagedPlaneExponent : Measurable averagedPlaneExponent := by
  have h (p : Parameter) : averagedPlaneExponent p =
      ⨅ j : ℕ, (∫ θ : UnitAddCircle, forwardLogCost p (j+1) θ)/((j+1:ℕ):ℝ) := by
    unfold averagedPlaneExponent iInf
    congr 1
    ext v
    constructor
    · rintro ⟨n,hn,rfl⟩
      exact ⟨n-1,by simp only [Nat.sub_add_cancel hn]⟩
    · rintro ⟨j,rfl⟩
      exact ⟨j+1,by change 1≤j+1; omega,rfl⟩
  rw [show averagedPlaneExponent = (fun p => ⨅ j : ℕ,
    (∫ θ : UnitAddCircle, forwardLogCost p (j+1) θ)/((j+1:ℕ):ℝ)) from funext h]
  exact Measurable.iInf (fun j => measurable_meanForwardLogCost (j+1))

theorem measurableSet_positivePlaneExponent :
    MeasurableSet {p : Parameter | 0<averagedPlaneExponent p} :=
  measurableSet_lt measurable_const measurable_averagedPlaneExponent

/-- A positive-measure set of starting phases with a negative scalar
fiber exponent forces positivity of the common operator-norm exponent.
This is the precise bridge for the still external dynamical input. -/
theorem averagedPlaneExponent_pos_of_fiber_contraction (p : Parameter) (hα : Irrational p.1)
    (hContract : ∃ᶠ θ in ae (volume : Measure UnitAddCircle), ∃ x rate : ℝ, rate<0 ∧
      Tendsto (fun n : ℕ => Real.log (fiberJacobian p θ n x)/(n:ℝ)) atTop (𝓝 rate)) :
    0<averagedPlaneExponent p := by
  obtain ⟨θ,hθ,hOp⟩ := (hContract.and_eventually (operator_norm_exponents_ae_averaged p hα).1).exists
  obtain ⟨x,r,hr,hrate⟩ := hθ
  have hGrow : growthLimit p θ (unitVector x) (-(1/2)*r) := by
    apply (hrate.const_mul (-(1/2:ℝ))).congr
    intro n
    rw [fiberJacobian,Real.log_inv,Real.log_pow]
    change -(1/2:ℝ)* (-(2*Real.log ‖orbitCurve p θ n x‖)/(n:ℝ)) =
      Real.log ‖orbitCurve p θ n x‖/(n:ℝ)
    ring
  have hevent : ∀ᶠ n : ℕ in atTop, Real.log ‖planeOrbit p θ (unitVector x) n‖/(n:ℝ)≤
      Real.log ‖planeOrbitCLM p θ n‖/(n:ℝ) := by
    apply Eventually.of_forall
    intro n
    have hup := (planeOrbitCLM p θ n).le_opNorm (unitVector x)
    have hu : ‖unitVector x‖=1 := Circle.norm_coe _
    rw [hu,mul_one,planeOrbitCLM_apply] at hup
    have hp : 0<‖planeOrbit p θ (unitVector x) n‖ :=
      norm_pos_iff.mpr (planeOrbit_ne p θ (unitVector_ne x) n)
    exact div_le_div_of_nonneg_right (Real.log_le_log hp hup) (Nat.cast_nonneg _)
  have hle := le_of_tendsto_of_tendsto hGrow hOp hevent
  exact (show 0<(-(1/2:ℝ))*r by nlinarith).trans_le hle

#print axioms measurable_averagedPlaneExponent
#print axioms measurableSet_positivePlaneExponent
#print axioms averagedPlaneExponent_pos_of_fiber_contraction

end
end AutonomousStrange.BaseProjective
