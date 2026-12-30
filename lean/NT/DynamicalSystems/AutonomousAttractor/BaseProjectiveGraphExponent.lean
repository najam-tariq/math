import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveParameterExponent
import NT.DynamicalSystems.AutonomousAttractor.BoundedPointwiseErgodic

namespace AutonomousStrange.BaseProjective

open Filter Function Set MeasureTheory
open scoped Topology
noncomputable section

variable (p : Parameter) (u : UnitAddCircle→UnitAddCircle)

/-- One-step log norm along the unit representative of the graph. -/
def graphStepLog (θ : UnitAddCircle) : ℝ :=
  Real.log ‖planeStep p θ (representativeVector (u θ))‖

/-- The graph's fiber derivative, computed in real angular coordinates. -/
def graphFiberLog (θ : UnitAddCircle) : ℝ :=
  Real.log (fiberJacobian p θ 1 (representativeAngle (u θ)))

theorem graphFiberLog_eq (θ : UnitAddCircle) :
    graphFiberLog p u θ=(-2:ℝ)*graphStepLog p u θ := by
  rw [graphFiberLog,fiberJacobian,Real.log_inv,Real.log_pow]
  have he : orbitCurve p θ 1 (representativeAngle (u θ))=planeStep p θ (representativeVector (u θ)) := by
    simp only [orbitCurve,representativeVector,planeOrbit,phaseOrbit,zero_nsmul,add_zero]
  rw [he,graphStepLog]
  ring

theorem graphStepLog_measurable (hu : Measurable u) : Measurable (graphStepLog p u) := by
  have hPair : Measurable (fun θ : UnitAddCircle => (θ,representativeVector (u θ))) :=
    measurable_id.prodMk (measurable_representativeVector.comp hu)
  have hN : Measurable (fun z : UnitAddCircle × ℂ => ‖planeStep p z.1 z.2‖) :=
    (continuous_planeStep_phase p).norm.measurable
  exact (hN.comp hPair).log

theorem graphStepLog_abs_le (θ : UnitAddCircle) : |graphStepLog p u θ|≤planeLogBound p := by
  let A := planeStepCLM p θ
  let v := representativeVector (u θ)
  have hv : ‖v‖=1 := representativeVector_norm (u θ)
  have hnz : 0<‖A v‖ := by
    change 0<‖planeStepCLM p θ v‖
    rw [planeStepCLM_apply]
    exact norm_pos_iff.mpr (planeStep_ne p θ (representativeVector_ne (u θ)))
  have hArea : ∀ w y, wedge (A w) (A y)=wedge w y := by
    intro w y
    simpa only [A,planeStepCLM_apply] using wedge_step p θ w y
  have hLow := plane_area_norm_lower A hArea v
  have hUp := A.le_opNorm v
  rw [hv] at hLow hUp
  rw [mul_one] at hUp
  have hNorm : ‖A‖≤p.2.1.1⁻¹+p.2.1.1 := planeStepCLM_norm_bound p θ
  have hp := (by norm_num : (0:ℝ)<1).trans_le (planeStep_bound_ge_one p)
  have h₁ : 1≤(p.2.1.1⁻¹+p.2.1.1)*‖A v‖ :=
    hLow.trans (mul_le_mul_of_nonneg_right hNorm hnz.le)
  have h₂ := Real.log_le_log (by norm_num : (0:ℝ)<1) h₁
  rw [Real.log_one,Real.log_mul hp.ne' hnz.ne'] at h₂
  have h₃ := Real.log_le_log hnz (hUp.trans hNorm)
  rw [graphStepLog,planeLogBound,← planeStepCLM_apply]
  exact abs_le.2 ⟨by linarith only [h₂],h₃⟩

/-- The one-step graph stretch sums to the log product norm. Changing
the unit representative at a section does not affect the result. -/
theorem ae_log_planeOrbit_on_graph
    (hCov : ∀ᵐ θ ∂(volume : Measure UnitAddCircle),
      u (θ+(p.1:UnitAddCircle))=(baseReturn p (θ,u θ)).2) :
    ∀ᵐ θ ∂(volume : Measure UnitAddCircle), ∀ n : ℕ,
      Real.log ‖planeOrbit p θ (representativeVector (u θ)) n‖=
        birkhoffSum (basePhaseShift p) (graphStepLog p u) n θ := by
  filter_upwards [ae_covariant_line_forward_iterates p u hCov] with θ hθ n
  induction n with
  | zero => simp only [planeOrbit,representativeVector_norm,Real.log_one,birkhoffSum_zero]
  | succ n ih =>
    let w := planeOrbit p θ (representativeVector (u θ)) n
    let σ := phaseOrbit p θ n
    let v := representativeVector (u σ)
    have hw : w≠0 := planeOrbit_ne p θ (representativeVector_ne (u θ)) n
    obtain ⟨c,hc⟩ := exists_real_mul_representative hw (u σ) (hθ n)
    have hNorm : 1=‖(c:ℂ)‖*‖w‖ := by
      have h := congrArg norm hc
      rwa [representativeVector_norm,norm_mul] at h
    have he : ‖planeStep p σ v‖=‖(c:ℂ)‖*‖planeStep p σ w‖ := by
      have h : v=(c:ℝ) • w := hc
      rw [h,← planeStepCLM_apply,map_smul,Complex.real_smul,norm_mul,planeStepCLM_apply]
    have hProd : ‖planeStep p σ w‖=‖w‖*‖planeStep p σ v‖ := calc
      _ = 1*‖planeStep p σ w‖ := (one_mul _).symm
      _ = _ := by rw [he,hNorm]; ring
    have hwp : 0<‖w‖ := norm_pos_iff.mpr hw
    have hvp : 0<‖planeStep p σ v‖ := norm_pos_iff.mpr (planeStep_ne p σ (representativeVector_ne _))
    rw [planeOrbit,birkhoffSum_succ,basePhaseShift_iterate]
    change Real.log ‖planeStep p σ w‖=
      birkhoffSum (basePhaseShift p) (graphStepLog p u) n θ+Real.log ‖planeStep p σ v‖
    rw [hProd,Real.log_mul hwp.ne' hvp.ne',ih]

/-- Jäger's graph exponent is an integral of the log fiber derivative.
A negative such integral gives a positive exponent for the exact plane
cocycle, using the checked pointwise ergodic theorem on the graph. -/
theorem averagedPlaneExponent_pos_of_negative_graph_integral (hα : Irrational p.1)
    (hu : Measurable u)
    (hCov : ∀ᵐ θ ∂(volume : Measure UnitAddCircle),
      u (θ+(p.1:UnitAddCircle))=(baseReturn p (θ,u θ)).2)
    (hNeg : (∫ θ : UnitAddCircle, graphFiberLog p u θ)<0) :
    0<averagedPlaneExponent p := by
  letI : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  let m := ∫ θ : UnitAddCircle, graphStepLog p u θ
  have hm : 0 < m := by
    simp_rw [graphFiberLog_eq,integral_const_mul] at hNeg
    change (-2:ℝ)*m<0 at hNeg
    linarith only [hNeg]
  apply averagedPlaneExponent_pos_of_fiber_contraction p hα
  have hAvg := birkhoffAverage_ae_tendsto_integral_of_ergodic
    (basePhaseShift_ergodic p hα) (graphStepLog_measurable p u hu) (graphStepLog_abs_le p u)
  apply Eventually.frequently
  filter_upwards [hAvg,ae_log_planeOrbit_on_graph p u hCov] with θ hθ he
  let x := representativeAngle (u θ)
  refine ⟨x,-2*m,by linarith only [hm],?_⟩
  apply fiber_log_jacobian_tendsto
  apply hθ.congr
  intro n
  rw [real_birkhoffAverage_eq_div,← he n]
  rfl

#print axioms ae_log_planeOrbit_on_graph
#print axioms averagedPlaneExponent_pos_of_negative_graph_integral

end
end AutonomousStrange.BaseProjective
