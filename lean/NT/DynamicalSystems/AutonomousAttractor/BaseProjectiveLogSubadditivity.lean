import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveOrbitReciprocity
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

namespace AutonomousStrange.BaseProjective

open Filter Function Set MeasureTheory
open scoped Topology
noncomputable section

variable (p : Parameter)

theorem phaseOrbit_add (θ : UnitAddCircle) (n m : ℕ) :
    phaseOrbit p θ (n+m)=phaseOrbit p (phaseOrbit p θ n) m := by
  simp only [phaseOrbit,add_nsmul,add_assoc]

theorem backPhaseOrbit_add (θ : UnitAddCircle) (n m : ℕ) :
    backPhaseOrbit p θ (n+m)=backPhaseOrbit p (backPhaseOrbit p θ n) m := by
  simp only [backPhaseOrbit,add_nsmul,sub_sub]

theorem planeOrbitCLM_add (θ : UnitAddCircle) (n m : ℕ) :
    planeOrbitCLM p θ (n+m)=(planeOrbitCLM p (phaseOrbit p θ n) m).comp (planeOrbitCLM p θ n) := by
  induction m with
  | zero => simp only [add_zero,planeOrbitCLM,ContinuousLinearMap.id_comp]
  | succ m ih =>
    rw [show n+(m+1)=n+m+1 by omega,planeOrbitCLM,ih,phaseOrbit_add,planeOrbitCLM,
      ContinuousLinearMap.comp_assoc]

theorem planeBackOrbitCLM_add (θ : UnitAddCircle) (n m : ℕ) :
    planeBackOrbitCLM p θ (n+m)=
      (planeBackOrbitCLM p (backPhaseOrbit p θ n) m).comp (planeBackOrbitCLM p θ n) := by
  induction m with
  | zero => simp only [add_zero,planeBackOrbitCLM,ContinuousLinearMap.id_comp]
  | succ m ih =>
    rw [show n+(m+1)=n+m+1 by omega,planeBackOrbitCLM,ih,
      show n+m+1=n+(m+1) by omega,backPhaseOrbit_add,planeBackOrbitCLM,
      ContinuousLinearMap.comp_assoc]

theorem continuous_twistAngle : Continuous (twistAngle p) := by
  obtain ⟨K,hK⟩ := circleTest_lipschitz true
  exact continuous_const.mul (hK.continuous.add continuous_const)

theorem continuous_planeStepCLM : Continuous (planeStepCLM p) :=
  (continuous_subtype_val.comp (Circle.exp.continuous.comp (continuous_twistAngle p))).smul continuous_const

theorem continuous_planeUnstepCLM : Continuous (planeUnstepCLM p) := by
  have hr : Continuous (fun θ => (Circle.exp (twistAngle p θ):ℂ)⁻¹) :=
    (continuous_subtype_val.comp (Circle.exp.continuous.comp (continuous_twistAngle p))).inv₀
      (fun x => (Circle.exp (twistAngle p x)).coe_ne_zero)
  exact continuous_const.clm_comp (hr.smul continuous_const)

theorem continuous_planeOrbitCLM (n : ℕ) : Continuous (fun θ => planeOrbitCLM p θ n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have h : Continuous (fun θ => phaseOrbit p θ n) := continuous_id.add continuous_const
    exact ((continuous_planeStepCLM p).comp h).clm_comp ih

theorem continuous_planeBackOrbitCLM (n : ℕ) : Continuous (fun θ => planeBackOrbitCLM p θ n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have h : Continuous (fun θ => backPhaseOrbit p θ (n+1)) := continuous_id.sub continuous_const
    exact ((continuous_planeUnstepCLM p).comp h).clm_comp ih

theorem plane_area_one_le_norm (A : ℂ →L[ℝ] ℂ)
    (hA : ∀ v w, wedge (A v) (A w)=wedge v w) : 1≤‖A‖ := by
  have h1 := plane_area_norm_lower A hA 1
  rw [norm_one] at h1
  have h2 := A.le_opNorm 1
  rw [norm_one,mul_one] at h2
  have hsq := h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
  by_contra! h
  exact hsq.not_gt ((mul_le_mul_of_nonneg_left h.le (norm_nonneg _)).trans_lt (by simpa using h))

theorem forward_plane_norm_ge_one (θ : UnitAddCircle) (n : ℕ) : 1≤‖planeOrbitCLM p θ n‖ :=
  plane_area_one_le_norm _ ((forwardPlaneProducts p θ).area_product n)

theorem backward_plane_norm_ge_one (θ : UnitAddCircle) (n : ℕ) : 1≤‖planeBackOrbitCLM p θ n‖ :=
  plane_area_one_le_norm _ ((backwardPlaneProducts p θ).area_product n)

theorem planeProduct_norm_bound (P : PlaneProductSequence)
    (hZero : P.product 0=ContinuousLinearMap.id ℝ ℂ) (n : ℕ) : ‖P.product n‖≤P.bound^n := by
  induction n with
  | zero => simpa only [hZero,pow_zero] using (ContinuousLinearMap.norm_id_le : ‖ContinuousLinearMap.id ℝ ℂ‖≤1)
  | succ n ih =>
    rw [P.succ_eq,pow_succ']
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (P.step_le n) ih (norm_nonneg _) P.bound_nonneg)

def forwardLogCost (n : ℕ) (θ : UnitAddCircle) : ℝ :=
  Real.log ‖planeOrbitCLM p θ n‖

def backwardLogCost (n : ℕ) (θ : UnitAddCircle) : ℝ :=
  Real.log ‖planeBackOrbitCLM p θ n‖

def planeLogBound : ℝ := Real.log (p.2.1.1⁻¹+p.2.1.1)

theorem planeStep_bound_ge_one : 1≤p.2.1.1⁻¹+p.2.1.1 := by
  refine (plane_area_one_le_norm (planeStepCLM p 0) (fun v w => ?_)).trans
    (planeStepCLM_norm_bound p 0)
  simpa only [planeStepCLM_apply] using wedge_step p 0 v w

theorem planeLogBound_nonneg : 0≤planeLogBound p :=
  Real.log_nonneg (planeStep_bound_ge_one p)

theorem forwardLogCost_continuous (n : ℕ) : Continuous (forwardLogCost p n) :=
  (continuous_planeOrbitCLM p n).norm.log
    (fun θ => ((by norm_num : (0:ℝ)<1).trans_le (forward_plane_norm_ge_one p θ n)).ne')

theorem backwardLogCost_continuous (n : ℕ) : Continuous (backwardLogCost p n) :=
  (continuous_planeBackOrbitCLM p n).norm.log
    (fun θ => ((by norm_num : (0:ℝ)<1).trans_le (backward_plane_norm_ge_one p θ n)).ne')

theorem forwardLogCost_nonneg (n : ℕ) (θ : UnitAddCircle) : 0≤forwardLogCost p n θ :=
  Real.log_nonneg (forward_plane_norm_ge_one p θ n)

theorem backwardLogCost_nonneg (n : ℕ) (θ : UnitAddCircle) : 0≤backwardLogCost p n θ :=
  Real.log_nonneg (backward_plane_norm_ge_one p θ n)

theorem forwardLogCost_le (n : ℕ) (θ : UnitAddCircle) : forwardLogCost p n θ≤planeLogBound p*(n:ℝ) := by
  have h := planeProduct_norm_bound (forwardPlaneProducts p θ) rfl n
  have he := Real.log_le_log ((by norm_num : (0:ℝ)<1).trans_le (forward_plane_norm_ge_one p θ n)) h
  simpa only [PlaneProductSequence.product,forwardPlaneProducts,Real.log_pow,mul_comm (n:ℝ)] using he

theorem backwardLogCost_le (n : ℕ) (θ : UnitAddCircle) : backwardLogCost p n θ≤planeLogBound p*(n:ℝ) := by
  have h := planeProduct_norm_bound (backwardPlaneProducts p θ) rfl n
  have he := Real.log_le_log ((by norm_num : (0:ℝ)<1).trans_le (backward_plane_norm_ge_one p θ n)) h
  simpa only [PlaneProductSequence.product,backwardPlaneProducts,Real.log_pow,mul_comm (n:ℝ)] using he

theorem forwardLogCost_subadditive (n m : ℕ) (θ : UnitAddCircle) :
    forwardLogCost p (n+m) θ≤forwardLogCost p n θ+forwardLogCost p m (phaseOrbit p θ n) := by
  have h := Real.log_le_log ((by norm_num : (0:ℝ)<1).trans_le (forward_plane_norm_ge_one p θ (n+m)))
    (show ‖planeOrbitCLM p θ (n+m)‖≤‖planeOrbitCLM p (phaseOrbit p θ n) m‖*‖planeOrbitCLM p θ n‖ by
      rw [planeOrbitCLM_add]
      exact ContinuousLinearMap.opNorm_comp_le _ _)
  rw [Real.log_mul ((by norm_num : (0:ℝ)<1).trans_le (forward_plane_norm_ge_one p (phaseOrbit p θ n) m)).ne'
    ((by norm_num : (0:ℝ)<1).trans_le (forward_plane_norm_ge_one p θ n)).ne'] at h
  exact h.trans_eq (add_comm _ _)

theorem backwardLogCost_subadditive (n m : ℕ) (θ : UnitAddCircle) :
    backwardLogCost p (n+m) θ≤backwardLogCost p n θ+backwardLogCost p m (backPhaseOrbit p θ n) := by
  have h := Real.log_le_log ((by norm_num : (0:ℝ)<1).trans_le (backward_plane_norm_ge_one p θ (n+m)))
    (show ‖planeBackOrbitCLM p θ (n+m)‖≤‖planeBackOrbitCLM p (backPhaseOrbit p θ n) m‖*‖planeBackOrbitCLM p θ n‖ by
      rw [planeBackOrbitCLM_add]
      exact ContinuousLinearMap.opNorm_comp_le _ _)
  rw [Real.log_mul ((by norm_num : (0:ℝ)<1).trans_le (backward_plane_norm_ge_one p (backPhaseOrbit p θ n) m)).ne'
    ((by norm_num : (0:ℝ)<1).trans_le (backward_plane_norm_ge_one p θ n)).ne'] at h
  exact h.trans_eq (add_comm _ _)

#print axioms forwardLogCost_subadditive
#print axioms backwardLogCost_subadditive

end
end AutonomousStrange.BaseProjective
