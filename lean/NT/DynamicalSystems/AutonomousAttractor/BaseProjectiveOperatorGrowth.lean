import NT.DynamicalSystems.AutonomousAttractor.PlaneStableLimit

namespace AutonomousStrange.BaseProjective

open Filter Function Set MeasureTheory
open scoped Topology
noncomputable section

def reciprocalStretch (a : Pos) : Pos := ⟨a.1⁻¹,inv_pos.mpr a.2⟩

def planeUnstepCLM (p : Parameter) (θ : UnitAddCircle) : ℂ →L[ℝ] ℂ :=
  (planeStretchCLM (reciprocalStretch p.2.1)).comp
    ((Circle.exp (twistAngle p θ):ℂ)⁻¹ • ContinuousLinearMap.id ℝ ℂ)

theorem planeUnstepCLM_apply (p : Parameter) (θ : UnitAddCircle) (v : ℂ) :
    planeUnstepCLM p θ v=planeUnstep p θ v := by
  simp only [planeUnstepCLM,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply,smul_eq_mul,planeStretchCLM_apply,reciprocalStretch,
    planeUnstep,planeStretch,inv_inv]

def planeBackOrbitCLM (p : Parameter) (θ : UnitAddCircle) : ℕ→ℂ →L[ℝ] ℂ
  | 0 => ContinuousLinearMap.id ℝ ℂ
  | n+1 => (planeUnstepCLM p (backPhaseOrbit p θ (n+1))).comp (planeBackOrbitCLM p θ n)

theorem planeBackOrbitCLM_apply (p : Parameter) (θ : UnitAddCircle) (n : ℕ) (v : ℂ) :
    planeBackOrbitCLM p θ n v=planeBackOrbit p θ v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [planeBackOrbitCLM,ContinuousLinearMap.comp_apply,ih,planeUnstepCLM_apply,planeBackOrbit]

theorem planeStretch_norm_bound (a : Pos) (v : ℂ) :
    ‖planeStretch a v‖≤(a.1⁻¹+a.1)*‖v‖ := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  change |a.1⁻¹*v.re|+|a.1*v.im|≤_
  rw [abs_mul,abs_mul,abs_of_pos a.2,abs_of_pos (inv_pos.mpr a.2),add_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm v) (inv_nonneg.mpr a.2.le))
    (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm v) a.2.le)

theorem planeStepCLM_norm_bound (p : Parameter) (θ : UnitAddCircle) :
    ‖planeStepCLM p θ‖≤p.2.1.1⁻¹+p.2.1.1 := by
  apply (planeStepCLM p θ).opNorm_le_bound (add_nonneg (inv_nonneg.mpr p.2.1.2.le) p.2.1.2.le)
  intro v
  rw [planeStepCLM_apply,planeStep,norm_mul,Circle.norm_coe,one_mul]
  exact planeStretch_norm_bound p.2.1 v

theorem planeUnstepCLM_norm_bound (p : Parameter) (θ : UnitAddCircle) :
    ‖planeUnstepCLM p θ‖≤p.2.1.1⁻¹+p.2.1.1 := by
  apply (planeUnstepCLM p θ).opNorm_le_bound (add_nonneg (inv_nonneg.mpr p.2.1.2.le) p.2.1.2.le)
  intro v
  rw [planeUnstepCLM,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply,smul_eq_mul,planeStretchCLM_apply]
  have h := planeStretch_norm_bound (reciprocalStretch p.2.1) ((Circle.exp (twistAngle p θ):ℂ)⁻¹*v)
  simpa only [reciprocalStretch,inv_inv,add_comm p.2.1.1,norm_mul,norm_inv,Circle.norm_coe,inv_one,one_mul] using h

def forwardPlaneProducts (p : Parameter) (θ : UnitAddCircle) : PlaneProductSequence where
  product := planeOrbitCLM p θ
  step := fun n => planeStepCLM p (phaseOrbit p θ n)
  succ_eq := fun _ => rfl
  area_product := fun n v w => by simpa only [planeOrbitCLM_apply] using wedge_orbit p θ v w n
  area_step := fun n v w => by simpa only [planeStepCLM_apply] using wedge_step p (phaseOrbit p θ n) v w
  bound := p.2.1.1⁻¹+p.2.1.1
  step_le := fun n => planeStepCLM_norm_bound p (phaseOrbit p θ n)

def backwardPlaneProducts (p : Parameter) (θ : UnitAddCircle) : PlaneProductSequence where
  product := planeBackOrbitCLM p θ
  step := fun n => planeUnstepCLM p (backPhaseOrbit p θ (n+1))
  succ_eq := fun _ => rfl
  area_product := fun n v w => by simpa only [planeBackOrbitCLM_apply] using wedge_backOrbit p θ v w n
  area_step := fun n v w => by simpa only [planeUnstepCLM_apply] using wedge_unstep p (backPhaseOrbit p θ (n+1)) v w
  bound := p.2.1.1⁻¹+p.2.1.1
  step_le := fun n => planeUnstepCLM_norm_bound p (backPhaseOrbit p θ (n+1))

theorem exists_forward_contracting_of_positive_operator_exponent (p : Parameter) (θ : UnitAddCircle)
    {L : ℝ} (hL : 0<L)
    (h : Tendsto (fun n : ℕ => Real.log ‖planeOrbitCLM p θ n‖/(n:ℝ)) atTop (𝓝 L)) :
    ∃ s : ℂ, ‖s‖=1 ∧ growthLimit p θ s (-L) := by
  obtain ⟨s,hs,hS⟩ := (forwardPlaneProducts p θ).exists_unit_vector_with_negative_exponent hL h
  exact ⟨s,hs,by simpa only [growthLimit,forwardPlaneProducts,planeOrbitCLM_apply] using hS⟩

theorem exists_backward_contracting_of_positive_operator_exponent (p : Parameter) (θ : UnitAddCircle)
    {L : ℝ} (hL : 0<L)
    (h : Tendsto (fun n : ℕ => Real.log ‖planeBackOrbitCLM p θ n‖/(n:ℝ)) atTop (𝓝 L)) :
    ∃ s : ℂ, ‖s‖=1 ∧
      Tendsto (fun n : ℕ => Real.log ‖planeBackOrbit p θ s n‖/(n:ℝ)) atTop (𝓝 (-L)) := by
  obtain ⟨s,hs,hS⟩ := (backwardPlaneProducts p θ).exists_unit_vector_with_negative_exponent hL h
  exact ⟨s,hs,by simpa only [backwardPlaneProducts,planeBackOrbitCLM_apply] using hS⟩

theorem growthLimit_of_independent_forward_contracting (p : Parameter) (θ : UnitAddCircle)
    {L : ℝ} {s v : ℂ} (hW : wedge v s≠0)
    (h : Tendsto (fun n : ℕ => Real.log ‖planeOrbitCLM p θ n‖/(n:ℝ)) atTop (𝓝 L))
    (hs : growthLimit p θ s (-L)) : growthLimit p θ v L := by
  have hs' : Tendsto (fun n : ℕ => Real.log ‖(forwardPlaneProducts p θ).product n s‖/(n:ℝ))
      atTop (𝓝 (-L)) := by
    simpa only [growthLimit,forwardPlaneProducts,planeOrbitCLM_apply] using hs
  have hv := (forwardPlaneProducts p θ).exponent_of_independent_contracting_vector hW h hs'
  simpa only [growthLimit,forwardPlaneProducts,planeOrbitCLM_apply] using hv

#print axioms exists_forward_contracting_of_positive_operator_exponent
#print axioms exists_backward_contracting_of_positive_operator_exponent
#print axioms growthLimit_of_independent_forward_contracting

end
end AutonomousStrange.BaseProjective
