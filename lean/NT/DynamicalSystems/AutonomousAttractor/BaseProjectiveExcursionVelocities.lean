import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveGlobalChordBounds
import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveStripDerivativeBounds
import NT.DynamicalSystems.AutonomousAttractor.SeparatedExcursionEnvelope

namespace AutonomousStrange.BaseProjective

noncomputable section

def angleRepresentative (x : UnitAddCircle) : ℝ :=
  (QuotientAddGroup.mk_surjective x).choose

theorem angleRepresentative_coe (x : UnitAddCircle) : (angleRepresentative x:UnitAddCircle)=x :=
  (QuotientAddGroup.mk_surjective x).choose_spec

def forwardVelocity (α : ℝ) (a : Pos) (r τ : ℝ→ℝ) (x : UnitAddCircle)
    (t dr dτ : ℝ) : ℕ→ℝ
  | 0 => 0
  | i+1 =>
      stretchJacobian a (angleRepresentative (forwardCurveFiber α a r τ x i t))*
        forwardVelocity α a r τ x t dr dτ i +
      (BaseSine.slope ((r t+(i:ℝ)*α:ℝ):UnitAddCircle)*dr+dτ)

def backwardVelocity (α : ℝ) (a : Pos) (r τ : ℝ→ℝ) (x : UnitAddCircle)
    (t dr dτ : ℝ) : ℕ→ℝ
  | 0 => 0
  | i+1 =>
      (stretchJacobian a (angleRepresentative (backwardCurveFiber α a r τ x (i+1) t)))⁻¹*
        (backwardVelocity α a r τ x t dr dτ i -
          (BaseSine.slope ((r t-((i+1:ℕ):ℝ)*α:ℝ):UnitAddCircle)*dr+dτ))

theorem forwardVelocity_is_derivative (α : ℝ) (a : Pos) {r τ : ℝ→ℝ}
    (x : UnitAddCircle) {t dr dτ : ℝ} (hr : HasDerivAt r dr t) (hτ : HasDerivAt τ dτ t) :
    ∀ i, HasCircleDerivAt (forwardCurveFiber α a r τ x i)
      (forwardVelocity α a r τ x t dr dτ i) t := by
  intro i
  induction i with
  | zero => exact HasCircleDerivAt.const t x
  | succ i ih => exact forwardCurveFiber_succ_deriv α a x i hr hτ ih (angleRepresentative_coe _).symm

theorem backwardVelocity_is_derivative (α : ℝ) (a : Pos) {r τ : ℝ→ℝ}
    (x : UnitAddCircle) {t dr dτ : ℝ} (hr : HasDerivAt r dr t) (hτ : HasDerivAt τ dτ t) :
    ∀ i, HasCircleDerivAt (backwardCurveFiber α a r τ x i)
      (backwardVelocity α a r τ x t dr dτ i) t := by
  intro i
  induction i with
  | zero => exact HasCircleDerivAt.const t x
  | succ i ih => exact backwardCurveFiber_succ_deriv α a x i hr hτ ih (angleRepresentative_coe _).symm

theorem stretchJacobians_global (b : ℝ) (hb₀ : 0 < b) (hb : 1 ≤ b) (x : ℝ) :
    stretchJacobian (scaleAnisotropy b hb₀) x ≤ b^4 ∧
    (stretchJacobian (scaleAnisotropy b hb₀) x)⁻¹ ≤ b^4 := by
  obtain ⟨hlo,hhi⟩ := scaledStep_norm_between b 0 0 hb₀ hb 0 x
  refine ⟨?_,?_⟩
  · have hs := pow_le_pow_left₀ (show 0 ≤ (b⁻¹)^2 by positivity) hlo 2
    have h' := inv_anti₀ (show 0 < ((b⁻¹)^2)^2 by positivity) hs
    simpa only [stretchJacobian,fiberJacobian,pureStretchParam,orbitCurve_one,inv_pow,inv_inv,←pow_mul]
      using h'
  · have hs := pow_le_pow_left₀ (norm_nonneg _) hhi 2
    simpa only [stretchJacobian,fiberJacobian,pureStretchParam,orbitCurve_one,inv_inv,←pow_mul] using hs

theorem angularKick_abs_le (θ : UnitAddCircle) (dr dτ : ℝ) :
    |BaseSine.slope θ*dr+dτ| ≤ stripKickBound dr dτ := by
  have hc := circleTest_bounded false θ
  change |BaseSine.cosine θ| ≤ 1 at hc
  have hs : |BaseSine.slope θ| ≤ 2*Real.pi := by
    rw [BaseSine.slope,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 2*Real.pi)
  exact (abs_add_le _ _).trans (by
    rw [abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right hs (abs_nonneg _)) (le_refl _))

private theorem global_velocity_shift_bound (b K v w : ℝ) (hb : 4 ≤ b) (hK : 0 ≤ K)
    (hv : 0 ≤ v) (h : w ≤ b^4*(v+K)) :
    w+K ≤ b^5*(v+K) := by
  have hb1 : (1:ℝ) ≤ b := by linarith
  have h₄ : (1:ℝ) ≤ b^4 := by simpa only [one_pow] using (pow_le_pow_left₀ zero_le_one hb1 4)
  have he : b^4+1 ≤ b^5 := by
    calc
      _ ≤ b^4+b^4 := add_le_add (le_refl _) h₄
      _ = 2*b^4 := by ring
      _ ≤ b*b^4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ b^4*(v+K)+(v+K) := add_le_add h (by linarith)
    _ = (b^4+1)*(v+K) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right he (by positivity)

theorem forwardVelocity_step_bounds (b α : ℝ) (hb₀ : 0 < b) (hb : 4 ≤ b)
    (r τ : ℝ→ℝ) (x : UnitAddCircle) (t dr dτ : ℝ) (i : ℕ) :
    let a := scaleAnisotropy b hb₀
    let v := forwardVelocity α a r τ x t dr dτ
    let K := stripKickBound dr dτ
    (|v (i+1)|+K ≤ b^5*(|v i|+K)) ∧
      (forwardCurveFiber α a r τ x i t∈firstContracting b → |v (i+1)| ≤ b⁻¹*|v i|+K) := by
  dsimp only
  let a := scaleAnisotropy b hb₀
  let v := forwardVelocity α a r τ x t dr dτ
  let K := stripKickBound dr dτ
  let q := angleRepresentative (forwardCurveFiber α a r τ x i t)
  let c := stretchJacobian a q
  let f := BaseSine.slope ((r t+(i:ℝ)*α:ℝ):UnitAddCircle)*dr+dτ
  have hc : 0 ≤ c := (stretchJacobian_pos a q).le
  have hK : 0 ≤ K := stripKickBound_nonneg dr dτ
  have hh : |v (i+1)| ≤ c*|v i|+K := by
    change |c*v i+f| ≤ _
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg hc]
    exact add_le_add (le_refl _) (angularKick_abs_le _ _ _)
  have h₄ : (1:ℝ) ≤ b^4 := by simpa only [one_pow] using (pow_le_pow_left₀ zero_le_one (show 1 ≤ b by linarith) 4)
  have hG := (stretchJacobians_global b hb₀ (by linarith) q).1
  refine ⟨global_velocity_shift_bound b K (|v i|) (|v (i+1)|) hb hK (abs_nonneg _) ?_,?_⟩
  · refine hh.trans ?_
    calc
      _ ≤ b^4*|v i|+b^4*K := add_le_add
        (mul_le_mul_of_nonneg_right hG (abs_nonneg _))
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right h₄ hK)
      _ = _ := by ring
  · intro hi
    have hc' := firstStrip_stretchJacobian_contracting b hb₀ q (angleRepresentative_coe _ ▸ hi)
    have hInv : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hsq : (b⁻¹)^2 ≤ b⁻¹ := by
      rw [pow_two]
      exact (mul_le_mul_of_nonneg_left hInv (inv_nonneg.mpr hb₀.le)).trans_eq (mul_one _)
    exact hh.trans (add_le_add (mul_le_mul_of_nonneg_right (hc'.trans hsq) (abs_nonneg _)) le_rfl)

theorem backwardVelocity_step_bounds (b α : ℝ) (hb₀ : 0 < b) (hb : 4 ≤ b)
    (r τ : ℝ→ℝ) (x : UnitAddCircle) (t dr dτ : ℝ) (i : ℕ) :
    let a := scaleAnisotropy b hb₀
    let v := backwardVelocity α a r τ x t dr dτ
    let K := stripKickBound dr dτ
    (|v (i+1)|+K ≤ b^5*(|v i|+K)) ∧
      (backwardCurveFiber α a r τ x (i+1) t∈firstExpanding b →
        |v (i+1)| ≤ (2/b)^2*(|v i|+K) ∧ |v (i+1)| ≤ b⁻¹*|v i|+K) := by
  dsimp only
  let a := scaleAnisotropy b hb₀
  let v := backwardVelocity α a r τ x t dr dτ
  let K := stripKickBound dr dτ
  let q := angleRepresentative (backwardCurveFiber α a r τ x (i+1) t)
  let c := (stretchJacobian a q)⁻¹
  let f := BaseSine.slope ((r t-((i+1:ℕ):ℝ)*α:ℝ):UnitAddCircle)*dr+dτ
  have hc : 0 ≤ c := inv_nonneg.mpr (stretchJacobian_pos a q).le
  have hK : 0 ≤ K := stripKickBound_nonneg dr dτ
  have hh : |v (i+1)| ≤ c*(|v i|+K) := by
    change |c*(v i-f)| ≤ _
    rw [abs_mul,abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
      (add_le_add (le_refl _) (angularKick_abs_le _ _ _))) hc
  have hG := (stretchJacobians_global b hb₀ (by linarith) q).2
  refine ⟨global_velocity_shift_bound b K (|v i|) (|v (i+1)|) hb hK (abs_nonneg _)
    (hh.trans (mul_le_mul_of_nonneg_right hG (by positivity))),?_⟩
  intro hi
  have hc' := firstStrip_inverseJacobian_contracting b hb₀ hb q (angleRepresentative_coe _ ▸ hi)
  have hstrong := hh.trans (mul_le_mul_of_nonneg_right hc' (by positivity))
  refine ⟨hstrong,hstrong.trans ?_⟩
  have hd : 4/b ≤ 1 := (div_le_iff₀ hb₀).mpr (by linarith)
  have h₂ : (2/b)^2 ≤ b⁻¹ := by
    rw [show (2/b)^2=(4/b)*b⁻¹ by ring]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hd (inv_nonneg.mpr hb₀.le)
  have hInv : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  calc
    _ ≤ b⁻¹*(|v i|+K) := mul_le_mul_of_nonneg_right h₂ (by positivity)
    _ = b⁻¹*|v i|+b⁻¹*K := by ring
    _ ≤ _ := add_le_add (le_refl _) (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hInv hK)

#print axioms forwardVelocity_is_derivative
#print axioms backwardVelocity_is_derivative
#print axioms stretchJacobians_global
#print axioms forwardVelocity_step_bounds
#print axioms backwardVelocity_step_bounds

end
end AutonomousStrange.BaseProjective
