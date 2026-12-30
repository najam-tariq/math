import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveStripCurveDeriv

namespace AutonomousStrange.BaseProjective

open Filter Function Set
open scoped Topology
noncomputable section

def forwardCurveFiber (α : ℝ) (a : Pos) (r τ : ℝ→ℝ) (x : UnitAddCircle)
    (n : ℕ) (s : ℝ) : UnitAddCircle :=
  (((baseReturn (α,a,τ s))^[n]) ((r s:UnitAddCircle),x)).2

def backwardCurveFiber (α : ℝ) (a : Pos) (r τ : ℝ→ℝ) (x : UnitAddCircle)
    (n : ℕ) (s : ℝ) : UnitAddCircle :=
  (((baseReturn (α,a,τ s)).symm^[n]) ((r s:UnitAddCircle),x)).2

private theorem forwardCurveFiber_succ (α : ℝ) (a : Pos) (r τ : ℝ→ℝ)
    (x : UnitAddCircle) (n : ℕ) (s : ℝ) :
    forwardCurveFiber α a r τ x (n+1) s =
      fiberForward (α,a,τ s) ((r s+(n:ℝ)*α:ℝ):UnitAddCircle)
        (forwardCurveFiber α a r τ x n s) := by
  rw [forwardCurveFiber,baseReturn_succ_fiber,phaseOrbit,AddCircle.coe_add,← nsmul_eq_mul,AddCircle.coe_nsmul]
  rfl

private theorem backwardCurveFiber_succ (α : ℝ) (a : Pos) (r τ : ℝ→ℝ)
    (x : UnitAddCircle) (n : ℕ) (s : ℝ) :
    backwardCurveFiber α a r τ x (n+1) s =
      fiberBackward (α,a,τ s) ((r s-((n+1:ℕ):ℝ)*α:ℝ):UnitAddCircle)
        (backwardCurveFiber α a r τ x n s) := by
  rw [backwardCurveFiber,baseReturn_symm_succ_fiber,backPhaseOrbit,AddCircle.coe_sub,← nsmul_eq_mul,
    AddCircle.coe_nsmul]
  rfl

theorem forwardCurveFiber_succ_deriv (α : ℝ) (a : Pos) {r τ : ℝ→ℝ} (x : UnitAddCircle) (n : ℕ)
    {t dr dτ v y : ℝ} (hr : HasDerivAt r dr t) (hτ : HasDerivAt τ dτ t)
    (hv : HasCircleDerivAt (forwardCurveFiber α a r τ x n) v t)
    (hy : forwardCurveFiber α a r τ x n t=(y:UnitAddCircle)) :
    HasCircleDerivAt (forwardCurveFiber α a r τ x (n+1))
      (stretchJacobian a y*v+
        (BaseSine.slope ((r t+(n:ℝ)*α:ℝ):UnitAddCircle)*dr+dτ)) t := by
  rw [show forwardCurveFiber α a r τ x (n+1) =
    (fun s => fiberForward (α,a,τ s) ((r s+(n:ℝ)*α:ℝ):UnitAddCircle)
      (forwardCurveFiber α a r τ x n s)) from funext (forwardCurveFiber_succ α a r τ x n)]
  exact firstFiberForward_curve_deriv α a (hr.add_const _) hτ hv hy

theorem backwardCurveFiber_succ_deriv (α : ℝ) (a : Pos) {r τ : ℝ→ℝ} (x : UnitAddCircle) (n : ℕ)
    {t dr dτ v y : ℝ} (hr : HasDerivAt r dr t) (hτ : HasDerivAt τ dτ t)
    (hv : HasCircleDerivAt (backwardCurveFiber α a r τ x n) v t)
    (hy : backwardCurveFiber α a r τ x (n+1) t=(y:UnitAddCircle)) :
    HasCircleDerivAt (backwardCurveFiber α a r τ x (n+1))
      ((stretchJacobian a y)⁻¹*(v-
        (BaseSine.slope ((r t-((n+1:ℕ):ℝ)*α:ℝ):UnitAddCircle)*dr+dτ))) t := by
  rw [show backwardCurveFiber α a r τ x (n+1) =
    (fun s => fiberBackward (α,a,τ s) ((r s-((n+1:ℕ):ℝ)*α:ℝ):UnitAddCircle)
      (backwardCurveFiber α a r τ x n s)) from funext (backwardCurveFiber_succ α a r τ x n)]
  exact firstFiberBackward_curve_deriv α a (hr.sub_const _) hτ hv
    ((backwardCurveFiber_succ α a r τ x n t).symm.trans hy)

def stripKickBound (dr dτ : ℝ) : ℝ := (2*Real.pi)*|dr|+|dτ|

theorem stripKickBound_nonneg (dr dτ : ℝ) : 0 ≤ stripKickBound dr dτ := by
  unfold stripKickBound
  positivity

private theorem stripKick_abs_le (θ : UnitAddCircle) (dr dτ : ℝ) :
    |BaseSine.slope θ*dr+dτ| ≤ stripKickBound dr dτ := by
  have hc := circleTest_bounded false θ
  change |BaseSine.cosine θ| ≤ 1 at hc
  have hs : |BaseSine.slope θ| ≤ 2*Real.pi := by
    rw [BaseSine.slope,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 2*Real.pi)
  calc
    _ ≤ |BaseSine.slope θ*dr|+|dτ| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hs (abs_nonneg _)) (le_refl _)

private theorem firstStrip_small_multipliers (b : ℝ) (hb : 24 ≤ b) :
    (b⁻¹)^2 ≤ 1/2 ∧ (2/b)^2 ≤ 1/2 := by
  have hb₀ : 0 < b := by linarith
  have h₁ : b⁻¹ ≤ (1/2:ℝ) := by rw [←one_div]; exact (div_le_iff₀ hb₀).mpr (by linarith)
  have h₂ : 2/b ≤ (1/2:ℝ) := (div_le_iff₀ hb₀).mpr (by linarith)
  obtain h₁ := pow_le_pow_left₀ (inv_nonneg.mpr hb₀.le) h₁ 2
  obtain h₂ := pow_le_pow_left₀ (by positivity : 0 ≤ 2/b) h₂ 2
  exact ⟨h₁.trans (by norm_num),h₂.trans (by norm_num)⟩

theorem firstStrip_stretchJacobian_contracting (b : ℝ) (hb : 0 < b) (x : ℝ)
    (hx : (x:UnitAddCircle)∈firstContracting b) :
    stretchJacobian (scaleAnisotropy b hb) x ≤ (b⁻¹)^2 := by
  have h := firstStep_norm_on_C b hb 0 0 0 x hx
  have hsq := pow_le_pow_left₀ hb.le h 2
  have h' := inv_anti₀ (sq_pos_of_pos hb) hsq
  simpa only [stretchJacobian,fiberJacobian,pureStretchParam,orbitCurve_one,inv_pow] using h'

theorem firstStrip_inverseJacobian_contracting (b : ℝ) (hb : 0 < b) (h₄ : 4 ≤ b) (x : ℝ)
    (hx : (x:UnitAddCircle)∈firstExpanding b) :
    (stretchJacobian (scaleAnisotropy b hb) x)⁻¹ ≤ (2/b)^2 := by
  have h := firstStep_norm_on_E b hb h₄ 0 0 0 x hx
  have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
  simpa only [stretchJacobian,fiberJacobian,pureStretchParam,orbitCurve_one,inv_inv] using h'

/-- Every forward derivative along the trapped portion is controlled
by the forcing derivative, uniformly in the number of steps. -/
theorem firstStrip_forwardCurve_derivative (b : ℝ) (hb : 24 ≤ b) (hb₀ : 0 < b)
    (α : ℝ) {r τ : ℝ→ℝ} {t dr dτ : ℝ} (hr : HasDerivAt r dr t) (hτ : HasDerivAt τ dτ t)
    (x : UnitAddCircle) (hx : x∈firstContracting b) (n : ℕ)
    (hAvoid : ∀ k < n,
      phaseOrbit (α,scaleAnisotropy b hb₀,τ t) (r t:UnitAddCircle) k∉firstCritical b (τ t)) :
    ∃ v, HasCircleDerivAt (forwardCurveFiber α (scaleAnisotropy b hb₀) r τ x n) v t ∧
      |v| ≤ 2*stripKickBound dr dτ := by
  let a := scaleAnisotropy b hb₀
  let K := stripKickBound dr dτ
  have hK : 0 ≤ K := stripKickBound_nonneg _ _
  have h₄ : 4 ≤ b := by linarith
  induction n with
  | zero =>
    exact ⟨0,HasCircleDerivAt.const t x,by rw [abs_zero]; positivity⟩
  | succ n ih =>
    have hn (k : ℕ) (hk : k < n) := hAvoid k (hk.trans (Nat.lt_succ_self n))
    obtain ⟨v,hv,hv'⟩ := ih hn
    obtain ⟨y,hy⟩ := QuotientAddGroup.mk_surjective (forwardCurveFiber α a r τ x n t)
    have hy' : (y:UnitAddCircle)∈firstContracting b := by
      rw [hy]
      exact (firstStrip_forward_orbit b hb₀ h₄ α (τ t) (r t:UnitAddCircle) n hn hx hx).1
    let A := stretchJacobian a y
    let f := BaseSine.slope ((r t+(n:ℝ)*α:ℝ):UnitAddCircle)*dr+dτ
    have hA : 0 ≤ A := (stretchJacobian_pos a y).le
    have hA' : A ≤ 1/2 := (firstStrip_stretchJacobian_contracting b hb₀ y hy').trans
      (firstStrip_small_multipliers b hb).1
    refine ⟨A*v+f,forwardCurveFiber_succ_deriv α a x n hr hτ hv hy.symm,?_⟩
    calc
      _ ≤ A*|v|+|f| := by simpa only [abs_mul,abs_of_nonneg hA] using abs_add_le (A*v) f
      _ ≤ (1/2)*(2*K)+K := add_le_add (mul_le_mul hA' hv' (abs_nonneg _) (by norm_num))
        (stripKick_abs_le _ _ _)
      _ = _ := by ring

/-- Extract the final forward phase-and-twist kick. Its residual has
an additional small factor from the last incoming contracting fiber,
even though the last base phase can be critical. -/
theorem firstStrip_forwardCurve_final_derivative (b : ℝ) (hb : 24 ≤ b) (hb₀ : 0 < b)
    (α : ℝ) {r τ : ℝ→ℝ} {t dr dτ : ℝ} (hr : HasDerivAt r dr t) (hτ : HasDerivAt τ dτ t)
    (x : UnitAddCircle) (hx : x∈firstContracting b) (n : ℕ)
    (hAvoid : ∀ k < n,
      phaseOrbit (α,scaleAnisotropy b hb₀,τ t) (r t:UnitAddCircle) k∉firstCritical b (τ t)) :
    ∃ v, HasCircleDerivAt (forwardCurveFiber α (scaleAnisotropy b hb₀) r τ x (n+1)) v t ∧
      |v-(BaseSine.slope ((r t+(n:ℝ)*α:ℝ):UnitAddCircle)*dr+dτ)| ≤
        2*(b⁻¹)^2*stripKickBound dr dτ := by
  let a := scaleAnisotropy b hb₀
  obtain ⟨v,hv,hv'⟩ := firstStrip_forwardCurve_derivative b hb hb₀ α hr hτ x hx n hAvoid
  obtain ⟨y,hy⟩ := QuotientAddGroup.mk_surjective (forwardCurveFiber α a r τ x n t)
  have hy' : (y:UnitAddCircle)∈firstContracting b := by
    rw [hy]
    exact (firstStrip_forward_orbit b hb₀ (by linarith only [hb]) α (τ t) (r t:UnitAddCircle)
      n hAvoid hx hx).1
  let A := stretchJacobian a y
  let f := BaseSine.slope ((r t+(n:ℝ)*α:ℝ):UnitAddCircle)*dr+dτ
  refine ⟨A*v+f,forwardCurveFiber_succ_deriv α a x n hr hτ hv hy.symm,?_⟩
  change |A*v+f-f| ≤ _
  rw [add_sub_cancel_right,abs_mul,abs_of_nonneg (stretchJacobian_pos a y).le]
  refine (mul_le_mul (firstStrip_stretchJacobian_contracting b hb₀ y hy') hv' (abs_nonneg _) (by positivity)).trans_eq ?_
  ring

/-- Every inverse step applies the inverse multiplier to the input
derivative minus the forcing kick. On the trapped inverse leg the
whole derivative stays uniformly small, independent of its length. -/
theorem firstStrip_backwardCurve_derivative (b : ℝ) (hb : 24 ≤ b) (hb₀ : 0 < b)
    (α : ℝ) {r τ : ℝ→ℝ} {t dr dτ : ℝ} (hr : HasDerivAt r dr t) (hτ : HasDerivAt τ dτ t)
    (x : UnitAddCircle) (hx : x∈firstExpanding b) (n : ℕ)
    (hAvoid : ∀ k < n,
      backPhaseOrbit (α,scaleAnisotropy b hb₀,τ t) (r t:UnitAddCircle) (k+1)∉firstCritical b (τ t)) :
    ∃ v, HasCircleDerivAt (backwardCurveFiber α (scaleAnisotropy b hb₀) r τ x n) v t ∧
      |v| ≤ 2*(2/b)^2*stripKickBound dr dτ := by
  let a := scaleAnisotropy b hb₀
  let K := stripKickBound dr dτ
  let q := (2/b)^2
  have hK : 0 ≤ K := stripKickBound_nonneg _ _
  have hq : 0 ≤ q := sq_nonneg _
  have hq' : q ≤ 1/2 := (firstStrip_small_multipliers b hb).2
  have h₄ : 4 ≤ b := by linarith only [hb]
  induction n with
  | zero => exact ⟨0,HasCircleDerivAt.const t x,by rw [abs_zero]; positivity⟩
  | succ n ih =>
    obtain ⟨v,hv,hv'⟩ := ih (fun k hk => hAvoid k (hk.trans (Nat.lt_succ_self n)))
    obtain ⟨y,hy⟩ := QuotientAddGroup.mk_surjective (backwardCurveFiber α a r τ x (n+1) t)
    have hy' : (y:UnitAddCircle)∈firstExpanding b := by
      rw [hy]
      exact (firstStrip_backward_orbit b hb₀ h₄ α (τ t) (r t:UnitAddCircle) (n+1) hAvoid hx hx).1
    let A := (stretchJacobian a y)⁻¹
    let f := BaseSine.slope ((r t-((n+1:ℕ):ℝ)*α:ℝ):UnitAddCircle)*dr+dτ
    have hA : 0 ≤ A := inv_nonneg.mpr (stretchJacobian_pos a y).le
    have hA' : A ≤ q := firstStrip_inverseJacobian_contracting b hb₀ h₄ y hy'
    refine ⟨A*(v-f),backwardCurveFiber_succ_deriv α a x n hr hτ hv hy.symm,?_⟩
    change |A*(v-f)| ≤ 2*q*K
    rw [abs_mul,abs_of_nonneg hA]
    have hV : |v-f| ≤ 2*q*K+K :=
      (abs_sub _ _).trans (add_le_add hv' (stripKick_abs_le _ _ _))
    have hK₂ : 2*q*K+K ≤ 2*K := by
      have hh := mul_le_mul_of_nonneg_right hq' hK
      linarith only [hh]
    exact (mul_le_mul hA' (hV.trans hK₂) (abs_nonneg _) hq).trans_eq (by ring)

#print axioms forwardCurveFiber_succ_deriv
#print axioms backwardCurveFiber_succ_deriv
#print axioms firstStrip_forwardCurve_derivative
#print axioms firstStrip_forwardCurve_final_derivative
#print axioms firstStrip_backwardCurve_derivative

end
end AutonomousStrange.BaseProjective
