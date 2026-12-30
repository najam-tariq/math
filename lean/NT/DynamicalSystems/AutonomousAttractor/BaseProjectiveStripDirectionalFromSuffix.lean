import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveSecondStripFactorization
import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveVelocityMultipliers

namespace AutonomousStrange.BaseProjective

open Set SeparatedExcursions
noncomputable section

/-- The bounded previous forward derivative is multiplied by the
last contracting step, leaving only the last kick at leading order. -/
theorem forward_directional_of_suffix (b α : ℝ) (hb : 24 ≤ b) (hb₀ : 0 < b)
    {r τ : ℝ→ℝ} {t dr dτ : ℝ} (hr : HasDerivAt r dr t) (hτ : HasDerivAt τ dτ t)
    {n : ℕ} (hn : 0 < n)
    (x : UnitAddCircle) :
    let p : Parameter := (α,scaleAnisotropy b hb₀,τ t)
    let z := forwardPhaseSeed p n (r t:UnitAddCircle) x
    (∀ k ≤ n-1, 10*badSteps k (fun i => forwardGood b p z (n-1-k+i)) ≤ k) →
    forwardGood b p z (n-1) →
    ∃ v, HasCircleDerivAt (firstForwardStripCurve α (scaleAnisotropy b hb₀) r τ x n) v t ∧
      |v-(BaseSine.slope (r t:UnitAddCircle)*dr+dτ)| ≤ 3*(b⁻¹)^2*stripKickBound dr dτ := by
  dsimp only
  let a := scaleAnisotropy b hb₀
  let p : Parameter := (α,a,τ t)
  let N := n-1
  let R (s : ℝ) := r s-((n-1:ℕ):ℝ)*α
  let z := forwardPhaseSeed p n (r t:UnitAddCircle) x
  let v := forwardVelocity α a R τ x t dr dτ
  let K := stripKickBound dr dτ
  let good := forwardGood b p z
  intro hbudget hfinish
  have h₄ : 4 ≤ b := by linarith
  have hK : 0 ≤ K := stripKickBound_nonneg dr dτ
  have hF (i : ℕ) : forwardCurveFiber α a R τ x i t=(((baseReturn p)^[i]) z).2 := by
    change (((baseReturn p)^[i]) ((R t:UnitAddCircle),x)).2=_
    rw [show (R t:UnitAddCircle)=backPhaseOrbit p (r t:UnitAddCircle) (n-1) from
      forwardSeed_coe α a r τ n t]
    rfl
  have hbound : |v N| ≤ 3*K := terminal_suffix_forced_velocity b K h₄ hK good
    (fun i => |v i|) N false (by simp only [v,forwardVelocity,abs_zero]) hbudget (fun i _ =>
      forwardVelocity_multiplier_step b α hb₀ h₄ R τ x t dr dτ good i (fun h => (hF i).symm ▸ h))
  have hpost : forwardCurveFiber α a R τ x N t∈firstContracting b := by
    rw [hF]
    exact hfinish
  let q := angleRepresentative (forwardCurveFiber α a R τ x N t)
  have hq : stretchJacobian a q ≤ (b⁻¹)^2 :=
    firstStrip_stretchJacobian_contracting b hb₀ q ((angleRepresentative_coe _).symm ▸ hpost)
  have hp : R t+(N:ℝ)*α=r t := by dsimp [R,N]; ring
  let f := BaseSine.slope (r t:UnitAddCircle)*dr+dτ
  have hlast : v n=stretchJacobian a q*v N+f := by
    have hn' : N+1=n := by dsimp [N]; omega
    calc
      _ = v (N+1) := congrArg v hn'.symm
      _ = _ := by
        change stretchJacobian a q*v N+
          (BaseSine.slope ((R t+(N:ℝ)*α:ℝ):UnitAddCircle)*dr+dτ)=_
        rw [hp]
  refine ⟨v n,forwardVelocity_is_derivative α a x (hr.sub_const _) hτ n,?_⟩
  change |v n-f| ≤ _
  rw [hlast,add_sub_cancel_right,abs_mul,abs_of_nonneg (stretchJacobian_pos a q).le]
  exact (mul_le_mul hq hbound (abs_nonneg _) (by positivity)).trans_eq (by ring)

/-- The final inverse step uses a recovered fiber in the expanding
band. Its whole derivative, including the kick, is small. -/
theorem backward_directional_of_suffix (b α : ℝ) (hb : 24 ≤ b) (hb₀ : 0 < b)
    {r τ : ℝ→ℝ} {t dr dτ : ℝ} (hr : HasDerivAt r dr t) (hτ : HasDerivAt τ dτ t)
    {n : ℕ} (hn : 0 < n)
    (x : UnitAddCircle) :
    let p : Parameter := (α,scaleAnisotropy b hb₀,τ t)
    let z := backwardPhaseSeed p n (r t:UnitAddCircle) x
    (∀ k ≤ n, 10*badSteps k (fun i => backwardGood b p z (n-k+i)) ≤ k) →
    backwardGood b p z n →
    ∃ v, HasCircleDerivAt (firstBackwardStripCurve α (scaleAnisotropy b hb₀) r τ x n) v t ∧
      |v| ≤ 16*(b⁻¹)^2*stripKickBound dr dτ := by
  dsimp only
  let a := scaleAnisotropy b hb₀
  let p : Parameter := (α,a,τ t)
  let N := n-1
  let R (s : ℝ) := r s+((n+1:ℕ):ℝ)*α
  let z := backwardPhaseSeed p n (r t:UnitAddCircle) x
  let v := backwardVelocity α a R τ x t dr dτ
  let K := stripKickBound dr dτ
  let good (i : ℕ) := backwardGood b p z (i+1)
  intro hbudgetₙ hfinish
  have h₄ : 4 ≤ b := by linarith
  have hK : 0 ≤ K := stripKickBound_nonneg dr dτ
  have hB (i : ℕ) : backwardCurveFiber α a R τ x i t=(((baseReturn p).symm^[i]) z).2 := by
    change (((baseReturn p).symm^[i]) ((R t:UnitAddCircle),x)).2=_
    rw [show (R t:UnitAddCircle)=phaseOrbit p (r t:UnitAddCircle) (n+1) from
      backwardSeed_coe α a r τ n t]
    rfl
  have hbudget (k : ℕ) (hk : k ≤ N) : 10*badSteps k (fun i => good (N-k+i)) ≤ k := by
    have h := hbudgetₙ k (show k≤n by dsimp [N] at hk; omega)
    change (10*badSteps k (fun i => backwardGood b p z (n-k+i))) ≤ k at h
    change (10*badSteps k (fun i => backwardGood b p z (N-k+i+1))) ≤ k
    have he (i : ℕ) : N-k+i+1=n-k+i := by dsimp [N] at hk ⊢; omega
    simpa only [he] using h
  have hbound : |v N| ≤ 3*K := terminal_suffix_forced_velocity b K h₄ hK good
    (fun i => |v i|) N true (by simp only [v,backwardVelocity,abs_zero]) hbudget (fun i _ =>
      backwardVelocity_multiplier_step b α hb₀ h₄ R τ x t dr dτ good i (fun h => (hB (i+1)).symm ▸ h))
  have hn' : N+1=n := by dsimp [N]; omega
  have hpost : backwardCurveFiber α a R τ x (N+1) t∈firstExpanding b := by
    rw [hB,hn']
    exact hfinish
  have hlast := ((backwardVelocity_step_bounds b α hb₀ h₄ R τ x t dr dτ N).2 hpost).1
  change |v (N+1)| ≤ (2/b)^2*(|v N|+K) at hlast
  rw [hn'] at hlast
  refine ⟨v n,backwardVelocity_is_derivative α a x (hr.add_const _) hτ n,?_⟩
  exact hlast.trans ((mul_le_mul_of_nonneg_left (add_le_add hbound (le_refl K)) (by positivity)).trans_eq
    (by ring))

#print axioms forward_directional_of_suffix
#print axioms backward_directional_of_suffix

end
end AutonomousStrange.BaseProjective
