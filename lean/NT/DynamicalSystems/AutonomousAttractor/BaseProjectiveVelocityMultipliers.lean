import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveExcursionVelocities
import NT.DynamicalSystems.AutonomousAttractor.TerminalSuffixForcing

namespace AutonomousStrange.BaseProjective

open Set SeparatedExcursions
noncomputable section

/-- The actual angular recursion retains b⁴ as the global factor,
rather than rounding it up to the coarser excursion envelope. -/
theorem forwardVelocity_multiplier_step (b α : ℝ) (hb₀ : 0 < b) (hb : 4 ≤ b)
    (r τ : ℝ→ℝ) (x : UnitAddCircle) (t dr dτ : ℝ) (good : ℕ→Prop) (i : ℕ) :
    let a := scaleAnisotropy b hb₀
    let v := forwardVelocity α a r τ x t dr dτ
    (good i → forwardCurveFiber α a r τ x i t∈firstContracting b) →
    |v (i+1)| ≤ stepMultiplier b good i*|v i|+stripKickBound dr dτ := by
  classical
  dsimp only
  let a := scaleAnisotropy b hb₀
  let v := forwardVelocity α a r τ x t dr dτ
  let z := forwardCurveFiber α a r τ x i t
  let c := stretchJacobian a (angleRepresentative z)
  let f := BaseSine.slope ((r t+(i:ℝ)*α:ℝ):UnitAddCircle)*dr+dτ
  intro hgood
  have hb₁ : 1 ≤ b := by linarith
  have hcap : c ≤ stepMultiplier b good i := by
    unfold stepMultiplier
    split
    · rename_i h
      have hc := firstStrip_stretchJacobian_contracting b hb₀ (angleRepresentative z)
        (show (angleRepresentative z:UnitAddCircle)∈firstContracting b by rw [angleRepresentative_coe]; exact hgood h)
      have hi : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb₁
      exact hc.trans (by
        rw [pow_two]
        exact (mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hb₀.le)).trans_eq (mul_one _))
    · exact (stretchJacobians_global b hb₀ hb₁ (angleRepresentative z)).1
  change |c*v i+f| ≤ _
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (stretchJacobian_pos a (angleRepresentative z)).le]
  exact add_le_add (mul_le_mul_of_nonneg_right hcap (abs_nonneg _)) (angularKick_abs_le _ _ _)

theorem backwardVelocity_multiplier_step (b α : ℝ) (hb₀ : 0 < b) (hb : 4 ≤ b)
    (r τ : ℝ→ℝ) (x : UnitAddCircle) (t dr dτ : ℝ) (good : ℕ→Prop) (i : ℕ) :
    let a := scaleAnisotropy b hb₀
    let v := backwardVelocity α a r τ x t dr dτ
    (good i → backwardCurveFiber α a r τ x (i+1) t∈firstExpanding b) →
    |v (i+1)| ≤ stepMultiplier b good i*(|v i|+stripKickBound dr dτ) := by
  classical
  dsimp only
  let a := scaleAnisotropy b hb₀
  let v := backwardVelocity α a r τ x t dr dτ
  let z := backwardCurveFiber α a r τ x (i+1) t
  let c := (stretchJacobian a (angleRepresentative z))⁻¹
  let f := BaseSine.slope ((r t-((i+1:ℕ):ℝ)*α:ℝ):UnitAddCircle)*dr+dτ
  intro hgood
  have hb₁ : 1 ≤ b := by linarith
  have hcap : c ≤ stepMultiplier b good i := by
    unfold stepMultiplier
    split
    · rename_i h
      have hc := firstStrip_inverseJacobian_contracting b hb₀ hb (angleRepresentative z)
        (show (angleRepresentative z:UnitAddCircle)∈firstExpanding b by rw [angleRepresentative_coe]; exact hgood h)
      have hd : 4/b ≤ 1 := (div_le_iff₀ hb₀).mpr (by linarith)
      have h₂ : (2/b)^2 ≤ b⁻¹ := by
        rw [show (2/b)^2=(4/b)*b⁻¹ by ring]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hd (inv_nonneg.mpr hb₀.le)
      exact hc.trans h₂
    · exact (stretchJacobians_global b hb₀ hb₁ (angleRepresentative z)).2
  change |c*(v i-f)| ≤ _
  rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr (stretchJacobian_pos a (angleRepresentative z)).le)]
  exact (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
    (add_le_add (le_refl _) (angularKick_abs_le _ _ _)))
    (show 0 ≤ c from inv_nonneg.mpr (stretchJacobian_pos a (angleRepresentative z)).le)).trans
    (mul_le_mul_of_nonneg_right hcap (add_nonneg (abs_nonneg _) (stripKickBound_nonneg dr dτ)))

#print axioms forwardVelocity_multiplier_step
#print axioms backwardVelocity_multiplier_step

end
end AutonomousStrange.BaseProjective
