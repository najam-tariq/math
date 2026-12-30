import NT.DynamicalSystems.BasinCrisis.NewtonCompactPhysicalAngleFamily
import NT.DynamicalSystems.BasinCrisis.CommonCriticalParameterWindow

namespace BasinCrisis
namespace CoupledNewtonData

open Set Real
open scoped Topology
noncomputable section

theorem diophantine_constant_le_abs_seed {α γ τ : ℝ} (h : α∈diophantineAngles γ τ) :
    γ≤|α| := by
  have h₁ := h 1 (by decide) (0:ℤ)
  simpa only [Nat.cast_one,Real.one_rpow,div_one,one_mul,Int.cast_zero,sub_zero] using h₁

private theorem four_pow_le_factorial_bound (n : ℕ) :
    (4:ℝ)^n ≤ 16*(n.factorial:ℝ) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    by_cases hn : n<3
    · interval_cases n <;> norm_num [Nat.factorial]
    · rw [pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
      calc
        _ ≤ (16*(n.factorial:ℝ))*4 := mul_le_mul_of_nonneg_right ih (by norm_num)
        _ ≤ (16*(n.factorial:ℝ))*((n:ℝ)+1) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact_mod_cast (show 4≤n+1 by omega)
        _ = _ := by ring

/-- On a gap at most one, the literal scalar loss used in the
pivot test cannot be smaller than the reciprocal below. -/
theorem literal_gap_cost_lower {S V γ : ℝ} (hGap : 0<S-V) (hGap₁ : S-V≤1) (hγ : 0<γ) (n : ℕ) :
    1/(16*γ) ≤ newtonGapCost S V n γ := by
  let g := S-V
  have hg : 0<g := hGap
  have hpi : 0<π := pi_pos
  have hD : π^n*g^(n+1)≤16*(n.factorial:ℝ) := by
    calc
      _ ≤ (4:ℝ)^n*1 := mul_le_mul
        (pow_le_pow_left₀ hpi.le pi_lt_four.le _) (pow_le_one₀ hg.le hGap₁)
        (pow_nonneg hg.le _) (by positivity)
      _ = (4:ℝ)^n := mul_one _
      _ ≤ _ := four_pow_le_factorial_bound n
  have hm : 2≤1+4/π := by
    have h := (le_div_iff₀ hpi).mpr (show 1*π≤4 by simpa using pi_lt_four.le)
    linarith only [h]
  unfold newtonGapCost newtonCohomologyLossConstant
  change 1/(16*γ) ≤ ((n.factorial:ℝ)/(2*γ*π^n)*(1+4/π))/g^(n+1)
  rw [div_mul_eq_mul_div,div_div]
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ = (π^n*g^(n+1))/8 := by field_simp [hγ.ne']; ring
    _ ≤ 2*(n.factorial:ℝ) := (div_le_iff₀ (by norm_num)).mpr (by linarith only [hD])
    _ ≤ (n.factorial:ℝ)*(1+4/π) := (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _)).trans_eq (mul_comm _ _)

/-- The present scalar-norm pivot certificate excludes the
regime in which the Diophantine constant is at most twice the
frame/shear budget. This is a limitation of the sufficient
bound, not of the Newton equation. -/
theorem no_literal_first_two_pivot_of_diophantine_room {S V γ ε ρ : ℝ} {n : ℕ}
    (hGap : 0<S-V) (hGap₁ : S-V≤1) (hγ : 0<γ) (hε : 0<ε) (hρ : 0≤ρ)
    (hRoom : γ≤2*ρ) : ¬NewtonFirstTwoPivotTests S V ε ρ γ n := by
  intro hTest
  let Q := newtonGapCost S V n γ
  have hQ : 1/(16*γ)≤Q := literal_gap_cost_lower hGap hGap₁ hγ n
  have hQ₀ : 0≤Q := (by positivity : 0≤1/(16*γ)).trans hQ
  have hSlow : 6≤fixedSlowAngularCost ε := by
    unfold fixedSlowAngularCost
    have he : (4/ε)*ε=4 := div_mul_cancel₀ _ hε.ne'
    have hn : 0≤(4/ε)*2 := by positivity
    rw [mul_add,he]
    linarith only [hn]
  have hT : 6*(1/(16*γ))≤fixedTangentPivotCost ε Q := by
    have hh := mul_le_mul hQ hSlow (by norm_num : (0:ℝ)≤6) hQ₀
    unfold fixedTangentPivotCost
    calc
      _ = (1/(16*γ))*6 := mul_comm _ _
      _ ≤ Q*fixedSlowAngularCost ε := hh
      _ ≤ _ := by
        have h₀ : 0≤4/ε := by positivity
        linarith only [h₀]
  have hρCost : 1/32≤(1/(16*γ))*ρ := by
    rw [show (1/(16*γ))*ρ=ρ/(16*γ) by ring]
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [hRoom]
  have hh : 36*((1/(16*γ))*ρ)≤fixedTangentPivotCost ε Q*((6+4*ε)*ρ) := by
    have hR : 6*ρ≤(6+4*ε)*ρ :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hρ
    have hT₀ : 0≤fixedTangentPivotCost ε Q := (by positivity : 0≤6*(1/(16*γ))).trans hT
    exact ((by ring : 36*((1/(16*γ))*ρ) = (6*(1/(16*γ)))*(6*ρ)).le).trans
      (mul_le_mul hT hR (by positivity) hT₀)
  have hLower := (mul_le_mul_of_nonneg_left hρCost (show (0:ℝ)≤36 by norm_num)).trans hh
  linarith only [hTest.tangent,hLower]

/-- The literal reference, saved angular labels, and first pivot
test cannot be combined in the small physical-angle regime used
by the quarter-sheet physical-basin proof. -/
theorem no_literal_mesh_near_small_physical_angle
    {s w a α γ τ δ ε ρ D ν : ℝ} {n : ℕ}
    (hs : 0<s) (hw : 0<w) (hWidths : s+w≤1) (ha : 0<a)
    (hγ : 0<γ) (hα : α∈diophantineAngles γ τ) (hδ : 0≤δ) (hε : 0<ε)
    (hρ : 0≤ρ) (hD : D≤ρ) (hν : |ν|≤δ) (hClose : |ν-α|≤D)
    (hShear : ∀ z∈fourierStrip a, ‖complexReferenceShear δ z‖≤ρ) :
    ¬NewtonFirstTwoPivotTests (newtonFiveWork s w 0 0) (3*s/4) ε ρ γ n := by
  have hShear₀ := hShear 0 (by simpa [fourierStrip] using ha)
  have hδρ : 2*δ≤ρ := by
    simpa only [complexReferenceShear,mul_zero,zero_mul,Complex.sin_zero,Complex.cos_zero,mul_one,norm_one,
      zero_add,norm_mul,Complex.norm_real,Real.norm_of_nonneg hδ,Complex.norm_two,one_mul,mul_comm] using hShear₀
  have hγα := diophantine_constant_le_abs_seed hα
  have hAbs : |α|≤|ν|+|ν-α| := by
    have h' := abs_sub ν (ν-α)
    rw [sub_sub_cancel] at h'
    exact h'
  have hγρ : γ≤2*ρ := by linarith only [hγα,hAbs,hδρ,hν,hClose,hD,hρ]
  have hsW : newtonFiveWork s w 0 0=s+w := by
    rw [newtonFiveWork,newtonWorkWidth_outer]
    simp [newtonMeshWidth]
  apply no_literal_first_two_pivot_of_diophantine_room _ _ hγ hε hρ hγρ <;>
    rw [hsW] <;> linarith only [hs,hw,hWidths]

theorem no_literal_tube_and_mesh_at_realized_small_angle
    {A : NewtonDeckAmbient} {s w a α γ τ L δ ε r C σ σ₂ ρ D : ℝ} {n : ℕ}
    (hs : 0<s) (hw : 0<w) (hsw : s+w≤1) (ha : 0<a)
    (hγ : 0<γ) (hα : α∈diophantineAngles γ τ) (hδ : 0≤δ) (hε : 0<ε)
    (tube : NewtonLiteralTubeData A a α L δ ε r C σ σ₂ ρ D)
    (K E move : ℕ→ℝ) {x : NewtonLimitState s} (Y : x.AnalyticRead)
    (hSeed : dist x (newtonActiveSeed s α)≤D)
    (hAngle : |Y.criticalAngleParameter|≤δ) :
    ¬NewtonLiteralMeshBudgets s w ε ρ C σ₂ D γ n K E move := by
  intro b
  have hν := (Y.critical_parameter_seed_error hSeed).2
  exact no_literal_mesh_near_small_physical_angle hs hw hsw ha hγ hα hδ hε
    tube.radius_nonneg tube.frameRoom hAngle hν tube.shear (b.firstTwo 0)

#print axioms literal_gap_cost_lower
#print axioms no_literal_mesh_near_small_physical_angle
#print axioms no_literal_tube_and_mesh_at_realized_small_angle

end
end CoupledNewtonData
end BasinCrisis
