import NT.DynamicalSystems.BasinCrisis.MovingBarrierCriticalTrapping

namespace BasinCrisis

open Set Filter Metric Real
open scoped Topology
noncomputable section

/-- With slope and first phase derivative both bounded by (K e),
the four trapping budgets can be checked at a common error (e). -/
structure MovingBarrierTrappingBudgets
    (ε η D B M c K r e : ℝ) : Prop where
  shift : K*e ≤ 1
  far : e+(2+ε*D)*(K*e) ≤ ε*η*(1-Real.cos ((2*Real.pi)*r))/2
  top : e+(2+ε*D)*(K*e) < ε*(radial highTop-2*η)
  vertical : e+(K*e+K*e)*e < 1-ε*D
  curved :
    let C := 2*Real.pi
    let a := K*e
    let S := M+B*C*a
    0 < ε*η*C^2/2-e-2*M*a-B*C*a-(C*B^2+S)*a-2*B^2*a-(B*r)*(c*B^2+a*S)

/-- Choose the near-edge radius first from the uniform second-slope
bound, then a single jet error threshold handles the near edge,
its complement, the upper edge, and vertical monotonicity. -/
theorem exists_movingBarrier_trapping_budgets {ε η ρ D B M c K : ℝ}
    (param : GoodParameters ε η ρ) (hεD : ε*D < 1)
    (hB : 0 ≤ B) (hM : 0 ≤ M) (hc : 0 ≤ c) (hK : 0 ≤ K) :
    ∃ r e₀ : ℝ, 0 < r ∧ r ≤ 1/6 ∧ 0 < e₀ ∧
      ∀ e∈Icc 0 e₀, MovingBarrierTrappingBudgets ε η D B M c K r e := by
  let C := 2*Real.pi
  let κ := ε*η*C^2/2
  let Z := B*c*B^2
  have hC : 0 < C := by dsimp [C]; positivity
  have hκ : 0 < κ := by dsimp [κ]; positivity [param.positive_step,param.positive_forcing]
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  let r := min (1/6) (κ/(4*(1+Z)))
  have hr : 0 < r := lt_min (by norm_num) (by positivity)
  have hr₁ : r ≤ 1/6 := min_le_left _ _
  have hfar := (criticalReferenceLiftHeight_far_margin param.positive_step param.positive_forcing
    hr (hr₁.trans (by norm_num))).1
  have hloss : B*r*(c*B^2) ≤ κ/4 := by
    calc
      _ = r*Z := by dsimp [Z]; ring
      _ ≤ r*(1+Z) := mul_le_mul_of_nonneg_left (by linarith) hr.le
      _ ≤ (κ/(4*(1+Z)))*(1+Z) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = κ/4 := by field_simp [show 1+Z≠0 by linarith]
  let f (e : ℝ) := e+(2+ε*D)*(K*e)
  let v (e : ℝ) := e+(K*e+K*e)*e
  let s (e : ℝ) := M+B*C*(K*e)
  let z (e : ℝ) := κ-e-2*M*(K*e)-B*C*(K*e)-(C*B^2+s e)*(K*e)-
    2*B^2*(K*e)-(B*r)*(c*B^2+(K*e)*s e)
  let goalset : Set ℝ := {e | K*e < 1 ∧ f e < ε*η*(1-Real.cos (C*r))/2 ∧
    f e < ε*(radial highTop-2*η) ∧ v e < 1-ε*D ∧ 0 < z e}
  have hf : Continuous f := by unfold f; fun_prop
  have hv : Continuous v := by unfold v; fun_prop
  have hz : Continuous z := by unfold z s; fun_prop
  have hOpen : IsOpen goalset := by
    exact (isOpen_lt (continuous_const.mul continuous_id) continuous_const).inter
      ((isOpen_lt hf continuous_const).inter
        ((isOpen_lt hf continuous_const).inter
          ((isOpen_lt hv continuous_const).inter (isOpen_lt continuous_const hz))))
  have h0 : (0:ℝ)∈goalset := by
    have hZ0 : z 0=κ-B*r*(c*B^2) := by unfold z; ring
    change K*0<1 ∧ f 0<ε*η*(1-Real.cos (C*r))/2 ∧ f 0<ε*(radial highTop-2*η) ∧
      v 0<1-ε*D ∧ 0<z 0
    simp only [f,v,mul_zero,add_zero,hZ0]
    exact ⟨by norm_num,by linarith [hfar],criticalReferenceLiftHeight_top_margin_pos param,
      sub_pos.mpr hεD,by linarith⟩
  obtain ⟨ε₀,hε₀,hs⟩ := Metric.mem_nhds_iff.mp (hOpen.mem_nhds h0)
  refine ⟨r,ε₀/2,hr,hr₁,by positivity,fun e he => ?_⟩
  have he' : e∈ball (0:ℝ) ε₀ := by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg he.1]
    exact he.2.trans_lt (by linarith)
  obtain ⟨h1,h2,h3,h4,h5⟩ := hs he'
  exact ⟨h1.le,h2.le,h3,h4,h5⟩

#print axioms exists_movingBarrier_trapping_budgets

end
end BasinCrisis
