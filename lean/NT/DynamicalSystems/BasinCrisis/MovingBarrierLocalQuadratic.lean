import NT.DynamicalSystems.BasinCrisis.MovingBarrierAxisCurvature

namespace BasinCrisis

open Set Function Filter
open scoped Topology
noncomputable section

private theorem moving_barrier_fibre_second
    {R : ℝ×ℝ→ℝ} (hR : ContDiff ℝ 2 R) (θ z : ℝ) :
    deriv (deriv (fun x => R (x,θ))) z = sheetSecond R (z,θ) (1,0) (1,0) := by
  let e : ℝ×ℝ := (1,0)
  have hh (x : ℝ) : HasDerivAt (fun x : ℝ => (x,θ)) e x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x θ)
  have hD := hR.differentiable (by norm_num)
  have he : deriv (fun x => R (x,θ)) = fun x => fderiv ℝ R (x,θ) e :=
    funext fun x => ((hD (x,θ)).hasFDerivAt.comp_hasDerivAt x (hh x)).deriv
  have hdd := (hR.fderiv_right (m:=1) (by norm_num)).differentiable_one
  let P := ContinuousLinearMap.apply ℝ ℝ e
  have h := P.hasFDerivAt.comp_hasDerivAt z ((hdd (z,θ)).hasFDerivAt.comp_hasDerivAt z (hh z))
  rw [he]
  exact h.deriv

/-- A uniform strictly positive second derivative on the critical
axis gives a common strip of quadratic bottom residual for the
whole periodic phase circle. This avoids an assumption about the
sign of the second derivative at points away from the axis. -/
theorem moving_barrier_local_quadratic_of_axis_curvature
    {F : BarrierRealState→BarrierRealState} {α : ℝ}
    (hC : ContDiff ℝ 2 F) (hAxis : CriticalBarrierAxis F α)
    (hDeck : ∀ p, F (p+barrierPhaseUnit)=F p+barrierPhaseUnit)
    {l : ℝ→ℝ} (hl : ContDiff ℝ 2 l) (hPer : Periodic l 1)
    (hSlope : ∀ θ, movingBarrierMultiplier F θ*l (θ+α)=l θ+movingBarrierForcing F θ)
    {κ : ℝ} (hκ : 0 < κ)
    (hCurvature : ∀ θ, κ ≤ deriv (deriv (fun x => shiftedFeedbackHeight F (movingBarrierGraph l) x θ 0)) 0) :
    ∃ a : ℝ, 0 < a ∧ ∀ x θ, |x|≤a →
      κ/4*x^2 ≤ shiftedFeedbackHeight F (movingBarrierGraph l) x θ 0 := by
  let R (z : ℝ×ℝ) := shiftedFeedbackHeight F (movingBarrierGraph l) z.1 z.2 0
  let J := fun z : ℝ×ℝ => (z.1,z.2,(0:ℝ))
  have hJ : ContDiff ℝ 2 J := by unfold J; fun_prop
  have hR : ContDiff ℝ 2 R := by
    have hu := (barrierUnshift_contDiff (movingBarrierGraph_contDiff hl)).comp hJ
    have hf := hC.comp hu
    exact ((barrierShift_contDiff (movingBarrierGraph_contDiff hl)).comp hf).snd.snd
  let S (z : ℝ×ℝ) := sheetSecond R z (1,0) (1,0)
  have hS : Continuous S := by
    let P := (ContinuousLinearMap.apply ℝ ℝ ((1,0):ℝ×ℝ)).comp
      (ContinuousLinearMap.apply ℝ ((ℝ×ℝ)→L[ℝ]ℝ) ((1,0):ℝ×ℝ))
    exact P.continuous.comp ((hR.fderiv_right (m:=1) (by norm_num)).continuous_fderiv (by norm_num))
  let K : Set (ℝ×ℝ) := Icc (-1:ℝ) 1 ×ˢ Icc (0:ℝ) 1
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨ε,hε,hεb⟩ := Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous hS.continuousOn)
    (κ/2) (by positivity)
  let a := min 1 (ε/2)
  have ha : 0 < a := lt_min (by norm_num) (by positivity)
  have hKa : a ≤ 1 := min_le_left _ _
  have hεa : a < ε := (min_le_right _ _).trans_lt (by linarith)
  have hPeriodic (θ : ℝ) :
      (fun z => R (z,θ)) = fun z => R (z,Int.fract θ) := by
    funext z
    have hh := ((movingBarrierBottom_phase_periodic hDeck hPer z).int_mul ⌊θ⌋) (Int.fract θ)
    change R (z,Int.fract θ+(⌊θ⌋:ℤ)*1)=R (z,Int.fract θ) at hh
    simpa only [mul_one,Int.fract,sub_add_cancel] using hh
  have hSecond (θ z : ℝ) (hz : |z|≤a) :
      κ/2 ≤ deriv (deriv (fun x => R (x,θ))) z := by
    rw [hPeriodic θ,moving_barrier_fibre_second hR]
    let θ' := Int.fract θ
    have hθ' : θ' ∈ Icc (0:ℝ) 1 := ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
    have hz1 : z ∈ Icc (-1:ℝ) 1 := abs_le.mp (hz.trans hKa)
    have h0 : (0:ℝ) ∈ Icc (-1:ℝ) 1 := by constructor <;> norm_num
    have hzK : (z,θ') ∈ K := ⟨hz1,hθ'⟩
    have hz0K : ((0:ℝ),θ') ∈ K := ⟨h0,hθ'⟩
    have hd : dist (z,θ') (0,θ') < ε := by
      change max (dist z 0) (dist θ' θ') < ε
      rw [dist_self,Real.dist_eq,sub_zero,max_eq_left (abs_nonneg _)]
      exact hz.trans_lt hεa
    have hmargin := hεb (z,θ') hzK (0,θ') hz0K hd
    have hb := hCurvature θ'
    change κ ≤ deriv (deriv (fun x => R (x,θ'))) 0 at hb
    rw [moving_barrier_fibre_second hR] at hb
    change κ ≤ S (0,θ') at hb
    change κ/2 ≤ S (z,θ')
    rw [Real.dist_eq] at hmargin
    linarith [(abs_lt.mp hmargin).1]
  refine ⟨a,ha,fun z θ hz => ?_⟩
  have hRθ : ContDiff ℝ 2 (fun z => R (z,θ)) := hR.comp (contDiff_id.prodMk contDiff_const)
  have hD := hRθ.differentiable (by norm_num)
  have hDD := hRθ.differentiable_deriv_two
  have hzero := hAxis.bottom_double_zero (hl.differentiable (by norm_num)) hSlope θ
  have hquad := barrier_residual_quadratic (R:=fun z => R (z,θ))
    (D:=deriv (fun z => R (z,θ))) (E:=deriv (deriv (fun z => R (z,θ)))) (κ:=κ/2)
    ha.le hzero.1 hzero.2.deriv
    (fun y _ => (hD y).hasDerivAt) (fun y _ => (hDD y).hasDerivAt)
    (fun y hy => hSecond θ y (abs_le.mpr hy)) z (abs_le.mp hz)
  exact (by simpa only [show κ/2/2=κ/4 by ring] using hquad)

#print axioms moving_barrier_local_quadratic_of_axis_curvature

end
end BasinCrisis
