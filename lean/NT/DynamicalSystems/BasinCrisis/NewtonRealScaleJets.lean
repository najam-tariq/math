import NT.DynamicalSystems.BasinCrisis.NewtonRealAxisJets
import NT.DynamicalSystems.BasinCrisis.InversePhaseJets

namespace BasinCrisis

open Function
noncomputable section

theorem newtonRealAxis_exp_sub_one {s : ℝ} (hs : 0 < s) {f : NewtonAnalytic s}
    (hf : NewtonStripReal f) :
    newtonRealAxis (newtonAnalyticExp f-1) = fun x => Real.exp (newtonRealAxis f x)-1 := by
  funext x
  rw [newtonRealAxis_apply hs,newtonRealAxis_apply hs]
  change ((newtonAnalyticExp f).val (stripRealPoint hs x)-1).re = _
  rw [newtonAnalyticExp_eval,Complex.sub_re,Complex.one_re,Complex.exp_re,
    newtonStripReal_value hs hf x,Real.cos_zero,mul_one]

/-- The scale error is already small on the complex strip. Apply
the real-axis Cauchy envelope to that error, not to the full scale. -/
theorem newtonRealAxis_exp_error_jets {s : ℝ} (hs : 0 < s) {f : NewtonAnalytic s}
    (hf : NewtonStripReal f) {D : ℝ} (hD : 0 ≤ D) (hD₁ : D ≤ 1) (hF : ‖f.val‖ ≤ D) (n : ℕ) :
    ContDiff ℝ n (fun x => Real.exp (newtonRealAxis f x)-1) ∧
    UniformChartJets (fun x => Real.exp (newtonRealAxis f x)-1) n (2*(newtonAxisJetFactor n s*D)) := by
  let g := newtonAnalyticExp f-1
  have hg : ‖g.val‖ ≤ 2*D := (BoundedContinuousFunction.norm_le (by positivity)).2 fun z => by
    change ‖(newtonAnalyticExp f).val z-1‖ ≤ _
    rw [newtonAnalyticExp_eval]
    have h := (f.val.norm_coe_le_norm z).trans hF
    exact (Complex.norm_exp_sub_one_le (h.trans hD₁)).trans (mul_le_mul_of_nonneg_left h (by norm_num))
  have ⟨hgc,hgj⟩ := newtonRealAxis_cauchy_jets n hs g
  rw [← newtonRealAxis_exp_sub_one hs hf]
  refine ⟨hgc,fun x j hj => (hgj x j hj).trans ?_⟩
  calc
    _ ≤ newtonAxisJetFactor n s*(2*D) :=
      mul_le_mul_of_nonneg_left hg ((zero_le_one : (0:ℝ)≤1).trans (newtonAxisJetFactor_one_le _ _))
    _ = _ := by ring

theorem newtonRealAxis_neg {s : ℝ} (hs : 0 < s) (f : NewtonAnalytic s) (x : ℝ) :
    newtonRealAxis (-f) x = -newtonRealAxis f x := by
  rw [newtonRealAxis_apply hs,newtonRealAxis_apply hs]
  rfl

namespace CoupledNewtonData

/-- The same continuation controls both the forward scale error
and its reciprocal, with the same strip constant as the phase
and height displacements. -/
theorem NewtonLimitState.AnalyticRead.real_axis_scale_bounds
    {s α D : ℝ} {x : NewtonLimitState s} (Y : x.AnalyticRead) (hs : 0 < s)
    (hr : x.Real) (hRoom : dist x (newtonActiveSeed s α) ≤ D) (hD₁ : D ≤ 1) (n : ℕ) :
    let u := newtonRealAxis Y.logScale
    let C := 2*(newtonAxisJetFactor n s*D)
    (ContDiff ℝ n (fun t => Real.exp (u t)-1) ∧ UniformChartJets (fun t => Real.exp (u t)-1) n C) ∧
    (ContDiff ℝ n (fun t => Real.exp (-u t)-1) ∧ UniformChartJets (fun t => Real.exp (-u t)-1) n C) := by
  have hu := (newtonActive_dist_components hRoom).2.2.1
  change ‖x.2.2.1-0‖ ≤ D at hu
  rw [sub_zero,← Y.scale] at hu
  have hD := (norm_nonneg _).trans hu
  have hf := Y.scale_real hr
  refine ⟨newtonRealAxis_exp_error_jets hs hf hD hD₁ hu n,?_⟩
  have hneg : ‖(-Y.logScale).val‖ ≤ D := by
    change ‖-Y.logScale.val‖ ≤ D
    simpa only [norm_neg] using hu
  simpa only [newtonRealAxis_neg hs] using
    newtonRealAxis_exp_error_jets hs (newtonStripReal_neg hf) hD hD₁ hneg n

#print axioms newtonRealAxis_exp_error_jets
#print axioms NewtonLimitState.AnalyticRead.real_axis_scale_bounds

end CoupledNewtonData
end
end BasinCrisis
