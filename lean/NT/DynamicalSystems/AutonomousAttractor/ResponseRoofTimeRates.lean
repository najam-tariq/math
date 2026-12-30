import NT.DynamicalSystems.AutonomousAttractor.ResponseRoofTimeCharts

namespace AutonomousStrange.BaseProjective

open Filter Set
open scoped Topology
noncomputable section

open ResponseTriangular

section Clock
variable (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)
  {Q : ℕ→ℕ} (hQ : StrictMono Q) (c : ℝ) (hRoof : ∀ x, cosineRoof Q c x ∈ Icc (1/2:ℝ) (3/2))

local notation "C" => responseRoofClock p β i hQ c hRoof

def timeReturnCount (q : V) (s t : ℝ) : ℕ :=
  ((C).indexAt (reduceSection q) (s + t)).toNat

theorem le_responseClock_index_of_height_le (q : V) (u : ℝ) (m : ℤ)
    (hm : (C).height (reduceSection q) m≤u) :
    m≤(C).indexAt (reduceSection q) u := by
  by_contra! h
  have hL := ((C).height_strictMono (reduceSection q)).monotone (by omega :
    (C).indexAt (reduceSection q) u + 1 ≤ m)
  exact (not_le_of_gt ((C).indexAt_spec (reduceSection q) u).2) (hL.trans hm)

/-- The number of roof crossings tends to infinity with actual elapsed time. -/
theorem timeReturnCount_tendsto (q : V) (s : ℝ) :
    Tendsto (fun t : ℝ => timeReturnCount p β i hQ c hRoof q s t) atTop atTop := by
  rw [tendsto_atTop]
  intro m
  filter_upwards [eventually_ge_atTop ((C).height (reduceSection q) (m:ℤ)-s)] with t ht
  have h := le_responseClock_index_of_height_le p β i hQ c hRoof q (s + t) (m:ℤ)
    (by linarith only [ht])
  unfold timeReturnCount
  omega

theorem indexAt_nonneg_of_time (q : V) (u : ℝ) (hu : 0≤u) :
    0≤(C).indexAt (reduceSection q) u :=
  le_responseClock_index_of_height_le p β i hQ c hRoof q u 0 (by rwa [RoofClock.height_zero])

/-- The derivative used in the elapsed-time rate is the derivative of a
local lift of the actual time map whenever its endpoint avoids the seam. -/
theorem responseClock_regular_time_deriv (q : V) (s t : ℝ)
    (hs : 0<s) (hIn : s<(C).roof (reduceSection q)) (ht : 0 ≤ s + t)
    (hReg : (C).height (reduceSection q) ((C).indexAt (reduceSection q) (s + t)) < s + t) :
    ∃ L : VT→VT, HasFDerivAt L
        (returnClockDeriv p β i Q c q (timeReturnCount p β i hQ c hRoof q s t)) (q,s) ∧
      ∀ᶠ v : VT in 𝓝 (q,s), InRoof (C).roof (reduceClock v) ∧
        (C).move t (reduceClock v)=reduceClock (L v) := by
  let n := timeReturnCount p β i hQ c hRoof q s t
  have he : (n:ℤ)=(C).indexAt (reduceSection q) (s + t) :=
    Int.toNat_of_nonneg (indexAt_nonneg_of_time p β i hQ c hRoof q (s + t) ht)
  have hLo : (C).height (reduceSection q) (n:ℤ)<s + t := he.symm ▸ hReg
  have hHi : s + t<(C).height (reduceSection q) ((n:ℤ) + 1) := by
    rw [he]
    exact ((C).indexAt_spec (reduceSection q) (s + t)).2
  exact responseClock_move_deriv_interior p β i hQ c hRoof q n t s hs hIn hLo hHi

/-- The local fixed-time branch derivatives have zero logarithmic growth
versus elapsed time, with the index chosen by the actual clock. The value
at a crossing is the selected branch extension, not a differentiability
claim about the half-open strip at a seam. -/
theorem responseClock_branch_physical_rate_zero (q : V) (s : ℝ)
    {rate : ℝ} (hRate : rate≤0)
    (hFiber : Tendsto (fun n : ℕ =>
      Real.log (fiberJacobian p (q.1.1:UnitAddCircle) n q.2.1)/(n:ℝ)) atTop (𝓝 rate)) :
    Tendsto (fun t : ℝ =>
      Real.log ‖returnClockDeriv p β i Q c q (timeReturnCount p β i hQ c hRoof q s t)‖/t)
      atTop (𝓝 0) := by
  let k (t : ℝ) := timeReturnCount p β i hQ c hRoof q s t
  let D (n : ℕ) := ‖returnClockDeriv p β i Q c q n‖
  have hT : Tendsto k atTop atTop := timeReturnCount_tendsto p β i hQ c hRoof q s
  have h := ((returnClock_log_rate_zero p β i hQ c q hRate hFiber).comp hT).const_mul 4
  rw [mul_zero] at h
  have hD (n : ℕ) : 1≤D n := (sectionIterDeriv_norm_ge_one p β i q n).trans
    (clockDeriv_norm_bounds p β i Q c q n).1
  change Tendsto (fun t : ℝ => Real.log (D (k t))/t) atTop (𝓝 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact div_nonneg (Real.log_nonneg (hD (k t))) ht
  · filter_upwards [hT.eventually_gt_atTop 0,eventually_ge_atTop s,eventually_ge_atTop (-s)]
      with t hk hs ht
    have hpos : (0:ℝ)<k t := by exact_mod_cast hk
    have h₀ : 0 ≤ s + t := by linarith only [ht]
    have he : ((k t : ℕ):ℤ)=(C).indexAt (reduceSection q) (s + t) :=
      Int.toNat_of_nonneg (indexAt_nonneg_of_time p β i hQ c hRoof q (s + t) h₀)
    have hS := ((C).indexAt_spec (reduceSection q) (s + t)).1
    rw [← he,responseClock_height_nat] at hS
    have hLower := (roofSum_time_bounds hRoof β q.1.2 (k t)).1
    have hdt : (k t:ℝ)/4 ≤ t := by linarith only [hS,hLower,hs]
    have hpos' : (0:ℝ)<(k t:ℝ)/4 := by positivity
    have hLog := Real.log_nonneg (hD (k t))
    refine (div_le_div_of_nonneg_left hLog hpos' hdt).trans_eq ?_
    change Real.log (D (k t))/((k t:ℝ)/4)=4*(Real.log (D (k t))/(k t:ℝ))
    ring

end Clock

#print axioms timeReturnCount_tendsto
#print axioms responseClock_regular_time_deriv
#print axioms responseClock_branch_physical_rate_zero

end
end AutonomousStrange.BaseProjective
