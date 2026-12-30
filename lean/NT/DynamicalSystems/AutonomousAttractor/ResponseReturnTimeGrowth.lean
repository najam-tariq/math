import NT.DynamicalSystems.AutonomousAttractor.ResponseSectionLyapunov
import NT.DynamicalSystems.AutonomousAttractor.RoofReturnTimeDerivative

namespace AutonomousStrange.BaseProjective

open Function Filter Set
open scoped Topology
noncomputable section

open ResponseTriangular

abbrev VT := V × ℝ

def phiCLM : V →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp phaseCLM
def clockPhiCLM : VT →L[ℝ] ℝ := phiCLM.comp (ContinuousLinearMap.fst ℝ V ℝ)

/-- At fixed reference time equal to the n-th return time of q, the return
chart has the section iterate and subtracts the actual roof sum from height.
The chart expression allows signed height at the seam. -/
def returnClockLift (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)
    (Q : ℕ→ℕ) (c : ℝ) (q : V) (n : ℕ) (z : VT) : VT :=
  (sectionIterLift p β i q n z.1,
    z.2 - roofSum Q β c n z.1.1.2 + roofSum Q β c n q.1.2)

def returnClockDeriv (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)
    (Q : ℕ→ℕ) (c : ℝ) (q : V) (n : ℕ) : VT →L[ℝ] VT :=
  ((sectionIterDeriv p β i q n).comp (ContinuousLinearMap.fst ℝ V ℝ)).prod
    ((ContinuousLinearMap.snd ℝ V ℝ) - deriv (roofSum Q β c n) q.1.2 • clockPhiCLM)

theorem returnClockLift_deriv (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)
    {Q : ℕ→ℕ} (hQ : StrictMono Q) (c : ℝ) (q : V) (n : ℕ) (s : ℝ) :
    HasFDerivAt (returnClockLift p β i Q c q n) (returnClockDeriv p β i Q c q n) (q,s) := by
  have hS := (sectionIterLift_deriv p β i q n).comp (q,s)
    (ContinuousLinearMap.fst ℝ V ℝ).hasFDerivAt
  have h := roofSum_hasDerivAt hQ β c n q.1.2
  rw [← h.deriv] at h
  let D := deriv (roofSum Q β c n) q.1.2
  have he : (ContinuousLinearMap.toSpanSingleton ℝ D).comp clockPhiCLM = D • clockPhiCLM := by
    apply ContinuousLinearMap.ext
    intro z
    simp [ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,mul_comm]
  have hR : HasFDerivAt (fun z : VT => roofSum Q β c n z.1.1.2) (D • clockPhiCLM) (q,s) := by
    have hC := h.hasFDerivAt.comp (q,s) clockPhiCLM.hasFDerivAt
    change HasFDerivAt _ ((ContinuousLinearMap.toSpanSingleton ℝ D).comp clockPhiCLM) _ at hC
    rw [he] at hC
    exact hC
  exact hS.prodMk (((ContinuousLinearMap.snd ℝ V ℝ).hasFDerivAt.sub hR).add_const
    (roofSum Q β c n q.1.2))

theorem clockDeriv_norm_bounds (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)
    (Q : ℕ→ℕ) (c : ℝ) (q : V) (n : ℕ) :
    ‖sectionIterDeriv p β i q n‖≤‖returnClockDeriv p β i Q c q n‖ ∧
    ‖returnClockDeriv p β i Q c q n‖≤
      ‖sectionIterDeriv p β i q n‖+1+|deriv (roofSum Q β c n) q.1.2| := by
  let A := sectionIterDeriv p β i q n
  let D := returnClockDeriv p β i Q c q n
  let t := deriv (roofSum Q β c n) q.1.2
  have hEval (z : VT) : D z=(A z.1,z.2-t*z.1.1.2) := rfl
  constructor
  · apply A.opNorm_le_bound (norm_nonneg D)
    intro v
    have h := D.le_opNorm (v,0)
    rw [hEval,Prod.norm_def ((v,0):VT),norm_zero,max_eq_left (norm_nonneg v)] at h
    exact (le_max_left _ _).trans h
  · apply D.opNorm_le_bound (by positivity)
    intro z
    have hz₁ : ‖z.1‖≤‖z‖ := le_max_left _ _
    have hz₂ : |z.2|≤‖z‖ := le_max_right _ _
    have hφ : |z.1.1.2|≤‖z‖ :=
      ((le_max_right ‖z.1.1.1‖ ‖z.1.1.2‖).trans (le_max_left ‖z.1.1‖ ‖z.1.2‖)).trans hz₁
    rw [hEval,Prod.norm_def,max_le_iff]
    constructor
    · exact ((A.le_opNorm z.1).trans (mul_le_mul_of_nonneg_left hz₁ (norm_nonneg A))).trans
        (mul_le_mul_of_nonneg_right (by
          have := abs_nonneg t
          linarith) (norm_nonneg _))
    · rw [Real.norm_eq_abs]
      calc
        _ ≤ |z.2|+|t*z.1.1.2| := abs_sub _ _
        _ ≤ ‖z‖+|t| *‖z‖ := by
          rw [abs_mul]
          exact add_le_add hz₂ (mul_le_mul_of_nonneg_left hφ (abs_nonneg _))
        _ ≤ (‖A‖+1+|t|)*‖z‖ := by nlinarith only [mul_nonneg (norm_nonneg A) (norm_nonneg z)]

theorem sectionIterDeriv_norm_ge_one (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)
    (q : V) (n : ℕ) : 1≤‖sectionIterDeriv p β i q n‖ :=
  phase_lower_norm _ _ _ _ _ _

/-- Adding the roof-time shear to the iterated section derivative preserves
zero logarithmic growth. -/
theorem returnClock_log_rate_zero (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)
    {Q : ℕ→ℕ} (hQ : StrictMono Q) (c : ℝ) (q : V) {rate : ℝ} (hRate : rate≤0)
    (hFiber : Tendsto (fun n : ℕ => Real.log (fiberJacobian p (q.1.1:UnitAddCircle) n q.2.1)/(n:ℝ))
      atTop (𝓝 rate)) :
    Tendsto (fun n : ℕ => Real.log ‖returnClockDeriv p β i Q c q n‖/(n:ℝ)) atTop (𝓝 0) := by
  obtain ⟨C,hC,hDeriv⟩ := roofSum_deriv_linear hQ c
  let A n := ‖sectionIterDeriv p β i q n‖
  let D n := ‖returnClockDeriv p β i Q c q n‖
  have hA (n : ℕ) : 1≤A n := sectionIterDeriv_norm_ge_one p β i q n
  have hD (n : ℕ) : 1≤D n := (hA n).trans (clockDeriv_norm_bounds p β i Q c q n).1
  have hI (n : ℕ) : D n≤A n*(2+(n:ℝ)*C) := by
    have ht : |deriv (roofSum Q β c n) q.1.2| ≤ (n:ℝ)*C := by
      simpa only [mul_comm] using hDeriv β q.1.2 n
    have h := (clockDeriv_norm_bounds p β i Q c q n).2
    change D n ≤ A n+1+|deriv (roofSum Q β c n) q.1.2| at h
    nlinarith only [h,ht,hA n,mul_nonneg (sub_nonneg.mpr (hA n)) (show 0≤(n:ℝ)*C by positivity)]
  have hTwo : Tendsto (fun n : ℕ => Real.log (2+(n:ℝ)*C)/(n:ℝ)) atTop (𝓝 0) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat (Real.log 2)).add
      (tendsto_log_affine_div (C/2) (by positivity))
    rw [add_zero] at h
    apply h.congr
    intro n
    have hn : 0<1+(n:ℝ)*(C/2) := by positivity
    rw [show (2+(n:ℝ)*C)=2*(1+(n:ℝ)*(C/2)) by ring,
      Real.log_mul two_ne_zero hn.ne',add_div]
  have hUpper := (section_log_rate_zero p β i q hRate hFiber).add hTwo
  rw [add_zero] at hUpper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper
    (fun n => div_nonneg (Real.log_nonneg (hD n)) (Nat.cast_nonneg n)) ?_
  intro n
  have he : 0<2+(n:ℝ)*C := by positivity
  have hLog := Real.log_le_log (zero_lt_one.trans_le (hD n)) (hI n)
  rw [Real.log_mul (zero_lt_one.trans_le (hA n)).ne' he.ne'] at hLog
  simpa only [add_div] using div_le_div_of_nonneg_right hLog (Nat.cast_nonneg n)

/-- With uniformly positive roof, the same zero rate holds when measured
in physical time at returns, for this coordinate return map. -/
theorem returnClock_physical_rate_zero (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)
    {Q : ℕ→ℕ} (hQ : StrictMono Q) (c : ℝ) (hRoof : ∀ y, cosineRoof Q c y∈Icc (1/2:ℝ) (3/2))
    (q : V) {rate : ℝ} (hRate : rate≤0)
    (hFiber : Tendsto (fun n : ℕ => Real.log (fiberJacobian p (q.1.1:UnitAddCircle) n q.2.1)/(n:ℝ))
      atTop (𝓝 rate)) :
    Tendsto (fun n : ℕ => Real.log ‖returnClockDeriv p β i Q c q n‖ /
      roofSum Q β c n q.1.2) atTop (𝓝 0) := by
  have h := (returnClock_log_rate_zero p β i hQ c q hRate hFiber).const_mul 2
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · exact Eventually.of_forall fun n => div_nonneg
      (Real.log_nonneg ((sectionIterDeriv_norm_ge_one p β i q n).trans
        (clockDeriv_norm_bounds p β i Q c q n).1))
      ((show 0≤(n:ℝ)/2 by positivity).trans (roofSum_time_bounds hRoof β q.1.2 n).1)
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hl := Real.log_nonneg ((sectionIterDeriv_norm_ge_one p β i q n).trans
      (clockDeriv_norm_bounds p β i Q c q n).1)
    have hpos : (0:ℝ)<n := by exact_mod_cast hn
    exact (div_le_div_of_nonneg_left hl (half_pos hpos)
      (roofSum_time_bounds hRoof β q.1.2 n).1).trans_eq (by ring)

#print axioms returnClockLift_deriv
#print axioms clockDeriv_norm_bounds
#print axioms returnClock_log_rate_zero
#print axioms returnClock_physical_rate_zero

end
end AutonomousStrange.BaseProjective
