import NT.DynamicalSystems.AutonomousAttractor.ResponseProductLyapunovCharts

namespace AutonomousStrange.BaseProjective

open Filter Function Set MeasureTheory
open scoped Topology
noncomputable section

open ResponseTriangular

variable (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)
  {Q : ℕ→ℕ} (hQ : StrictMono Q) (c : ℝ) {B : ℝ} (hB : 0≤B)
  (hPulse : ∀ s, sectionPulse s≤B)
  (hR : ∀ x, |cosineRoof Q c x-1|≤(2*(B+1))⁻¹)

local notation "hRoof" => (fun x => roof_mem_of_close hB (hR x))
local notation "C" => productRoof p β i hQ c hB hR
local notation "P" => signedProjection p β i hQ c hRoof
local notation "G" => productToRoof p β i hQ c hB hPulse hR
local notation "F" => roofToProduct p β i hQ c hB hPulse hR
local notation "A" => signedRoofToProduct p β i Q c hB hPulse hR
local notation "T" => productTime p β i hQ c hB hPulse hR
local notation "γ" => completePassageTrajectory p β i hQ c hB hPulse hR
local notation "X" => periodicPassageVector p β i Q c
local notation "W₀" => normalizedProductInput p β i Q c

/-- The actual fixed-time map in flat coordinates, with the target chart
centered on the orbit. On overlaps all flat chart differentials are identities. -/
def productFlatTimeMap (z : ℝ×V) (t : ℝ) (w : ℝ×V) : ℝ×V :=
  (productChartInv (γ z t)).symm (T t (passageProject w))

local notation "M" => productFlatTimeMap p β i hQ c hB hPulse hR

theorem productFlatTimeMap_deriv_of_lift {z : ℝ×V} {t : ℝ} {H : ℝ×V→ℝ×V}
    {J : (ℝ×V)→L[ℝ] (ℝ×V)} (hH : HasFDerivAt H J z)
    (hRep : ∀ᶠ w : ℝ×V in 𝓝 z, T t (passageProject w)=passageProject (H w)) :
    HasFDerivAt (M z t) J z := by
  have he : passageProject (H z)=passageProject (γ z t) :=
    hRep.self_of_nhds.symm.trans (productTime_trajectory p β i hQ c hB hPulse hR z t)
  let H' (w : ℝ×V) := H w+(γ z t-H z)
  have hd : HasFDerivAt H' J z := hH.add_const _
  have hc : H' z=γ z t := by dsimp [H']; abel
  apply hd.congr_of_eventuallyEq
  have hBall : H' z ∈ Metric.ball (γ z t) (1/4) := by
    rw [hc]
    exact Metric.mem_ball_self (by norm_num)
  have hb : ∀ᶠ w : ℝ×V in 𝓝 z, H' w∈Metric.ball (γ z t) (1/4) :=
    hd.continuousAt.eventually_mem (Metric.isOpen_ball.mem_nhds hBall)
  filter_upwards [hb,hRep] with w hw hr
  unfold productFlatTimeMap
  rw [hr,← passageProject_translate_same he (H w)]
  exact (productChartInv (γ z t)).left_inv hw

set_option maxHeartbeats 700000 in
theorem productFlatTimeMap_upper (z : ℝ×V) :
    ∃ K : ℝ, 1≤K ∧ ∀ t : ℝ, 0 ≤ t →
      DifferentiableAt ℝ (M z t) z ∧ ‖fderiv ℝ (M z t) z‖ ≤ K *
        ‖returnClockDeriv p β i Q c (W₀ z).1
          (timeReturnCount p β i hQ c hRoof (W₀ z).1 (W₀ z).2 t)‖ := by
  obtain ⟨L,hL,hW,hAge,hRep⟩ := productInput_local_lift p β i hQ c hB hPulse hR z
  let q := (W₀ z).1
  let s := (W₀ z).2
  have hCenter : L z=(q,s) := hW
  rw [hCenter] at hAge
  let U := |q.2.2|+(1-responseChoiceRho i)⁻¹
  obtain ⟨K,hK,hBound⟩ := signedRoofToProduct_uniform_deriv_bound p β i hQ c hB hPulse hR U
  let E := fderiv ℝ L z
  have hdL : HasFDerivAt L E z := (hL.differentiableAt (by simp [chartSmoothOrder])).hasFDerivAt
  let K' := max 1 ‖E‖
  have hK' : 1≤K' := le_max_left _ _
  refine ⟨K*K',by nlinarith,fun t ht => ?_⟩
  let n := timeReturnCount p β i hQ c hRoof q s t
  let D := returnClockDeriv p β i Q c q n
  let H := fixedClockLift p β i Q c q n t
  let w := H (q,s)
  have hUnder : w.2∈Ico 0 (cosineRoof Q c w.1.1.2) :=
    fixedClockLift_normalized p β i hQ c hB hR q s t hAge.1 ht
  have hw : w.2∈Icc (0:ℝ) (3/2) := ⟨hUnder.1,hUnder.2.le.trans (hRoof w.1.1.2).2⟩
  have hu : |w.1.2.2|≤U := by
    change |(sectionIterLift p β i q n q).2.2|≤U
    rw [sectionIterLift_value]
    exact sectionOrbit_response_bounded p β i q n
  let J := fderiv ℝ A w
  have hdA : HasFDerivAt A J w :=
    ((signedRoofToProduct_contDiff p β i hQ c hB hPulse hR).differentiable
      (by simp [chartSmoothOrder]) w).hasFDerivAt
  have hdH : HasFDerivAt H D (q,s) := fixedClockLift_deriv p β i hQ c q n t s
  have hdHL : HasFDerivAt (H ∘ L) (D.comp E) z := by
    rw [← hCenter] at hdH
    exact hdH.comp z hdL
  have hd : HasFDerivAt (A ∘ H ∘ L) (J.comp (D.comp E)) z := by
    have hEq : w=(H ∘ L) z := by simp only [w,comp_apply,hCenter]
    rw [hEq] at hdA
    exact hdA.comp z hdHL
  have hBranch : ∀ᶠ v : ℝ×V in 𝓝 z, (C).topologicalTime t (P (L v))=P (H (L v)) := by
    have h : ∀ᶠ a : VT in 𝓝 (L z), (C).topologicalTime t (P a)=P (H a) := by
      rw [hCenter]
      exact signedTime_actual_fixedLift p β i hQ c hB hR q s t n
    exact hdL.continuousAt.eventually h
  have hOutput : ∀ᶠ v : ℝ×V in 𝓝 z, F (P (H (L v)))=passageProject (A (H (L v))) := by
    have h : ∀ᶠ a : VT in 𝓝 ((H ∘ L) z), F (P a)=passageProject (A a) := by
      simp only [comp_apply,hCenter]
      exact roofOutput_local_lift p β i hQ c hB hPulse hR w.1 w.2 hUnder
    exact hdHL.continuousAt.eventually h
  have hFull := productFlatTimeMap_deriv_of_lift p β i hQ c hB hPulse hR hd (by
    filter_upwards [hRep,hBranch,hOutput] with v hin hmid hout
    unfold productTime
    rw [hin,hmid]
    exact hout)
  refine ⟨hFull.differentiableAt,?_⟩
  rw [hFull.fderiv]
  change ‖J.comp (D.comp E)‖≤K*K'*‖D‖
  calc
    _ ≤ ‖J‖*‖D.comp E‖ := J.opNorm_comp_le _
    _ ≤ K*(‖D‖*K') := mul_le_mul (hBound w hu hw)
      ((D.opNorm_comp_le E).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)))
      (norm_nonneg _) ((by norm_num : (0:ℝ)≤1).trans hK)
    _ = _ := by ring

theorem passageVelocity_fst (z : ℝ×V) : (passageVelocity p β i z).1=1 := by
  let v := (passageUnlift p β i z).2
  have hz : passageLift p β i (z.1,v)=z := passageLift_unlift p β i z
  have h := (ContinuousLinearMap.fst ℝ ℝ V).hasFDerivAt.comp_hasDerivAt z.1
    (passageLift_hasDerivAt_phase p β i v z.1)
  change HasDerivAt (fun t : ℝ => t) (passageVelocity p β i (passageLift p β i (z.1,v))).1 z.1 at h
  rw [hz] at h
  exact h.unique (hasDerivAt_id z.1)

include hB hPulse hR in
theorem periodicPassageVector_norm_ge (z : ℝ×V) : (2/3:ℝ)≤‖X z‖ := by
  let w : ℝ×V := (Int.fract z.1,z.2)
  have hp := passageSpeed_pos p β i c hB hPulse hR w
  have hu : passageSpeed p β i Q c w≤3/2 :=
    (passageSpeed_bounds hB hPulse (hR (passageUnlift p β i w).2.1.2) w.1).2
  calc
    (2/3:ℝ) ≤ (passageSpeed p β i Q c w)⁻¹ := by
      rw [← one_div]
      apply (le_div_iff₀ hp).2
      nlinarith
    _ = ‖(X z).1‖ := by
      change (passageSpeed p β i Q c w)⁻¹ =
        ‖(passageSpeed p β i Q c w)⁻¹ * (passageVelocity p β i w).1‖
      rw [passageVelocity_fst,mul_one,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
    _ ≤ ‖X z‖ := by
      rw [Prod.norm_def]
      exact le_max_left _ _

theorem productFlatTimeMap_deriv_vector {z : ℝ×V} {t : ℝ} {J : (ℝ×V)→L[ℝ] (ℝ×V)}
    (hJ : HasFDerivAt (M z t) J z) : J (X z)=X (γ z t) := by
  have hz : γ z 0=z := completePassageTrajectory_zero p β i hQ c hB hPulse hR z
  have hc := completePassageTrajectory_deriv p β i hQ c hB hPulse hR z 0
  have hc' : HasDerivAt (γ z) (X z) 0 := by simpa only [hz] using hc
  have hSpace := hJ.comp_hasDerivAt_of_eq 0 hc' hz.symm
  let g (r : ℝ) := (productChartInv (γ z t)).symm (T r (passageProject z))
  have hTime : HasDerivAt g (X (γ z t)) t := by
    have h := productTime_deriv_flat_chart p β i hQ c hB hPulse hR z t
    dsimp only at h
    rw [productTime_trajectory,productVectorCoefficients_lift] at h
    exact h
  have hAdd : HasDerivAt (fun r : ℝ => t+r) 1 0 :=
    (hasDerivAt_id (0:ℝ)).const_add t
  have hComp : HasDerivAt (fun r : ℝ => g (t+r)) (X (γ z t)) 0 := by
    simpa only [add_zero,one_smul] using hTime.scomp_of_eq 0 hAdd (add_zero t).symm
  apply hSpace.unique (hComp.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_))
  letI := productFlowAction p β i hQ c hB hPulse hR
  have hAddTime : T (t+r) (passageProject z)=T t (T r (passageProject z)) :=
    add_vadd t r (passageProject z)
  change (productChartInv (γ z t)).symm (T t (passageProject (γ z r))) =
    (productChartInv (γ z t)).symm (T (t+r) (passageProject z))
  rw [hAddTime,productTime_trajectory p β i hQ c hB hPulse hR z r]

theorem productFlatTimeMap_lower {z : ℝ×V} {t : ℝ} {J : (ℝ×V)→L[ℝ] (ℝ×V)}
    (hJ : HasFDerivAt (M z t) J z) : (2/3:ℝ)/‖X z‖≤‖J‖ := by
  have hpos : 0<‖X z‖ := (by norm_num : (0:ℝ)<2/3).trans_le
    (periodicPassageVector_norm_ge p β i c hB hPulse hR z)
  apply (div_le_iff₀ hpos).2
  have hv := periodicPassageVector_norm_ge p β i c hB hPulse hR (γ z t)
  rw [← productFlatTimeMap_deriv_vector p β i hQ c hB hPulse hR hJ] at hv
  exact hv.trans (J.le_opNorm _)

/-- The top derivative growth exponent of the actual product flow is zero
in physical time at every point with a nonpositive limiting scalar fiber
exponent. The flat charts induce the same tangent norm at a point. -/
theorem productFlow_flat_lyapunov_zero (z : ℝ×V) {rate : ℝ} (hRate : rate≤0)
    (hFiber : Tendsto (fun n : ℕ =>
      Real.log (fiberJacobian p ((W₀ z).1.1.1:UnitAddCircle) n (W₀ z).1.2.1)/(n:ℝ)) atTop (𝓝 rate)) :
    Tendsto (fun t : ℝ => Real.log ‖fderiv ℝ (M z t) z‖/t) atTop (𝓝 0) := by
  let q := (W₀ z).1
  let s := (W₀ z).2
  let D (t : ℝ) := ‖returnClockDeriv p β i Q c q (timeReturnCount p β i hQ c hRoof q s t)‖
  let δ := (2/3:ℝ)/‖X z‖
  have hδ : 0<δ := div_pos (by norm_num) ((by norm_num : (0:ℝ)<2/3).trans_le
    (periodicPassageVector_norm_ge p β i c hB hPulse hR z))
  obtain ⟨K,hK,hUpper⟩ := productFlatTimeMap_upper p β i hQ c hB hPulse hR z
  have hK' : 0<K := zero_lt_one.trans_le hK
  have hD : Tendsto (fun t : ℝ => Real.log (D t)/t) atTop (𝓝 0) :=
    responseClock_branch_physical_rate_zero p β i hQ c hRoof q s hRate hFiber
  have hC (a : ℝ) : Tendsto (fun t : ℝ => a/t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hLimit : Tendsto (fun t : ℝ => Real.log K/t+Real.log (D t)/t) atTop (𝓝 0) := by
    simpa only [add_zero] using (hC (Real.log K)).add hD
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (hC (Real.log δ)) hLimit
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    have hJ := (hUpper t ht.le).1.hasFDerivAt
    exact div_le_div_of_nonneg_right
      (Real.log_le_log hδ (productFlatTimeMap_lower p β i hQ c hB hPulse hR hJ)) ht.le
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    obtain ⟨hd,hu⟩ := hUpper t ht.le
    have hl := productFlatTimeMap_lower p β i hQ c hB hPulse hR hd.hasFDerivAt
    have hp := hδ.trans_le hl
    have hPos : 0<K*D t := hp.trans_le hu
    have hD' : 0<D t := pos_of_mul_pos_right hPos hK'.le
    have hLog := Real.log_le_log hp hu
    change Real.log ‖fderiv ℝ (M z t) z‖ ≤ Real.log (K*D t) at hLog
    rw [Real.log_mul hK'.ne' hD'.ne'] at hLog
    rw [← add_div]
    exact div_le_div_of_nonneg_right hLog ht.le

/-- A supplied almost-everywhere split implies the flat product rate for
almost every base/fiber coordinate pair of the normalized section input,
uniformly over representatives, other coordinates, and starting heights. -/
theorem productFlow_flat_lyapunov_ae_section_of_split {L : ℝ} (hL : 0<L)
    (hSplit : ∀ᵐ θ ∂(volume : Measure UnitAddCircle), ∃ u s Ls, u≠0 ∧ s≠0 ∧
      wedge u s≠0 ∧ Ls<0 ∧ growthLimit p θ u L ∧ growthLimit p θ s Ls) :
    ∀ᵐ a ∂(volume : Measure UnitAddCircle).prod (volume : Measure ℝ),
      ∀ z : ℝ×V, ((W₀ z).1.1.1:UnitAddCircle)=a.1 → (W₀ z).1.2.1=a.2 →
        Tendsto (fun t : ℝ => Real.log ‖fderiv ℝ (M z t) z‖/t) atTop (𝓝 0) := by
  filter_upwards [fiber_exponent_ae_prod p hL hSplit] with a ha z hθ hx
  apply productFlow_flat_lyapunov_zero p β i hQ c hB hPulse hR z
    (show -2*L≤0 by linarith only [hL])
  simpa only [hθ,hx] using ha

#print axioms productFlatTimeMap_deriv_of_lift
#print axioms productFlatTimeMap_upper
#print axioms productFlatTimeMap_deriv_vector
#print axioms productFlatTimeMap_lower
#print axioms productFlow_flat_lyapunov_zero
#print axioms productFlow_flat_lyapunov_ae_section_of_split

end
end AutonomousStrange.BaseProjective
