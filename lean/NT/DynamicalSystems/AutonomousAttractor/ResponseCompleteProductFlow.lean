import NT.DynamicalSystems.AutonomousAttractor.ResponseCompleteTrajectories

namespace AutonomousStrange.BaseProjective

open Filter Function Set
open scoped Topology Manifold
noncomputable section

open ResponseTriangular

variable (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)
  {Q : ℕ→ℕ} (hQ : StrictMono Q) (c : ℝ) {B : ℝ} (hB : 0≤B)
  (hPulse : ∀ s, sectionPulse s≤B)
  (hR : ∀ x, |cosineRoof Q c x-1|≤(2*(B+1))⁻¹)

local notation "C" => liftedReturnClock p β i hQ c hB hR

def initialSectionLift (z : ℝ×V) : V := isoLiftBackward p β i (Int.fract z.1) z.2

def initialPassageAge (z : ℝ×V) : ℝ :=
  passageTime (cosineRoof Q c (initialSectionLift p β i z).1.2) (Int.fract z.1)

/-- A complete real trajectory from any lifted initial point. -/
def completePassageTrajectory (z : ℝ×V) : ℝ→ℝ×V :=
  concatenatePassages p β i hQ c hB hPulse hR
    (initialSectionLift p β i z) (initialPassageAge p β i (Q := Q) c z) ⌊z.1⌋

theorem completePassageTrajectory_zero (z : ℝ×V) :
    completePassageTrajectory p β i hQ c hB hPulse hR z 0=z := by
  let x := initialSectionLift p β i z
  let a := initialPassageAge p β i (Q := Q) c z
  let s := Int.fract z.1
  have hm := passageTime_strictMono hB hPulse (hR x.1.2)
  have hl : 0≤a := by
    have h := hm.monotone (Int.fract_nonneg z.1)
    rw [passageTime_zero] at h
    exact h
  have hu : a<(C).roof x := by
    have h := hm (Int.fract_lt_one z.1)
    rw [passageTime_one] at h
    exact h
  have hn : (C).indexAt x (a+0)=0 := (C).indexAt_eq x (a+0) 0
    (by rwa [RoofClock.height_zero,add_zero])
    (by rwa [show (0:ℤ)+1=1 from rfl,RoofClock.height_one,add_zero])
  change concatenatePassages p β i hQ c hB hPulse hR x a ⌊z.1⌋ 0=z
  rw [concatenatePassages_at_index p β i hQ c hB hPulse hR x a ⌊z.1⌋ hn,
    RoofClock.iterate_zero,RoofClock.height_zero,add_zero,sub_zero]
  have he := passageSolution_at_phase p β i Q c hB hPulse hR x s
  change passageSolution p β i Q c hB hPulse hR x a=passageLift p β i (s,x) at he
  rw [add_zero,he]
  have hV : isoLiftForward p β i s x=z.2 := isoLiftForward_backward p β i s z.2
  apply Prod.ext
  · change Int.fract z.1 + (⌊z.1⌋:ℝ)=z.1
    rw [Int.fract]
    ring
  · change isoLiftForward p β i s x+0=z.2
    rw [add_zero,hV]

theorem completePassageTrajectory_deriv (z : ℝ×V) (t : ℝ) :
    HasDerivAt (completePassageTrajectory p β i hQ c hB hPulse hR z)
      (periodicPassageVector p β i Q c (completePassageTrajectory p β i hQ c hB hPulse hR z t)) t :=
  concatenatePassages_hasDerivAt p β i hQ c hB hPulse hR _ _ _ t

include hQ hB hPulse hR in
/-- Every initial point of the prescribed product has a trajectory for all
real times. In the flat chart at its current point the velocity equals the
global product-field coefficients, including at every return seam. -/
theorem product_complete_trajectory (z : ProductPhaseSpace) :
    ∃ γ : ℝ→ℝ×V, passageProject (γ 0)=z ∧
      ∀ t, HasDerivAt (fun r => (productChartInv (γ t)).symm (passageProject (γ r)))
        (productVectorCoefficients p β i Q c (passageProject (γ t))) t := by
  let w := productRepresentative z
  let γ := completePassageTrajectory p β i hQ c hB hPulse hR w
  refine ⟨γ,?_,?_⟩
  · change passageProject (completePassageTrajectory p β i hQ c hB hPulse hR w 0)=z
    rw [completePassageTrajectory_zero,productRepresentative_projects]
  · intro t
    have h := completePassageTrajectory_deriv p β i hQ c hB hPulse hR w t
    rw [productVectorCoefficients_lift]
    apply h.congr_of_eventuallyEq
    have hn : ∀ᶠ r : ℝ in 𝓝 t, γ r∈Metric.ball (γ t) (1/4) :=
      h.continuousAt.eventually_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num)))
    filter_upwards [hn] with r hr
    exact (productChartInv (γ t)).left_inv hr

theorem completePassageTrajectory_from_section (v : V) :
    completePassageTrajectory p β i hQ c hB hPulse hR (0,v) =
      concatenatePassages p β i hQ c hB hPulse hR v 0 0 := by
  have hi := isoLiftBackward_forward p β i 0 v
  rw [isoLiftForward_collar_left p β i (by norm_num : (0:ℝ)≤1/3)] at hi
  simp only [completePassageTrajectory,initialSectionLift,initialPassageAge,Int.fract_zero,
    hi,passageTime_zero,Int.floor_zero]

/-- The complete trajectory from the section has the original base return,
and its first positive section hit is exactly the prescribed roof time. -/
theorem completePassageTrajectory_first_return (v : V) :
    let R := cosineRoof Q c v.1.2
    (∀ t : ℝ, 0<t → t<R →
      (passageProject (completePassageTrajectory p β i hQ c hB hPulse hR (0,v) t)).2≠0) ∧
    passageProject (completePassageTrajectory p β i hQ c hB hPulse hR (0,v) R) =
      (sectionReturn p β i (reduceSection v),0) := by
  let R := cosineRoof Q c v.1.2
  have hOne : (C).height v 1=R := (C).height_one v
  constructor
  · intro t ht hr
    have hn : (C).indexAt v (0+t)=0 := (C).indexAt_eq v (0+t) 0
      (by rw [RoofClock.height_zero,zero_add]; exact ht.le)
      (by rw [show (0:ℤ)+1=1 from rfl,hOne,zero_add]; exact hr)
    rw [completePassageTrajectory_from_section,
      concatenatePassages_at_index p β i hQ c hB hPulse hR v 0 0 hn,RoofClock.iterate_zero,
      RoofClock.height_zero,zero_add,sub_zero]
    have hShift (z : ℝ×V) : shiftPhase 0 z=z := by
      unfold shiftPhase
      rw [Int.cast_zero]
      exact add_zero _
    rw [hShift,zero_add]
    exact passageSolution_no_early_section p β i Q c hB hPulse hR v t ht hr
  · have nOne : (C).indexAt v (0+R)=1 := by
      apply (C).indexAt_eq v (0+R) 1
      · rw [zero_add,hOne]
      · rw [zero_add,RoofClock.height_succ,hOne]
        exact lt_add_of_pos_right _ ((C).lower_pos.trans_le ((C).lower_le _))
    have hv : (C).iterate 1 v=liftedSectionReturn p β i v := by
      simpa only [zero_add,RoofClock.iterate_zero] using
        liftedReturnClock_iterate_succ p β i hQ c hB hR v 0
    change passageProject (completePassageTrajectory p β i hQ c hB hPulse hR (0,v) R) = _
    rw [completePassageTrajectory_from_section,
      concatenatePassages_at_index p β i hQ c hB hPulse hR v 0 0 nOne,hv,hOne,show 0+R-R=0 by ring,
      passageSolution_left_elapsed p β i Q c hB hPulse hR _ (by norm_num : (0:ℝ)≤1/3)]
    have hShift : shiftPhase (0+1) ((0:ℝ),liftedSectionReturn p β i v) =
        ((1:ℝ),liftedSectionReturn p β i v) := by
      apply Prod.ext
      · change 0+((0+1:ℤ):ℝ)=1
        norm_num
      · change liftedSectionReturn p β i v+0=_
        exact add_zero _
    rw [hShift]
    apply Prod.ext
    · exact liftedSectionReturn_projects p β i v
    · change ((1:ℝ):UnitAddCircle)=0
      simpa only [Int.cast_one] using BaseSine.coe_int_circle 1

/-- An open interval of positive coefficients works for the complete
product realization, uniformly in the section parameters and the selected
response. The required size depends only on the chosen roof sequence. -/
theorem product_realization_interval {q : ℕ→ℕ} (hq : StrictMono q) :
    ∃ ε>0, ∀ d∈Ioo (0:ℝ) ε, ∀ (p₀ : Parameter) (β₀ : ℝ) (i₀ : SmoothResponseChoice),
      letI : ChartedSpace (ℝ×V) ProductPhaseSpace := productPhaseChartedSpace
      ContMDiff (𝓘(ℝ,ℝ×V)) (𝓘(ℝ,ℝ×V)) chartSmoothOrder (productVectorCoefficients p₀ β₀ i₀ q d) ∧
        ∀ z : ProductPhaseSpace, ∃ γ : ℝ→ℝ×V, passageProject (γ 0)=z ∧
          ∀ t, HasDerivAt (fun r => (productChartInv (γ t)).symm (passageProject (γ r)))
            (productVectorCoefficients p₀ β₀ i₀ q d (passageProject (γ t))) t := by
  obtain ⟨B₀,hB₀,hP₀⟩ := sectionPulse_bounded
  let W := ∑' k, clockWeight q k
  have hW : 0≤W := tsum_nonneg fun _ => (weight_pos _ _).le
  let D := (2*(B₀+1))⁻¹
  have hD : 0<D := by unfold D; positivity
  refine ⟨D/(W+1),by positivity,?_⟩
  intro d hd p₀ β₀ i₀
  have hClose (x : ℝ) : |cosineRoof q d x-1|≤(2*(B₀+1))⁻¹ := calc
    _ ≤ |d| * W := cosineRoof_abs_sub_one hq d x
    _ ≤ (D/(W+1))*W := by rw [abs_of_pos hd.1]; exact mul_le_mul_of_nonneg_right hd.2.le hW
    _ ≤ (D/(W+1))*(W+1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
    _ = D := div_mul_cancel₀ _ (by positivity)
  exact ⟨productVectorCoefficients_contMDiff p₀ β₀ i₀ hq d hB₀ hP₀ hClose,
    product_complete_trajectory p₀ β₀ i₀ hq d hB₀ hP₀ hClose⟩

#print axioms completePassageTrajectory_zero
#print axioms completePassageTrajectory_deriv
#print axioms product_complete_trajectory
#print axioms completePassageTrajectory_first_return
#print axioms product_realization_interval

end
end AutonomousStrange.BaseProjective
