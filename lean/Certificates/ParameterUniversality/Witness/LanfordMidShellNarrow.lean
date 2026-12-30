import Witness.LanfordMidShellPhysical
import Witness.LanfordMidShellPoint16
import Witness.LanfordMidShellPoint17
import Witness.LanfordMidShellPoint18
import Witness.LanfordMidShellPoint19
import Witness.LanfordMidShellPoint20
import Witness.LanfordMidShellPoint21
import Witness.LanfordMidShellPoint22
import Witness.LanfordMidShellPoint23
import Witness.LanfordMidShellPoint24
import Witness.LanfordMidShellPoint25
import Witness.LanfordMidShellPoint26
import Witness.LanfordMidShellPoint27
import Witness.LanfordMidShellPoint28
import Witness.LanfordMidShellPoint29
import Witness.LanfordMidShellPoint30
import Witness.LanfordMidShellPoint31

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology
noncomputable section
open LanfordGrid LanfordGrid.MidShellPoint

def lanfordMidShellNarrowInterval : Set ℝ :=
  Icc ((11:ℝ)/50-1/2000000) ((11:ℝ)/50+1/2000000)

namespace LanfordGrid.MidShellPoint

/-- Radii for a narrower cell using only the verified central orbit. -/
def narrowRadii : List ℤ :=
  [222056668020829485905592226760033397394575329465143372209, 1332340308108311457503942983825736723428068848588472603994, 7994045574805749187370340109893073137428571688671720350364, 47964277174990310996201896999845276894862554928762698128934, 287785710672483099293498774870483848316655755688305795717044, 1726714311657424636030695758168742433182838373031154187240254, 10360287666960338709240466174249702884730621365468045096392474, 62161760789273994017023697198123708793235899299934385369629354, 372970599522060685727767129843625471657986621364584992799179364, 2237823924309156029258203111816896749503737846234348583175548794, 13426943872809286757008043577176499183156259416174436623354888114, 80561672476936750328993462975773490931455903794154933027128879944, 483370278004892957768056714998703702724742661171834865866401625574, 2900221898300406565329781199975267765020153901658735093922573486824, 17401333845005026972336790977120714763398064406528325893956673806134, 104408013641891262483269545820589295742461575222214748180662498711644, 626448088357225766600244887542053882315587425864569210588212638559274]

def narrowRad (j : ℕ) := narrowRadii.getD j 0

theorem narrow_rad_le (j : ℕ) (hj : j ≤ 16) : narrowRad j ≤ rad j := by
  interval_cases j <;> decide +kernel

theorem narrow_points (j : ℕ) (hj : j < 16) : ∃ cap,
    Point.StepCheck cap (center j) (center (j+1)) ∧
      6*narrowRad j+10*(Point.value cap (center j)).radius ≤ narrowRad (j+1) := by
  interval_cases j
  · refine ⟨38,Step16.checkedPoint,?_⟩
    have hR : (Point.value 38 (center 0)).radius=29998333454207038962326553633906061687179761237074 := Step16.value_radius
    rw [hR]; decide +kernel
  · refine ⟨36,Step17.checkedPoint,?_⟩
    have hR : (Point.value 36 (center 1)).radius=372615588044234668220693865279686015859714088472640 := Step17.value_radius
    rw [hR]; decide +kernel
  · refine ⟨36,Step18.checkedPoint,?_⟩
    have hR : (Point.value 36 (center 2)).radius=372615581587197985634048683807029112479673237602675 := Step18.value_radius
    rw [hR]; decide +kernel
  · refine ⟨34,Step19.checkedPoint,?_⟩
    have hR : (Point.value 34 (center 3)).radius=4762254123331628739287141218694748042611572960694344 := Step19.value_radius
    rw [hR]; decide +kernel
  · refine ⟨34,Step20.checkedPoint,?_⟩
    have hR : (Point.value 34 (center 4)).radius=4762252604026970310894583934328290383890131941293799 := Step20.value_radius
    rw [hR]; decide +kernel
  · refine ⟨32,Step21.checkedPoint,?_⟩
    have hR : (Point.value 32 (center 5)).radius=179701579089305629162523724828563359112728111997295095 := Step21.value_radius
    rw [hR]; decide +kernel
  · refine ⟨30,Step22.checkedPoint,?_⟩
    have hR : (Point.value 30 (center 6)).radius=3478751196176158090015262549148485217110712611479127451 := Step22.value_radius
    rw [hR]; decide +kernel
  · refine ⟨30,Step23.checkedPoint,?_⟩
    have hR : (Point.value 30 (center 7)).radius=3478641672162562494665488321889857122556497868058140324 := Step23.value_radius
    rw [hR]; decide +kernel
  · refine ⟨28,Step24.checkedPoint,?_⟩
    have hR : (Point.value 28 (center 8)).radius=32717679191489160033275514391955581811804683862638047261 := Step24.value_radius
    rw [hR]; decide +kernel
  · refine ⟨28,Step25.checkedPoint,?_⟩
    have hR : (Point.value 28 (center 9)).radius=32695435058145882490627511868613383233876834512430159535 := Step25.value_radius
    rw [hR]; decide +kernel
  · refine ⟨26,Step26.checkedPoint,?_⟩
    have hR : (Point.value 26 (center 10)).radius=924008102978694520151271449583251834729710831328699955126 := Step26.value_radius
    rw [hR]; decide +kernel
  · refine ⟨24,Step27.checkedPoint,?_⟩
    have hR : (Point.value 24 (center 11)).radius=24314327245579409593714406275713600723840690526770362834591 := Step27.value_radius
    rw [hR]; decide +kernel
  · refine ⟨24,Step28.checkedPoint,?_⟩
    have hR : (Point.value 24 (center 12)).radius=23027104881872144090998304554867169793462772589872416373338 := Step28.value_radius
    rw [hR]; decide +kernel
  · refine ⟨22,Step29.checkedPoint,?_⟩
    have hR : (Point.value 22 (center 13)).radius=245520258758035810377726910817327714099657591533042123288519 := Step29.value_radius
    rw [hR]; decide +kernel
  · refine ⟨20,Step30.checkedPoint,?_⟩
    have hR : (Point.value 20 (center 14)).radius=1057186110064924879995786500716207318878304479281692245587484 := Step30.value_radius
    rw [hR]; decide +kernel
  · refine ⟨18,Step31.checkedPoint,?_⟩
    have hR : (Point.value 18 (center 15)).radius=650587819170062761261851810786081797453128072150423764628941 := Step31.value_radius
    rw [hR]; decide +kernel

theorem narrow_inside (j : ℕ) (hj : j < 11) :
    Metric.closedBall (tube j).center ((rad j:ℝ)/(unit:ℝ)) ⊆
      Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) := by
  apply Point.tube_inside_of_check
  interval_cases j <;> decide +kernel

theorem narrow_entry {p : WienerCoeffs} (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hNewton : lanfordWeightedNewton p=p) {x : ℝ} (hx : |x|≤(1:ℝ)/2000000) :
    ‖g.orbit 16 ((11:ℝ)/50+x)-(tube 0).center‖≤(narrowRad 0:ℝ)/(unit:ℝ) := by
  have he := mid_shell_entry g hp hNewton x (hx.trans (by norm_num))
  have hV := Ball.weightedSize_sound (Ball.exact_sound (vector 0))
  change ‖Point.weightedRow (vector 0)‖ ≤ _ at hV
  have hT := mul_le_mul hx hV (norm_nonneg _) (by norm_num)
  have hS := norm_sub_le_norm_sub_add_norm_sub (g.orbit 16 ((11:ℝ)/50+x))
    (Point.weightedRow (center 0)+x • Point.weightedRow (vector 0)) (tube 0).center
  change ‖g.orbit 16 ((11:ℝ)/50+x)-(tube 0).center‖≤
    ‖g.orbit 16 ((11:ℝ)/50+x)-(Point.weightedRow (center 0)+x • Point.weightedRow (vector 0))‖+
      ‖Point.weightedRow (center 0)+x • Point.weightedRow (vector 0)-Point.weightedRow (center 0)‖ at hS
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs] at hS
  have hInt : (2000000:ℤ)*error 0+(Ball.exact (vector 0)).weightedSize ≤ 2000000*narrowRad 0 := by
    decide +kernel
  have hR : (2000000:ℝ)*(error 0:ℝ)+((Ball.exact (vector 0)).weightedSize:ℝ)≤
      2000000*(narrowRad 0:ℝ) := by exact_mod_cast hInt
  have hV' := div_le_div_of_nonneg_right hR
    (mul_pos (by norm_num : (0:ℝ) < 2000000) unitR_pos).le
  rw [show (unit:ℝ)=(10:ℝ)^72 by norm_num [unit]] at hV' hT he ⊢
  norm_num at hV' hT he ⊢
  exact hS.trans (by linarith only [hV',hT,he])

/-- The usual ball replay gives a narrower, unconditional sign cell
once the same five exterior operator bounds have been checked. -/
theorem narrow_reference_of_late_bounds {p : WienerCoeffs} (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hNewton : lanfordWeightedNewton p=p)
    (hLate : ∀ j < 16, 11 ≤ j → (tube j).Guards ∧ ∀ k < 16, (tube j).columnSize k ≤ 6*unit) :
    (∀ n < 32, ∀ s∈lanfordMidShellNarrowInterval,
      let H := lanfordRealCoeffMap (g.orbit n s)
      H 1 < 0 ∧ StrictOldReturnWindow H ∧
        EqOn (normalizedRealReturn H) (lanfordRealCoeffMap (g.orbit (n+1) s)) (Icc (-1:ℝ) 1)) ∧
    ∀ s∈lanfordMidShellNarrowInterval,
      let H := lanfordRealCoeffMap (g.orbit 32 s)
      H 1∈Ioo (-1:ℝ) 0 ∧ H (H 1)∈Ioo (0:ℝ) 1 ∧ (H^[4]) 0 < 0 := by
  have hLocal (j : ℕ) (hj : j < 16) (q : WienerCoeffs) (hq : (tube j).Contains q) :
      LanfordForwardDomain (lanfordUnweight q) ∧ ‖fderiv ℝ lanfordWeightedReturn q‖ ≤ 6 ∧
      lanfordRealCoeffMap q 1 < 0 ∧ StrictOldReturnWindow (lanfordRealCoeffMap q) := by
    by_cases h : j < 11
    · have hqB := narrow_inside j h (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hq))
      have hd := lanfordUnweight_domain_of_weighted_dist hqB
      refine ⟨hd.forwardDomain,?_,(Point.endpoint_negative_of_inside hqB).trans_lt (by norm_num),
        lanford_strict_real_window_of_ball hqB⟩
      rw [(lanfordWeightedReturn_hasFDerivAt hd).fderiv]
      exact lanfordReturn_derivative_norm_le_six hqB
    · obtain ⟨hG,hCol⟩ := hLate j hj (le_of_not_gt h)
      have hs := ((tube j).scales_lower hq hG).1
      have hN : lanfordRealCoeffMap q 1 < 0 := by
        rw [lanfordRealCoeffMap_endpoint]
        change (29:ℝ)/100 ≤ lanfordUnweight q 0-1 at hs
        rw [lanfordUnweight_zero] at hs
        linarith only [hs]
      have hUpper : lanfordWienerScale (lanfordUnweight q)≤(1:ℝ)/2 := by
        have hd := (abs_le.mp ((tube j).scale_difference hq)).2
        have hN : (10:ℝ)*((tube j).a:ℝ)+((tube j).error:ℝ) ≤ 5*(unit:ℝ) := by
          exact_mod_cast mid_shell_scale_upper j hj
        have hh := div_le_div_of_nonneg_right hN unitR_pos.le
        rw [add_div,mul_div_assoc,mul_div_cancel_right₀ _ unitR_pos.ne'] at hh
        linarith only [hd,hh]
      exact ⟨(tube j).domain hq hG,(tube j).opNorm_le hq hG (by decide) hCol,hN,
        lanford_forward_strict_real_window hs hUpper (Ball.guard_norm ((tube j).input_sound hq) hG.outer)⟩
  have hWide (j : ℕ) (hj : j ≤ 16) :
      (narrowRad j:ℝ)/(unit:ℝ)≤(rad j:ℝ)/(unit:ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast narrow_rad_le j hj) unitR_pos.le
  have hTube (s : ℝ) (hs : s∈lanfordMidShellNarrowInterval) :
      LanfordForwardTube (g.orbit 16 s) (fun j => (tube j).center)
        (fun j => (narrowRad j:ℝ)/(unit:ℝ)) 16 := by
    have hx : |s-(11:ℝ)/50|≤(1:ℝ)/2000000 := abs_le.mpr (by
      change (11:ℝ)/50-1/2000000 ≤ s ∧ s≤(11:ℝ)/50+1/2000000 at hs
      constructor <;> linarith only [hs.1,hs.2])
    have he := narrow_entry g hp hNewton hx
    rw [show (11:ℝ)/50+(s-11/50)=s by ring] at he
    refine ⟨he,fun j hj => ?_⟩
    obtain ⟨cap,ht,hB⟩ := narrow_points j hj
    have hHere (q : WienerCoeffs)
        (hq : q∈Metric.closedBall (tube j).center ((narrowRad j:ℝ)/(unit:ℝ))) :
        (tube j).Contains q := by
      have hr := Metric.mem_closedBall.mp hq
      rw [dist_eq_norm] at hr
      exact hr.trans (hWide j hj.le)
    refine ⟨6,10*((Point.value cap (center j)).radius:ℝ)/(unit:ℝ),
      ⟨fun q hq => (hLocal j hj q (hHere q hq)).1,
        fun q hq => (hLocal j hj q (hHere q hq)).2.1,ht.residual_to cap,?_,by norm_num⟩⟩
    rw [←mul_div_assoc,←add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hB) unitR_pos.le
  have hContains (s : ℝ) (hs : s∈lanfordMidShellNarrowInterval) (j : ℕ) (hj : j ≤ 16) :
      (tube j).Contains (g.orbit (j+16) s) := by
    have h := (hTube s hs).error j hj
    exact (by simpa only [LanfordCertifiedPhaseGraph.orbit,iterate_add_apply] using h :
      ‖g.orbit (j+16) s-(tube j).center‖≤(narrowRad j:ℝ)/(unit:ℝ)).trans (hWide j hj)
  refine ⟨?_,?_⟩
  · intro n hn s hs
    let q := g.orbit n s
    have hRange : s∈Icc (0:ℝ) lanfordDepth32High := by
      change (11:ℝ)/50-1/2000000 ≤ s ∧ s≤(11:ℝ)/50+1/2000000 at hs
      exact ⟨(by norm_num : (0:ℝ) ≤ 11/50-1/2000000).trans hs.1,
        hs.2.trans (by norm_num [lanfordDepth32High])⟩
    have hInter (D : LanfordForwardDomain (lanfordUnweight q)) :
        EqOn (normalizedRealReturn (lanfordRealCoeffMap q))
          (lanfordRealCoeffMap (g.orbit (n+1) s)) (Icc (-1:ℝ) 1) := by
      intro z hz
      have hh := lanfordWeightedReturn_real_intertwines_forward D (abs_le.mpr hz)
      change normalizedRealReturn (lanfordRealCoeffMap q) z=
        lanfordRealCoeffMap ((lanfordWeightedReturn^[n+1]) (g.seed s)) z
      rw [iterate_succ_apply']
      exact hh.symm
    by_cases hsmall : n ≤ 16
    · have hB := (g.broad_seed_preparation hp hNewton).2
      have hP := lanford_depth32_prefix_sixteen g.seed (Subset.rfl : Icc (0:ℝ) lanfordDepth32High ⊆ _)
        (fun s hs => (hB s hs).2.2) s hRange n hsmall
      have hq : q∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) := hP.2.1
      exact ⟨hP.2.2.trans_lt (by norm_num),lanford_strict_real_window_of_ball hq,
        hInter (lanfordUnweight_domain_of_weighted_dist hq).forwardDomain⟩
    · let j := n-16
      have hj : j < 16 := by dsimp only [j]; omega
      have hh := hContains s hs j hj.le
      rw [show j+16=n by dsimp only [j]; omega] at hh
      have H := hLocal j hj q hh
      exact ⟨H.2.2.1,H.2.2.2,hInter H.1⟩
  · intro s hs
    exact (tube 16).rawFourNegative_sound (hContains s hs 16 le_rfl) mid_shell_terminal_test

theorem exists_lanford_narrow_mid_shell_physical_exclusion
    (hLate : ∀ j < 16, 11 ≤ j → (tube j).Guards ∧ ∀ k < 16, (tube j).columnSize k ≤ 6*unit) :
    ∃ (lam : ℝ) (A : ℝ → ℝ),
      (4669201609101:ℝ)/10^12 ≤ lam ∧ lam ≤ (4669201609105:ℝ)/10^12 ∧
      ∀ᶠ eps in 𝓝[>] (0:ℝ), ∃ pStar ∈ Ioo (0:ℝ) 1, ∃ (f : ℝ → ℝ) (critical cutoff : ℝ),
        AppendixAShape f critical cutoff ∧
        ∀ᶠ n : ℕ in atTop, ∀ d : ℝ, |d|=1 → ∀ s ∈ lanfordMidShellNarrowInterval,
          let p := physicalParameter pStar eps (d*A s*((Real.sqrt lam)⁻¹)^n)
          p∈Ioo 0 1 ∧ ¬ IsPeriodicPt (fun x => p*f x) (2^(n+34)) critical := by
  refine exists_lanford_physical_exclusion_of_reference (I:=lanfordMidShellNarrowInterval)
    isCompact_Icc ?_ (fun g hp hN => narrow_reference_of_late_bounds g hp hN hLate)
  intro x hx
  exact ⟨(by norm_num : (0:ℝ) < 11/50-1/2000000).trans_le hx.1,
    hx.2.trans (by norm_num [lanfordDepth32High])⟩

#print axioms narrow_points
#print axioms narrow_entry
#print axioms narrow_reference_of_late_bounds
#print axioms exists_lanford_narrow_mid_shell_physical_exclusion

end LanfordGrid.MidShellPoint
end
end FeigenbaumTangency
