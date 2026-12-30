import Witness.LanfordExtendedCrossingSteps
import Witness.LanfordCrossingChordComplete
import Witness.LanfordWorkingShellReplay
import Witness.LanfordAdjacentPhase

namespace FeigenbaumTangency
open Set Function
open LanfordGrid
open LanfordGrid.ExtendedCrossing
noncomputable section

def lanfordExtendedCrossing : Set ℝ := Icc ((2057:ℝ)/5000) (5/12)

private theorem crossingMid_in : lanfordDepth32Mid∈lanfordExtendedCrossing := by
  norm_num [lanfordExtendedCrossing,lanfordDepth32Mid]

private theorem crossingMid_distance {s : ℝ} (hs : s∈lanfordExtendedCrossing) :
    |s-lanfordDepth32Mid|≤(1:ℝ)/375 := by
  obtain ⟨hl,hu⟩ := hs
  change 2057/5000 ≤ s at hl
  change s ≤ 5/12 at hu
  exact abs_le.mpr ⟨by linarith [hl,show lanfordDepth32Mid=(4140379991:ℝ)/10^10 from rfl],
    by linarith [hu,show lanfordDepth32Mid=(4140379991:ℝ)/10^10 from rfl]⟩

private theorem crossingExtended_sub : lanfordExtendedCrossing⊆Icc (0:ℝ) (5/12) :=
  Icc_subset_Icc_left (by norm_num)

private theorem extended_head :
    Point.weightedRow (vector 12) 0+(err 12:ℝ)/(LanfordGrid.unit:ℝ)<0 := by
  have h : 10*(vector 12).getD 0 0+err 12<0 := by decide +kernel
  have h' : 10*((vector 12).getD 0 0:ℝ)+(err 12:ℝ)<0 := by exact_mod_cast h
  change lanfordWeight (LanfordGrid.coeffs (vector 12) LanfordGrid.unit) 0+
    (err 12:ℝ)/(LanfordGrid.unit:ℝ)<0
  rw [lanfordWeight_zero,LanfordGrid.coeffs_apply,←mul_div_assoc,←add_div]
  exact div_neg_of_neg_of_pos h' unitR_pos

/-- Widen the existing midpoint itinerary using certified errors for
differences, anchored at the exact midpoint orbit. -/
theorem LanfordCertifiedPhaseGraph.extended_crossing_chords {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hN : lanfordWeightedNewton p=p) :
    ∀ j≤12, (∀ s∈lanfordExtendedCrossing, (tube j).Contains (g.orbit (j+20) s)) ∧
      ∀ x∈lanfordExtendedCrossing, ∀ y∈lanfordExtendedCrossing,
        ‖g.orbit (j+20) y-g.orbit (j+20) x-(y-x) • Point.weightedRow (vector j)‖≤
          ((err j:ℝ)/(LanfordGrid.unit:ℝ))*|y-x| := by
  let R := fun j => (err j:ℝ)/(LanfordGrid.unit:ℝ)
  let V := fun j => Point.weightedRow (vector j)
  let U := fun j s => g.orbit (j+20) s
  let mid := lanfordDepth32Mid
  have hNear : ∀ j≤12, ‖U j mid-(tube j).center‖≤
      (LanfordGrid.Depth32.Path.middle.radius (j+12):ℝ)/(LanfordGrid.unit:ℝ) := by
    intro j hj
    have hB := (g.broad_seed_preparation hp hN).2
    have hS : Icc lanfordDepth32Low lanfordDepth32High⊆Icc (0:ℝ) lanfordDepth32High :=
      Icc_subset_Icc_left (by norm_num [lanfordDepth32Low])
    have hMid : mid∈Icc lanfordDepth32Low lanfordDepth32High := by
      norm_num [mid,lanfordDepth32Low,lanfordDepth32High,lanfordDepth32Mid]
    have hT := lanford_depth32_middle_tube_for_seed g.seed (fun s hs => (hB s (hS hs)).2.2) hMid
    have ht := hT.error (j+12) (by omega)
    change ‖(lanfordWeightedReturn^[j+20]) (g.seed mid)-
      LanfordGrid.Depth32.Path.middle.center (j+12)‖≤_
    rw [show j+20=j+12+8 by omega,iterate_add_apply]
    exact ht
  have hRadius (j : ℕ) (hj : j≤12) :
      ((1:ℝ)/375)*(‖V j‖+R j)+
        (LanfordGrid.Depth32.Path.middle.radius (j+12):ℝ)/(LanfordGrid.unit:ℝ)≤
      ((tube j).error:ℝ)/(LanfordGrid.unit:ℝ) := by
    have hWeight := Ball.weightedSize_sound (Ball.exact_sound (vector j))
    change ‖V j‖≤_ at hWeight
    have hBudget : ((Ball.exact (vector j)).weightedSize:ℝ)+(err j:ℝ)+
        375*(LanfordGrid.Depth32.Path.middle.radius (j+12):ℝ)≤375*(rad j:ℝ) := by
      exact_mod_cast extended_margin j hj
    change _ ≤ (rad j:ℝ)/(LanfordGrid.unit:ℝ)
    have hh := div_le_div_of_nonneg_right hBudget unitR_pos.le
    simp only [add_div,mul_div_assoc] at hh
    dsimp only [R]
    linarith only [hWeight,hh]
  have hContain (j : ℕ) (hj : j≤12)
      (hChord : ∀ x∈lanfordExtendedCrossing, ∀ y∈lanfordExtendedCrossing,
        ‖U j y-U j x-(y-x) • V j‖≤R j*|y-x|) (s : ℝ) (hs : s∈lanfordExtendedCrossing) :
      (tube j).Contains (U j s) := by
    have hC := hChord mid crossingMid_in s hs
    have h₀ := norm_sub_le_norm_sub_add_norm_sub (U j s) (U j mid) (tube j).center
    have h₁ := norm_sub_le_norm_sub_add_norm_sub (U j s-U j mid) ((s-mid) • V j) 0
    rw [sub_zero,sub_zero,norm_smul,Real.norm_eq_abs] at h₁
    have hR : 0≤R j := by
      have hh := hChord mid crossingMid_in (5/12) (by norm_num [lanfordExtendedCrossing])
      have hP : 0 ≤ R j*|(5:ℝ)/12-mid| := (norm_nonneg _).trans hh
      exact nonneg_of_mul_nonneg_left hP
        (abs_pos.mpr (by norm_num [mid,lanfordDepth32Mid]))
    have hh := mul_le_mul_of_nonneg_left (crossingMid_distance hs) (add_nonneg (norm_nonneg (V j)) hR)
    unfold ForwardGridTube.Contains
    nlinarith only [h₀,h₁,hC,hNear j hj,hRadius j hj,hh]
  have hStart (x y : ℝ) (hx : x∈lanfordExtendedCrossing) (hy : y∈lanfordExtendedCrossing)
      (hxy : x<y) : ‖U 0 y-U 0 x-(y-x) • V 0‖≤R 0*(y-x) := by
    have he := g.prefix_twenty_chord_extended hp hN (crossingExtended_sub hx) (crossingExtended_sub hy) hxy 20 le_rfl
    have hb := (Rat.cast_le (K:=ℝ)).2 lanfordChordBudget_twenty
    norm_num at hb
    have hA := he.trans (mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hxy.le))
    have hv : vector 0=LanfordGrid.CrossingChord.vector 0 := by decide +kernel
    have hq : R 0=(8:ℝ)/10^11 := by
      have h : err 0=8*(10:ℤ)^61 := by decide +kernel
      dsimp only [R]
      rw [h]
      norm_num [LanfordGrid.unit]
    rw [hq]
    change ‖g.orbit 20 y-g.orbit 20 x-(y-x) • Point.weightedRow (vector 0)‖≤_
    rw [hv]
    have h := norm_sub_le_norm_sub_add_norm_sub (g.orbit 20 y-g.orbit 20 x)
      ((y-x) • lanfordChordDirection 20) ((y-x) • Point.weightedRow (LanfordGrid.CrossingChord.vector 0))
    rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hxy)] at h
    have hR := mul_le_mul_of_nonneg_left crossing_entryVector_error (sub_nonneg.mpr hxy.le)
    linarith only [h,hA,hR]
  have hOrbit (j : ℕ) (s : ℝ) : U (j+1) s=lanfordWeightedReturn (U j s) := by
    dsimp only [U]
    rw [show j+1+20=j+20+1 by omega]
    exact iterate_succ_apply' lanfordWeightedReturn (j+20) (g.seed s)
  intro j hj
  induction j with
  | zero =>
    have hh (x : ℝ) (hx : x∈lanfordExtendedCrossing) (y : ℝ) (hy : y∈lanfordExtendedCrossing) :
        ‖U 0 y-U 0 x-(y-x) • V 0‖≤R 0*|y-x| := by
      rcases lt_trichotomy x y with h | rfl | h
      · rw [abs_of_pos (sub_pos.mpr h)]
        exact hStart x y hx hy h
      · simp
      · have hNeg : U 0 y-U 0 x-(y-x) • V 0 = -(U 0 x-U 0 y-(x-y) • V 0) := by
          rw [show y-x=-(x-y) by ring,neg_smul]
          abel
        rw [hNeg,norm_neg,abs_of_neg (sub_neg.mpr h),neg_sub]
        exact hStart y x hy hx h
    exact ⟨hContain 0 hj hh,hh⟩
  | succ j ih =>
    have hj' : j<12 := by omega
    obtain ⟨hh,hc⟩ := ih hj'.le
    obtain ⟨E,hStep,hBudget⟩ := extended_crossing_steps j hj'
    have hC {q : WienerCoeffs} (hq : q∈Metric.closedBall (tube j).center
        (((tube j).error:ℝ)/(LanfordGrid.unit:ℝ))) : (tube j).Contains q := by
      simpa only [ForwardGridTube.Contains,Metric.mem_closedBall,dist_eq_norm] using hq
    have hs (x y : ℝ) (hx : x∈lanfordExtendedCrossing) (hy : y∈lanfordExtendedCrossing) :
        ‖U (j+1) y-U (j+1) x-(y-x) • V (j+1)‖≤R (j+1)*|y-x| := by
      rw [hOrbit j y,hOrbit j x]
      have h := lanford_return_chord_step
        (fun q hq => (hStep q (hC hq)).1)
        (fun q hq => (hStep q (hC hq)).2.1)
        (fun q hq => (hStep q (hC hq)).2.2)
        (show U j x∈Metric.closedBall (tube j).center _ from
          Metric.mem_closedBall.mpr (by simpa only [dist_eq_norm] using hh x hx))
        (show U j y∈Metric.closedBall (tube j).center _ from
          Metric.mem_closedBall.mpr (by simpa only [dist_eq_norm] using hh y hy))
        (hc x hx y hy)
      exact h.trans (mul_le_mul_of_nonneg_right hBudget (abs_nonneg _))
    have hPair := fun x hx y hy => hs x y hx hy
    exact ⟨hContain (j+1) hj hPair,hPair⟩

/-- The computed sign of the secant is uniform on the extended interval. -/
theorem LanfordCertifiedPhaseGraph.extended_endpoint_strictMono {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hN : lanfordWeightedNewton p=p) :
    StrictMonoOn (fun s => lanfordRealCoeffMap (g.orbit 32 s) 1) lanfordExtendedCrossing := by
  apply strictMonoOn_endpoint_of_chord extended_head
  intro x hx y hy hxy
  have h := (g.extended_crossing_chords hp hN 12 le_rfl).2 x hx y hy
  rw [abs_of_pos (sub_pos.mpr hxy),show (12:ℕ)+20=32 by decide] at h
  exact h

theorem LanfordCertifiedPhaseGraph.extended_reference_windows {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hN : lanfordWeightedNewton p=p) :
    ∀ n<32, ∀ s∈lanfordExtendedCrossing, let H := lanfordRealCoeffMap (g.orbit n s)
      H 1<0 ∧ StrictOldReturnWindow H ∧
        EqOn (normalizedRealReturn H) (lanfordRealCoeffMap (g.orbit (n+1) s)) (Icc (-1:ℝ) 1) := by
  intro n hn s hs
  let q := g.orbit n s
  have hQ (D : LanfordForwardDomain (lanfordUnweight q)) :
      EqOn (normalizedRealReturn (lanfordRealCoeffMap q))
        (lanfordRealCoeffMap (g.orbit (n+1) s)) (Icc (-1:ℝ) 1) := by
    intro y hy
    have hh := lanfordWeightedReturn_real_intertwines_forward D (abs_le.mpr hy)
    change normalizedRealReturn (lanfordRealCoeffMap q) y=
      lanfordRealCoeffMap ((lanfordWeightedReturn^[n+1]) (g.seed s)) y
    rw [iterate_succ_apply']
    exact hh.symm
  by_cases h20 : n≤20
  · have hP := lanford_prefix_twenty g hp hN s (crossingExtended_sub hs) n h20
    exact ⟨hP.2.2.trans_lt (by norm_num),lanford_strict_real_window_of_ball hP.2.1,
      hQ (lanfordUnweight_domain_of_weighted_dist hP.2.1).forwardDomain⟩
  · let j := n-20
    have hj : j<12 := by dsimp only [j]; omega
    have hEq : j+20=n := by dsimp only [j]; omega
    have hC : (tube j).Contains q := by
      have h := (g.extended_crossing_chords hp hN j hj.le).1 s hs
      rwa [hEq] at h
    have hG := extended_guards j hj
    have hW := (tube j).wide_strict_windows hC hG (extended_upper j hj)
    exact ⟨hW.1,hW.2,hQ ((tube j).domain_at hC hG)⟩

/-- There is no limiting endpoint zero in the entire extension used at
the next-depth edge. -/
theorem LanfordCertifiedPhaseGraph.next_bracket_extension_positive {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hN : lanfordWeightedNewton p=p) :
    ∀ s ∈ Icc lanfordDepth32High (5/12),
      (1:ℝ)/10^8≤lanfordRealCoeffMap (g.orbit 32 s) 1 := by
  have hl : lanfordDepth32High∈lanfordExtendedCrossing := by
    norm_num [lanfordExtendedCrossing,lanfordDepth32High]
  have hSub : Icc lanfordDepth32High (5/12)⊆lanfordExtendedCrossing :=
    Icc_subset_Icc_left (by norm_num [lanfordDepth32High])
  intro s hs
  exact (lanford_phase_certified_depth32_bracket hp hN g).2.2.2.2.1.trans
    ((g.extended_endpoint_strictMono hp hN).monotoneOn hl (hSub hs) hs.1)

#print axioms LanfordCertifiedPhaseGraph.extended_crossing_chords
#print axioms LanfordCertifiedPhaseGraph.extended_endpoint_strictMono
#print axioms LanfordCertifiedPhaseGraph.extended_reference_windows
#print axioms LanfordCertifiedPhaseGraph.next_bracket_extension_positive

end
end FeigenbaumTangency
