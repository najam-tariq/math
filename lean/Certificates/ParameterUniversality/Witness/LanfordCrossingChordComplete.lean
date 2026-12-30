import Witness.LanfordChordPrefix
import Witness.LanfordCrossingChordSteps

namespace FeigenbaumTangency
open Set Function
open LanfordGrid LanfordGrid.CrossingChord

noncomputable section

private def entryScale : ℚ := -(10:ℚ)/(((eigenScale:ℚ)/(LanfordGrid.unit:ℚ))^12)
private def entryBall : Ball := (Ball.exact eigenRow).scale 60 entryScale.num entryScale.den

theorem crossing_entryVector_error :
    ‖lanfordChordDirection 20-Point.weightedRow (vector 0)‖≤(1:ℝ)/10^11 := by
  have hd : (0:ℤ)<(entryScale.den:ℤ) := by exact_mod_cast entryScale.den_pos
  have h := Ball.scale_sound 60 entryScale.num hd (Ball.exact_sound eigenRow)
  have he : (entryScale.num:ℝ)/(entryScale.den:ℤ)=(entryScale:ℝ) := by
    have hh := congrArg (Rat.cast : ℚ→ℝ) (Rat.num_div_den entryScale)
    simpa only [Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,Int.cast_natCast] using hh
  rw [he] at h
  change ‖(entryScale:ℝ) • coeffs eigenRow LanfordGrid.unit-coeffs entryBall.center LanfordGrid.unit‖≤_ at h
  have hRow : entryBall.center=vector 0 := by decide +kernel
  have hCast : (entryScale:ℝ)=lanfordChordScale 20 := by
    have hμ : trialLambda ≠ 0 := ne_of_gt (by linarith only [trialLambda_bounds.1])
    have hP : trialLambda^32=trialLambda^20*trialLambda^12 := pow_add _ 20 12
    unfold entryScale lanfordChordScale
    push_cast
    change -(10:ℝ)/trialLambda^12 = (-10/trialLambda^32)*trialLambda^20
    rw [hP]
    field_simp
  have hh := (lanfordWeight_norm_for_modulus _).trans
    (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤10))
  rw [lanfordWeight_sub_for_modulus,lanfordWeight_smul,hCast,hRow] at hh
  refine hh.trans ?_
  have hr : 10*entryBall.radius≤(10:ℤ)^61 := by decide +kernel
  have hrr : (10:ℝ)*(entryBall.radius:ℝ)≤(10:ℝ)^61 := by exact_mod_cast hr
  change 10*((entryBall.radius:ℝ)/(LanfordGrid.unit:ℝ))≤_
  rw [←mul_div_assoc]
  exact (div_le_div_of_nonneg_right hrr unitR_pos.le).trans_eq (by norm_num [LanfordGrid.unit])

private theorem crossing_err_zero :
    (err 0:ℝ)/(LanfordGrid.unit:ℝ)=(8:ℝ)/10^11 := by
  have h : err 0=8*(10:ℤ)^61 := by decide +kernel
  rw [h]
  norm_num [LanfordGrid.unit]

private theorem crossing_final_head :
    Point.weightedRow (vector 12) 0+(err 12:ℝ)/(LanfordGrid.unit:ℝ)<0 := by
  have h : 10*(vector 12).getD 0 0+err 12<0 := by decide +kernel
  have h' : 10*((vector 12).getD 0 0:ℝ)+(err 12:ℝ)<0 := by exact_mod_cast h
  change lanfordWeight (coeffs (vector 12) LanfordGrid.unit) 0+(err 12:ℝ)/(LanfordGrid.unit:ℝ)<0
  rw [lanfordWeight_zero,coeffs_apply]
  rw [←mul_div_assoc,←add_div]
  exact div_neg_of_neg_of_pos h' (by norm_num [LanfordGrid.unit])

/-- The entire exact forward profile has a strictly increasing
endpoint across the original depth-32 bracket. -/
theorem LanfordCertifiedPhaseGraph.depth32_endpoint_strictMono {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hN : lanfordWeightedNewton p=p) :
    StrictMonoOn (fun s => lanfordRealCoeffMap (g.orbit 32 s) 1)
      (Icc lanfordDepth32Low lanfordDepth32High) := by
  apply strictMonoOn_endpoint_of_chord crossing_final_head
  intro x hx y hy hxy
  have hI : Icc lanfordDepth32Low lanfordDepth32High⊆Icc (0:ℝ) lanfordDepth32High :=
    Icc_subset_Icc_left (by norm_num [lanfordDepth32Low])
  have hB := (g.broad_seed_preparation hp hN).2
  have hIn (s : ℝ) (hs : s∈Icc lanfordDepth32Low lanfordDepth32High) (j : ℕ) (hj : j<12) :
      (tube j).Contains (g.orbit (j+20) s) := by
    have hT := lanford_depth32_middle_tube_for_seed g.seed
      (fun t ht => (hB t (hI ht)).2.2) hs
    have ht := hT.error (j+12) (by omega)
    change ‖(lanfordWeightedReturn^[j+20]) (g.seed s)-
      LanfordGrid.Depth32.Path.middle.center (j+12)‖ ≤ _
    rw [show j+20=j+12+8 by omega,iterate_add_apply]
    exact ht
  have hSeed : ‖g.orbit 20 y-g.orbit 20 x-(y-x) • Point.weightedRow (vector 0)‖≤
      ((err 0:ℝ)/(LanfordGrid.unit:ℝ))*(y-x) := by
    have he := g.prefix_twenty_chord hp hN (hI hx) (hI hy) hxy 20 le_rfl
    have hBound := (Rat.cast_le (K:=ℝ)).2 lanfordChordBudget_twenty
    norm_num at hBound
    have hA := he.trans (mul_le_mul_of_nonneg_right hBound (sub_nonneg.mpr hxy.le))
    have h := norm_sub_le_norm_sub_add_norm_sub (g.orbit 20 y-g.orbit 20 x)
      ((y-x) • lanfordChordDirection 20) ((y-x) • Point.weightedRow (vector 0))
    rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hxy)] at h
    rw [crossing_err_zero]
    have hR := mul_le_mul_of_nonneg_left crossing_entryVector_error (sub_nonneg.mpr hxy.le)
    linarith only [h,hA,hR]
  have hOrbit (n : ℕ) (s : ℝ) : g.orbit (n+1) s=lanfordWeightedReturn (g.orbit n s) :=
    iterate_succ_apply' lanfordWeightedReturn n (g.seed s)
  have hAll (j : ℕ) (hj : j≤12) :
      ‖g.orbit (j+20) y-g.orbit (j+20) x-(y-x) • Point.weightedRow (vector j)‖≤
        ((err j:ℝ)/(LanfordGrid.unit:ℝ))*(y-x) := by
    induction j with
    | zero => exact hSeed
    | succ j ih =>
      have hj' : j<12 := by omega
      obtain ⟨E,hStep,hBudget⟩ := crossing_chord_steps j hj'
      have hContain {q : WienerCoeffs} (hq : q∈Metric.closedBall (tube j).center
          (((tube j).error:ℝ)/(LanfordGrid.unit:ℝ))) : (tube j).Contains q :=
        by simpa only [ForwardGridTube.Contains,Metric.mem_closedBall,dist_eq_norm] using hq
      have h := lanford_return_chord_step
        (fun q hq => (hStep q (hContain hq)).1)
        (fun q hq => (hStep q (hContain hq)).2.1)
        (fun q hq => (hStep q (hContain hq)).2.2)
        (show g.orbit (j+20) x∈Metric.closedBall (tube j).center _ from
          Metric.mem_closedBall.mpr (by simpa only [dist_eq_norm] using hIn x hx j hj'))
        (show g.orbit (j+20) y∈Metric.closedBall (tube j).center _ from
          Metric.mem_closedBall.mpr (by simpa only [dist_eq_norm] using hIn y hy j hj'))
        (by rw [abs_of_pos (sub_pos.mpr hxy)]; exact ih (by omega))
      rw [abs_of_pos (sub_pos.mpr hxy)] at h
      rw [show j+1+20=j+20+1 by omega, hOrbit (j+20) y, hOrbit (j+20) x]
      exact h.trans (mul_le_mul_of_nonneg_right hBudget (sub_nonneg.mpr hxy.le))
  have hT := hAll 12 le_rfl
  rw [show (12:ℕ)+20=32 by decide] at hT
  exact hT

/-- The limiting endpoint profile has exactly one zero in the checked
bracket. The theorem does not select any center in the original family. -/
theorem LanfordCertifiedPhaseGraph.depth32_endpoint_unique_zero {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hN : lanfordWeightedNewton p=p) :
    ∃! s, s∈Icc lanfordDepth32Low lanfordDepth32High ∧ lanfordRealCoeffMap (g.orbit 32 s) 1=0 := by
  let Z := fun s => lanfordRealCoeffMap (g.orbit 32 s) 1
  obtain ⟨_,hC,_,hNeg,hPos,_,_⟩ := lanford_phase_certified_depth32_bracket hp hN g
  have hLo : Z lanfordDepth32Low<0 := lt_of_le_of_lt hNeg (by norm_num)
  have hHi : 0<Z lanfordDepth32High := lt_of_lt_of_le (by norm_num) hPos
  have hLH : lanfordDepth32Low≤lanfordDepth32High := by norm_num [lanfordDepth32Low,lanfordDepth32High]
  obtain ⟨s,hs,hz⟩ := intermediate_value_Icc hLH (f:=Z) hC
    (show (0:ℝ)∈Icc (Z lanfordDepth32Low) (Z lanfordDepth32High) from ⟨hLo.le,hHi.le⟩)
  refine ⟨s,⟨hs,hz⟩,?_⟩
  intro t ht
  exact (g.depth32_endpoint_strictMono hp hN).injOn ht.1 hs (ht.2.trans hz.symm)

#print axioms LanfordCertifiedPhaseGraph.depth32_endpoint_strictMono
#print axioms LanfordCertifiedPhaseGraph.depth32_endpoint_unique_zero

end
end FeigenbaumTangency
