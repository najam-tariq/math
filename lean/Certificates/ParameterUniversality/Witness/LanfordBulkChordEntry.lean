import Witness.LanfordShellChords
import Witness.LanfordSharedShellGrid

namespace FeigenbaumTangency
open Set Function LanfordGrid
noncomputable section

private theorem chord_budget_sixteen : lanfordChordBudget 16 ≤ (3:ℚ)/10^16 := by decide +kernel

theorem rounded_bulk_direction_error :
    ‖lanfordChordDirection 16-Point.weightedRow bulkRoundDirection.center‖≤(1:ℝ)/10^16 := by
  let r := bulkTrialScale
  have hd : (0:ℤ)<(r.den:ℤ) := by exact_mod_cast r.den_pos
  have h := Ball.scale_sound 60 r.num hd (Ball.exact_sound eigenRow)
  have he : (r.num:ℝ)/(r.den:ℤ)=(r:ℝ) := by
    have hh := congrArg (Rat.cast : ℚ→ℝ) (Rat.num_div_den r)
    simpa only [Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,Int.cast_natCast] using hh
  rw [he] at h
  change ‖(r:ℝ) • coeffs eigenRow LanfordGrid.unit-coeffs bulkRoundDirection.center LanfordGrid.unit‖≤_ at h
  have hCast : (r:ℝ)=lanfordChordScale 16 := by
    have hμ : trialLambda ≠ 0 := ne_of_gt (by linarith only [trialLambda_bounds.1])
    unfold r bulkTrialScale lanfordChordScale
    push_cast
    change -(10:ℝ)/trialLambda^16 = (-10/trialLambda^32)*trialLambda^16
    rw [show trialLambda^32=trialLambda^16*trialLambda^16 from pow_add _ 16 16]
    field_simp
  have hh := (lanfordWeight_norm_for_modulus _).trans
    (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤10))
  rw [lanfordWeight_sub_for_modulus,lanfordWeight_smul,hCast] at hh
  refine hh.trans ?_
  have hr : 10*bulkRoundDirection.radius≤(10:ℤ)^56 := by decide +kernel
  have hrr : (10:ℝ)*(bulkRoundDirection.radius:ℝ)≤(10:ℝ)^56 := by exact_mod_cast hr
  change 10*((bulkRoundDirection.radius:ℝ)/(LanfordGrid.unit:ℝ))≤_
  rw [←mul_div_assoc]
  exact (div_le_div_of_nonneg_right hrr unitR_pos.le).trans_eq (by norm_num [LanfordGrid.unit])

theorem bulk_prefix_chords :
    ShellChords (Icc 0 (5/12)) 16 (Point.weightedRow bulkRoundDirection.center) (4/10^16) := by
  intro p g hp hn x hx y hy hxy
  have he := g.prefix_twenty_chord_extended hp hn hx hy hxy 16 (by decide)
  have hBound := (Rat.cast_le (K:=ℝ)).2 chord_budget_sixteen
  norm_num at hBound
  have hA := he.trans (mul_le_mul_of_nonneg_right hBound (sub_nonneg.mpr hxy.le))
  have h := norm_sub_le_norm_sub_add_norm_sub (g.orbit 16 y-g.orbit 16 x)
    ((y-x) • lanfordChordDirection 16) ((y-x) • Point.weightedRow bulkRoundDirection.center)
  rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hxy)] at h
  have hR := mul_le_mul_of_nonneg_left rounded_bulk_direction_error (sub_nonneg.mpr hxy.le)
  linarith only [h,hA,hR]

#print axioms rounded_bulk_direction_error
#print axioms bulk_prefix_chords
end
end FeigenbaumTangency
