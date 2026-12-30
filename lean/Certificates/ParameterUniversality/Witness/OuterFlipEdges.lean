import Witness.OuterFlipSound
import Witness.LanfordSharpLowerEdge
import Witness.LanfordActualExpandingCurve

namespace FeigenbaumTangency.LanfordFlipBox
open LanfordGrid LanfordGrid.ExtendedCrossing LanfordInterval Set
noncomputable section

/-- Use the fixed tube with zero parameter displacement. -/
private def fixedCell (t : ForwardGridTube) : BulkCell :=
  ⟨0,0,List.replicate 17 t.coeff,[],[],List.replicate 17 t.error⟩

private theorem fixed_error {t : ForwardGridTube} {q : WienerCoeffs}
    (h : t.Contains q) :
    let d := fixedCell t
    ‖q-((d.tube 16).center+((0:ℝ)-d.mid) • Point.weightedRow (d.v 16))‖≤(returnError d:ℝ) := by
  intro d
  have hm : d.mid=0 := by simp [d,fixedCell,BulkCell.mid]
  rw [hm,sub_zero,zero_smul,add_zero,returnError,Rat.cast_div,Rat.cast_intCast,Rat.cast_intCast]
  exact h

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem shifted_test :
    outerTest (fixedCell (tube 11)) true 0 0 (-1/5) (-18/100) := by decide +kernel

theorem shifted_strip {q : WienerCoeffs} (h : (tube 11).Contains q) :
    OuterStrip true (lanfordRealCoeffMap q) :=
  outer_strip_of_test shifted_test (t:=0) (by norm_num) (fixed_error h)

private def edgeSlope (X : LanfordInterval) :=
  let d := fixedCell (tube 12)
  mag (jetBox (nominalCoefficients d (box 0 0)) (returnError d) X).2

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem edge_test :
    edgeSlope (box (-1/100) 0) < 1/10 ∧ edgeSlope (box 0 1) < 5 ∧
    100*(10*(tube 12).a+(tube 12).error)<10*unit := by decide +kernel

theorem center_edge_bounds {q : WienerCoeffs} (h : (tube 12).Contains q) :
    let H := lanfordRealCoeffMap q;
    -(1:ℝ)/100 < H 1 ∧
      (∀ x∈Ioo (-(1:ℝ)/100) 0, |deriv H x|<1/10) ∧
      (∀ x∈Ioo (0:ℝ) 1, |deriv H x|<5) := by
  intro H
  obtain ⟨ha,hb,hc⟩ := edge_test
  have he (x : ℝ) (l r : ℚ) (hx : x∈Icc (l:ℝ) (r:ℝ)) (hi : |x|<1) :
      |deriv H x|≤(edgeSlope (box l r):ℝ) :=
    mag_real (jetBox_real (fixedCell (tube 12)) 0 (box 0 0) (box l r) x q
      (by apply box_real <;> norm_num) (box_real hx.1 hx.2) hi (fixed_error h)).2
  refine ⟨?_,?_,?_⟩
  · have hs := (abs_le.mp (ForwardGridTube.scale_difference h)).2
    rw [lanfordWienerScale,lanfordUnweight_zero] at hs
    have hc' : (100:ℝ)*(10*((tube 12).a:ℝ)+((tube 12).error:ℝ))<10*(unit:ℝ) := by exact_mod_cast hc
    have hc'' := div_lt_div_of_pos_right hc' unitR_pos
    rw [mul_div_assoc,add_div,mul_div_assoc,mul_div_cancel_right₀ _ unitR_pos.ne'] at hc''
    unfold H
    rw [lanfordRealCoeffMap_endpoint]
    linarith only [hs,hc'']
  · intro x hx
    have hi : |x|<1 := abs_lt.mpr ⟨by linarith only [hx.1],hx.2.trans zero_lt_one⟩
    exact (he x (-1/100) 0 (by push_cast; exact Ioo_subset_Icc_self hx) hi).trans_lt
      (by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_lt (K:=ℝ)).mpr ha)
  · intro x hx
    have hi : |x|<1 := by rw [abs_of_pos hx.1]; exact hx.2
    exact (he x 0 1 (by push_cast; exact Ioo_subset_Icc_self hx) hi).trans_lt
      (by exact_mod_cast hb)

#print axioms shifted_strip
#print axioms center_edge_bounds
end
end FeigenbaumTangency.LanfordFlipBox
