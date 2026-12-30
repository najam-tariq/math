import Witness.LanfordTipControlTransport

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology
noncomputable section

/-- The part of a checked renormalization step needed to recover the
sign of every odd iterate, not just the next critical return value. -/
def ItineraryStep (H : ℝ→ℝ) : Prop :=
  ∃ L M, OldTipControl H L M ∧ OldTipStepWindow H

theorem LanfordBranchSetup.itineraryStep_of_close
    {u : ℝ} {ν : ℕ→ℝ} {F ψ W U H : ℝ→ℝ} {a q : ℝ}
    (B : LanfordBranchSetup u ν F a ψ W U q) (w : oldSmoothEvenDirections)
    (hw : oldDirectionJetNorm 4 w ≤ (1:ℝ)/10)
    (he : EqOn H (F+w.val) (Icc (-1:ℝ) 1)) : ItineraryStep H := by
  obtain ⟨D,_,ht⟩ := B.small_even_perturbation_tip_control
  have h := (ht w hw).congr he
  have hclose (x : ℝ) (hx : x∈Icc (-1:ℝ) 1) : |H x-F x|≤(1:ℝ)/10 := by
    rw [he hx,Pi.add_apply,add_sub_cancel_left]
    simpa only [iteratedDeriv_zero] using
      (oldDirectionJetNorm_bound 4 w 0 (by decide) x hx).trans hw
  have h1 := abs_le.mp (hclose 1 (by norm_num))
  rw [B.branch.right_endpoint] at h1
  have hneg : H 1<0 := by linarith only [B.scale_interval.1,h1.2]
  have hlow : -(1:ℝ)/2<H 1 := by linarith only [B.scale_interval.2,h1.1]
  refine ⟨D,D,h,⟨by linarith only [hlow],hneg⟩,?_⟩
  have hd := B.branch.smoothF.differentiable (by simp [shapeSmoothOrder])
  obtain ⟨x,hx,dx⟩ := exists_deriv_eq_slope F (show (1:ℝ)/2<3/4 by norm_num)
    hd.continuous.continuousOn hd.differentiableOn
  obtain ⟨y,hy,dy⟩ := exists_deriv_eq_slope F (show (3:ℝ)/4<1 by norm_num)
    hd.continuous.continuousOn hd.differentiableOn
  have hdx := B.slope x ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  have hdy := B.slope y ⟨by linarith only [hy.1],hy.2.le⟩
  rw [B.branch.right_endpoint] at dy
  have hhalf : 0<H (1/2) := by
    have hclose' := (abs_le.mp (hclose (1/2) (by norm_num))).1
    norm_num at dx dy
    linarith only [dx,dy,hx.1,hy.1,hdx,hdy,B.scale_interval.2,hclose']
  rw [h.eq_abs (show H 1∈lanfordOldInterval from
    ⟨by linarith only [hlow],hneg.le.trans zero_le_one⟩),abs_of_neg hneg]
  exact hhalf.trans_le (h.decreasing ⟨by linarith only [hneg],by linarith only [hlow]⟩
    (by norm_num) (by linarith only [hlow]))

#print axioms LanfordBranchSetup.itineraryStep_of_close
end
end FeigenbaumTangency
