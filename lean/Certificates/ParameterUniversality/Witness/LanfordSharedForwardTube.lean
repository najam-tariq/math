import Witness.LanfordDepth32PointSound

namespace FeigenbaumTangency
open Set
noncomputable section
namespace LanfordGrid.Point

/-- Containment of one weighted ball in another, from an exact grid
bound on the center displacement. -/
theorem tube_subset_of_check {a b : Row} {r R : ℤ}
    (h : (Ball.exact (subRaw a b)).weightedSize+r≤R) :
    Metric.closedBall (weightedRow a) ((r:ℝ)/(unit:ℝ)) ⊆
      Metric.closedBall (weightedRow b) ((R:ℝ)/(unit:ℝ)) := by
  intro z hz
  have h₁ : ‖z-weightedRow a‖≤(r:ℝ)/(unit:ℝ) := by
    simpa only [Metric.mem_closedBall,dist_eq_norm] using hz
  have h₂ := Ball.weightedSize_sound (Ball.exact_sound (subRaw a b))
  rw [coeffs_subRaw,lanfordWeight_sub_for_modulus] at h₂
  have ht := dist_triangle z (weightedRow a) (weightedRow b)
  simp only [dist_eq_norm] at ht
  apply Metric.mem_closedBall.mpr
  rw [dist_eq_norm]
  exact ht.trans ((add_le_add h₁ h₂).trans (by
    rw [add_comm,←add_div]
    apply div_le_div_of_nonneg_right _ unitR_pos.le
    exact_mod_cast h))

/-- The endpoint steps can use the derivative checks for the shared
midpoint tube, while retaining their smaller individual residuals. -/
theorem StepCheck.sound_in_shared_tube {n : ℕ} {a b : Row} {r r' L : ℤ}
    (h : StepCheck n a b) (c : ForwardGridTube)
    (hc : c.Guards) (hL : 2≤L) (hCols : ∀ j<16, c.columnSize j≤L*unit)
    (hCover : (Ball.exact (subRaw a c.coeff)).weightedSize+r≤c.error)
    (hBudget : L*r+10*(value n a).radius≤r') :
    LanfordForwardStep (weightedRow a) (weightedRow b) ((r:ℝ)/(unit:ℝ)) ((r':ℝ)/(unit:ℝ))
      (L:ℝ) (10*((value n a).radius:ℝ)/(unit:ℝ)) := by
  have hContains : ∀ z∈Metric.closedBall (weightedRow a) ((r:ℝ)/(unit:ℝ)), c.Contains z := by
    intro z hz
    have ht := tube_subset_of_check hCover hz
    change ‖z-weightedRow c.coeff‖≤_
    simpa only [Metric.mem_closedBall,dist_eq_norm] using ht
  refine ⟨fun z hz => c.domain (hContains z hz) hc,fun z hz => c.opNorm_le (hContains z hz) hc hL hCols,
    h.residual_to n,?_,by exact_mod_cast ((by decide : (0:ℤ)≤2).trans hL)⟩
  rw [←mul_div_assoc,←add_div]
  apply div_le_div_of_nonneg_right _ unitR_pos.le
  exact_mod_cast hBudget

#print axioms tube_subset_of_check
#print axioms StepCheck.sound_in_shared_tube

end LanfordGrid.Point
end
end FeigenbaumTangency
