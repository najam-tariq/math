import Witness.LanfordForwardTube

namespace FeigenbaumTangency
noncomputable section
namespace LanfordGrid

def ForwardGridTube.point (t : ForwardGridTube) : ForwardGridTube := ⟨t.coeff,0⟩

theorem ForwardGridTube.point_contains (t : ForwardGridTube) : t.point.Contains t.center := by
  change ‖t.center-t.center‖≤((0:ℤ):ℝ)/(unit:ℝ)
  simp

/-- Integer error budget for a step from a rounded center to a different
rounded center. The outgoing center need not be the rounded evaluator's
own choice of representative. -/
def Ball.distanceUpper (a : Ball) (q : Row) : ℤ :=
  (⟨subRaw a.center q,a.radius⟩ : Ball).weightedSize

theorem Ball.distanceUpper_sound {a : Ball} {v : WienerCoeffs} (hv : a.Encloses v) (q : Row) :
    ‖lanfordWeight v-lanfordWeight (coeffs q unit)‖≤(a.distanceUpper q:ℝ)/(unit:ℝ) := by
  rw [←lanfordWeight_sub_for_modulus]
  apply Ball.weightedSize_sound (a:=⟨subRaw a.center q,a.radius⟩)
  change ‖v-coeffs q unit-coeffs (subRaw a.center q) unit‖≤_
  rw [coeffs_subRaw,sub_sub_sub_cancel_right]
  exact hv

def ForwardGridTube.residualTo (t : ForwardGridTube) (q : Row) : ℤ :=
  t.point.value.distanceUpper q

theorem ForwardGridTube.residualTo_sound (t : ForwardGridTube) (h : t.point.Guards) (q : Row) :
    ‖lanfordWeightedReturn t.center-lanfordWeight (coeffs q unit)‖≤
      (t.residualTo q:ℝ)/(unit:ℝ) := by
  exact Ball.distanceUpper_sound (t.point.value_sound t.point_contains h) q

/-- The forward-step hypotheses can all be supplied by integer checks:
a whole-ball derivative bound, one point residual, and an outgoing budget. -/
theorem ForwardGridTube.forwardStep (t t' : ForwardGridTube)
    (h : t.Guards) (h0 : t.point.Guards) {L : ℤ} (hL : 2≤L)
    (hCols : ∀ j<16, t.columnSize j≤L*unit)
    (hBudget : L*t.error+t.residualTo t'.coeff≤t'.error) :
    LanfordForwardStep t.center t'.center ((t.error:ℝ)/(unit:ℝ))
      ((t'.error:ℝ)/(unit:ℝ)) (L:ℝ) ((t.residualTo t'.coeff:ℝ)/(unit:ℝ)) := by
  have hContains : ∀ q∈Metric.closedBall t.center ((t.error:ℝ)/(unit:ℝ)), t.Contains q := by
    intro q hq
    change ‖q-t.center‖≤_
    simpa only [Metric.mem_closedBall,dist_eq_norm] using hq
  refine ⟨fun q hq => t.domain (hContains q hq) h,fun q hq => t.opNorm_le (hContains q hq) h hL hCols,
    t.residualTo_sound h0 t'.coeff,?_,by exact_mod_cast ((by decide : (0:ℤ)≤2).trans hL)⟩
  rw [←mul_div_assoc,←add_div]
  apply div_le_div_of_nonneg_right _ unitR_pos.le
  exact_mod_cast hBudget

#print axioms Ball.distanceUpper_sound
#print axioms ForwardGridTube.residualTo_sound
#print axioms ForwardGridTube.forwardStep

end LanfordGrid
end
end FeigenbaumTangency
