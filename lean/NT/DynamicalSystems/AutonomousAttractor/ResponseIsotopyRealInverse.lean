import NT.DynamicalSystems.AutonomousAttractor.ResponseSectionIsotopy

namespace AutonomousStrange.BaseProjective

open Function Set
open scoped Topology
noncomputable section

open ResponseTriangular

theorem mobiusAngle_dist_self (t x : ℝ) : dist (mobiusAngle t x) x < 1/2 := by
  let A := Real.arctan ((angleDen t x).im/(angleDen t x).re)
  have hA : |A|<Real.pi/2 :=
    abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan _,Real.arctan_lt_pi_div_two _⟩
  rw [Real.dist_eq,mobiusAngle,show x-A/Real.pi-x=-(A/Real.pi) by ring,abs_neg,
    abs_div,abs_of_pos Real.pi_pos]
  exact (div_lt_iff₀ Real.pi_pos).mpr (by nlinarith only [hA])

/-- The two angle lifts cancel on the real line, not merely modulo one.
The lift displacement is less than half a turn in each direction. -/
theorem mobiusAngle_inverse_real (t : Small) (x : ℝ) :
    mobiusAngle (-(t.1)) (mobiusAngle t.1 x)=x := by
  have h := mobiusAngle_projects (opposite t) (mobiusAngle t.1 x)
  rw [mobiusAngle_projects t x,mobius_cancel] at h
  apply real_eq_of_circle_eq_of_near (phaseCircle.injective h)
  have hD := (dist_triangle (mobiusAngle (-t.1) (mobiusAngle t.1 x)) (mobiusAngle t.1 x) x).trans_lt
    (add_lt_add (mobiusAngle_dist_self (-t.1) _) (mobiusAngle_dist_self t.1 x))
  norm_num at hD ⊢
  exact hD

theorem mobiusAngle_inverse_real_right (t : Small) (x : ℝ) :
    mobiusAngle t.1 (mobiusAngle (-(t.1)) x)=x := by
  simpa only [opposite,neg_neg] using mobiusAngle_inverse_real (opposite t) x

theorem isoLiftBackward_forward (p : Parameter) (β : ℝ) (i : SmoothResponseChoice) (s : ℝ) (v : V) :
    isoLiftBackward p β i s (isoLiftForward p β i s v)=v := by
  simp only [isoLiftBackward,isoLiftForward,add_sub_cancel_right,mobiusAngle_inverse_real,
    mul_div_cancel_left₀ _ (isoScale_pos i s).ne',Prod.eta]

theorem isoLiftForward_backward (p : Parameter) (β : ℝ) (i : SmoothResponseChoice) (s : ℝ) (v : V) :
    isoLiftForward p β i s (isoLiftBackward p β i s v)=v := by
  simp only [isoLiftForward,isoLiftBackward,sub_add_cancel,mobiusAngle_inverse_real_right,
    mul_div_cancel₀ _ (isoScale_pos i s).ne',Prod.eta]

/-- The unwrapped phase and section coordinates, transformed together. -/
def passageLift (p : Parameter) (β : ℝ) (i : SmoothResponseChoice) (z : ℝ×V) : ℝ×V :=
  (z.1,isoLiftForward p β i z.1 z.2)

def passageUnlift (p : Parameter) (β : ℝ) (i : SmoothResponseChoice) (z : ℝ×V) : ℝ×V :=
  (z.1,isoLiftBackward p β i z.1 z.2)

theorem passageLift_contDiff (p : Parameter) (β : ℝ) (i : SmoothResponseChoice) :
    ContDiff ℝ chartSmoothOrder (passageLift p β i) :=
  contDiff_fst.prodMk (isoLiftForward_contDiff p β i)

theorem passageUnlift_contDiff (p : Parameter) (β : ℝ) (i : SmoothResponseChoice) :
    ContDiff ℝ chartSmoothOrder (passageUnlift p β i) :=
  contDiff_fst.prodMk (isoLiftBackward_contDiff p β i)

@[simp] theorem passageUnlift_lift (p : Parameter) (β : ℝ) (i : SmoothResponseChoice) (z : ℝ×V) :
    passageUnlift p β i (passageLift p β i z)=z := by
  simp only [passageLift,passageUnlift,isoLiftBackward_forward,Prod.eta]

@[simp] theorem passageLift_unlift (p : Parameter) (β : ℝ) (i : SmoothResponseChoice) (z : ℝ×V) :
    passageLift p β i (passageUnlift p β i z)=z := by
  simp only [passageLift,passageUnlift,isoLiftForward_backward,Prod.eta]

#print axioms mobiusAngle_inverse_real
#print axioms passageUnlift_lift
#print axioms passageLift_unlift

end
end AutonomousStrange.BaseProjective
