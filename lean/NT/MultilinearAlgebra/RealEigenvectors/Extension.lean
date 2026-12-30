import NT.MultilinearAlgebra.RealEigenvectors.Rotation

namespace Qi.RealConstruction

/-- The argument used off the unit sphere in the homogeneous extension. -/
noncomputable def angleArgument (x : R3) : ℝ := (dot axis x)^2/dot x x

noncomputable def homogeneousTwist (q : ℝ → ℝ) (x : R3) : R3 :=
  rotate axis (halfCos (q (angleArgument x))) (halfSin (q (angleArgument x))) x

noncomputable def homogeneousUntwist (q : ℝ → ℝ) (x : R3) : R3 :=
  rotate axis (halfCos (q (angleArgument x))) (-halfSin (q (angleArgument x))) x

theorem argument_rotate {c s : ℝ} (h : c^2+s^2=1) (x : R3) :
    angleArgument (rotate axis c s x) = angleArgument x := by
  unfold angleArgument
  rw [rotate_axis axis_unit,rotate_norm axis_unit h]

theorem homogeneous_inverse (q : ℝ → ℝ) (x : R3) :
    homogeneousUntwist q (homogeneousTwist q x)=x := by
  unfold homogeneousUntwist
  have h : angleArgument (homogeneousTwist q x)=angleArgument x :=
    argument_rotate (half_unit _) _
  rw [h]
  exact rotate_inverse axis_unit (half_unit _) x

theorem homogeneous_on_sphere (q : ℝ → ℝ) {x : R3} (hx : dot x x=1) :
    homogeneousUntwist q x=untwist q x := by
  simp [homogeneousUntwist,untwist,angleArgument,hx]

/-- The exact rational numerator for the inverse rotation in the archived
Fermat-denominator approximation, before dividing by R. -/
noncomputable def rationalNumerator (q : ℝ → ℝ) (x : R3) : R3 :=
  let Q := dot x x
  let P := Q^2*q (angleArgument x)
  let R := Q^4+P^2
  (R*dot axis x) • axis + (Q^4-P^2) • (x-dot axis x • axis) -
    (2*P*Q^2) • cross axis x

noncomputable def rationalDenominator (q : ℝ → ℝ) (x : R3) : ℝ :=
  (dot x x)^4+((dot x x)^2*q (angleArgument x))^2

theorem rational_inverse_rotation (q : ℝ → ℝ) {x : R3} (hx : dot x x ≠ 0) :
    homogeneousUntwist q x =
      fun i => rationalNumerator q x i/rationalDenominator q x := by
  let Q := dot x x
  let t := q (angleArgument x)
  let P := Q^2*t
  let R := Q^4+P^2
  have hQ : Q^4 ≠ 0 := pow_ne_zero _ hx
  have hR : R=Q^4*(1+t^2) := by dsimp only [R,P]; ring
  have hRn : R ≠ 0 := by
    rw [hR]
    exact mul_ne_zero hQ (by positivity)
  have hc : halfCos t = (Q^4-P^2)/R := by
    rw [hR,show Q^4-P^2=Q^4*(1-t^2) by dsimp only [P]; ring,
      mul_div_mul_left _ _ hQ]
    rfl
  have hs : halfSin t = (2*P*Q^2)/R := by
    rw [hR,show 2*P*Q^2=Q^4*(2*t) by dsimp only [P]; ring,
      mul_div_mul_left _ _ hQ]
    rfl
  funext i
  change rotate axis (halfCos t) (-halfSin t) x i =
    ((R*dot axis x) • axis + (Q^4-P^2) • (x-dot axis x • axis) -
      (2*P*Q^2) • cross axis x) i/R
  rw [hc,hs]
  simp only [rotate,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  field_simp [hRn]
  ring

#print axioms rational_inverse_rotation

end Qi.RealConstruction
