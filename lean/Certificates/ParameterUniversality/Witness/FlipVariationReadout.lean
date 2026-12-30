import Witness.FlipCurvatureReadout

namespace FeigenbaumTangency.LanfordFlipBox
open Set Function Filter LanfordGrid LanfordInterval
open scoped Topology
noncomputable section

theorem variationBox_real (d : BulkCell) (X : LanfordInterval) (x : ℝ) (v : WienerCoeffs)
    (hx : X.InReal x) (hxi : |x|<1)
    (hErr : ‖v-Point.weightedRow (d.v 16)‖≤(d.chordError 16:ℝ)) :
    let V := variationBox d X
    V.1.InReal (lanfordRealCoeffDirection v x) ∧
      V.2.InReal (deriv (lanfordRealCoeffDirection v) x) := by
  let D := directionCell d
  let q := Point.weightedRow (d.v 16)
  let X2 := X.mul X
  let Z := (embed (2/5)).mul (sub X2 (embed 1))
  let z := ((2:ℝ)/5)*(x^2-1)
  have h2 : X2.InReal (x^2) := pow_two x ▸ mul_real hx hx
  have hZ : Z.InReal z := by
    simpa only [Z,z,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using
      mul_real (embed_real (2/5)) (sub_real h2 (embed_real 1))
  have hr := realCoeffs_in_boxes D 0 (embed 0) (by simpa using embed_real 0)
  obtain ⟨hP,hD⟩ := hornerBox_real hr hZ
  have hval := neg_real (mul_real h2 hP)
  have hder := add_real (mul_real (mul_real (embed_real (-2)) hx) hP)
    (mul_real (mul_real (mul_real (embed_real (-4/5)) h2) hx) hD)
  push_cast at hder
  have hv : max (1/10:ℝ) |HigherSeries.coord x| ≤ ((max (1/10) (mag Z):ℚ):ℝ) := by
    push_cast
    rw [show HigherSeries.coord x=z by unfold HigherSeries.coord z; ring]
    exact max_le_max le_rfl (mag_real hZ)
  obtain ⟨h0,h1,_⟩ := chord_jet_bounds v q hxi (mag_real hx) hv hErr
  obtain ⟨hvq,hdq⟩ := nominal_center_jet D 0 x
  have hq : (D.tube 16).center+(0-D.mid) • Point.weightedRow (D.v 16)=q := by
    have hmid : D.mid=0 := by simp [D,directionCell,BulkCell.mid]
    rw [hmid,sub_zero,zero_smul,add_zero]; rfl
  rw [hq] at hvq hdq
  rw [hdq] at h1
  refine ⟨widen_real hval ?_,widen_real hder ?_⟩
  · unfold lanfordRealCoeffDirection
    rw [hvq] at h0
    rw [show lanfordRealCoeffMap v x-1- -(x^2*(hornerValue (realCoeffs D 0) z).1)=
        lanfordRealCoeffMap v x-(1-x^2*(hornerValue (realCoeffs D 0) z).1) by ring]
    push_cast at h0 ⊢
    exact h0
  · unfold lanfordRealCoeffDirection
    rw [deriv_sub_const]
    push_cast at h1 ⊢
    exact h1

/-- The multiplier first variation evaluated at a neutral fixed point
of the second return. The center q and chord v need not be related
apart from their two independently checked error bounds. -/
def contactForm (q v : WienerCoeffs) (x : ℝ) : ℝ :=
  let H := lanfordRealCoeffMap q
  let U := lanfordRealCoeffDirection v
  let y := H x
  let A := deriv H x
  let B := deriv H y
  let C := deriv (deriv H) x
  let D := deriv (deriv H) y
  let Rp := U y+B*U x
  let Rpx := B*deriv U x+A*(deriv U y+D*U x)
  let Rxx := C*B+D*(A*A)
  Rpx+((1/2)*Rp)*Rxx

theorem contactBox_real (d : BulkCell) (t : ℝ) (S X : LanfordInterval) (x : ℝ)
    (q v : WienerCoeffs) (ht : S.InReal t) (hx : X.InReal x) (hX : mag X<1)
    (hY : mag (jetBox (nominalCoefficients d S) (returnError d) X).1<1)
    (hErr : ‖q-((d.tube 16).center+(t-d.mid) • Point.weightedRow (d.v 16))‖≤(returnError d:ℝ))
    (hDir : ‖v-Point.weightedRow (d.v 16)‖≤(d.chordError 16:ℝ)) :
    (contactBox d S X).InReal (contactForm q v x) := by
  let Y := (jetBox (nominalCoefficients d S) (returnError d) X).1
  let y := lanfordRealCoeffMap q x
  have hxi : |x|<1 := (mag_real hx).trans_lt (by exact_mod_cast hX)
  obtain ⟨hy,hA⟩ := jetBox_real d t S X x q ht hx hxi hErr
  have hyi : |y|<1 := (mag_real hy).trans_lt (by exact_mod_cast hY)
  have hB := (jetBox_real d t S Y y q ht hy hyi hErr).2
  have hC := curvatureBox_real d t S X x q ht hx hxi hErr
  have hD := curvatureBox_real d t S Y y q ht hy hyi hErr
  obtain ⟨hu,hdu⟩ := variationBox_real d X x v hx hxi hDir
  obtain ⟨hv,hdv⟩ := variationBox_real d Y y v hy hyi hDir
  have hp := add_real hv (mul_real hB hu)
  have hpx := add_real (mul_real hB hdu) (mul_real hA (add_real hdv (mul_real hD hu)))
  have hxx := add_real (mul_real hC hB) (mul_real hD (mul_real hA hA))
  have hhalf : (embed (1/2)).InReal ((1:ℝ)/2) := by simpa using embed_real (1/2)
  exact add_real hpx (mul_real (mul_real hhalf hp) hxx)

#print axioms variationBox_real
#print axioms contactBox_real
end
end FeigenbaumTangency.LanfordFlipBox
