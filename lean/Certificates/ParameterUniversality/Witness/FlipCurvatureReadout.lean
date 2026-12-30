import Witness.FlipChordJetBounds
import Witness.FlipChordBoxes

namespace FeigenbaumTangency.LanfordFlipBox
open Set Filter Function LanfordGrid LanfordInterval
open scoped Topology
noncomputable section

def hornerD2 : List ℝ → ℝ → ℝ
  | [],_ => 0
  | _::as,z => 2*(hornerValue as z).2+z*hornerD2 as z

theorem horner_second_deriv (as : List ℝ) (z : ℝ) :
    HasDerivAt (fun t => (hornerValue as t).2) (hornerD2 as z) z := by
  induction as with
  | nil => exact hasDerivAt_const _ _
  | cons a as ih =>
    have h := (hornerValue_deriv as z).add ((hasDerivAt_id z).mul ih)
    convert h using 1
    simp [hornerD2]; ring

theorem horner_second_real {as : List LanfordInterval} {rs : List ℝ}
    (h : List.Forall₂ InReal as rs) {X : LanfordInterval} {x : ℝ} (hx : X.InReal x) :
    (hornerSecond as X).InReal (hornerD2 rs x) := by
  induction h with
  | nil => exact zero_real
  | cons ha hr ih =>
    have h2 : (embed 2).InReal (2:ℝ) := by simpa using embed_real 2
    exact add_real (mul_real h2 (hornerBox_real hr hx).2) (mul_real hx ih)

theorem nominal_curvature (d : BulkCell) (t x : ℝ) :
    let z := ((2:ℝ)/5)*(x^2-1)
    let J := hornerValue (realCoeffs d t) z
    let q := (d.tube 16).center+(t-d.mid) • Point.weightedRow (d.v 16)
    deriv (deriv (lanfordRealCoeffMap q)) x=
      -2*J.1+(-4*x^2)*J.2+((-16/25)*x^4)*hornerD2 (realCoeffs d t) z := by
  intro z J q
  let Z := fun y : ℝ => (2/5)*(y^2-1)
  let rs := realCoeffs d t
  have hd : HasDerivAt Z ((4/5)*x) x := by
    convert (((hasDerivAt_id x).pow 2).sub_const 1).const_mul (2/5) using 1
    simp; ring
  have he : deriv (lanfordRealCoeffMap q)=fun y =>
      (-2*y)*(hornerValue rs (Z y)).1+((-4/5)*y^2*y)*(hornerValue rs (Z y)).2 :=
    funext fun y => (nominal_center_jet d t y).2
  have hP := (hornerValue_deriv rs z).comp x hd
  have hD := (horner_second_deriv rs z).comp x hd
  have hi := hasDerivAt_id x
  have h := ((hi.const_mul (-2)).mul hP).add ((((hi.pow 2).const_mul (-4/5)).mul hi).mul hD)
  rw [he]
  refine h.deriv.trans ?_
  simp [J,z,rs,Z]; ring

theorem curvatureBox_real (d : BulkCell) (t : ℝ) (S X : LanfordInterval) (x : ℝ)
    (q : WienerCoeffs) (ht : S.InReal t) (hx : X.InReal x) (hxi : |x|<1)
    (hErr : ‖q-((d.tube 16).center+(t-d.mid) • Point.weightedRow (d.v 16))‖≤(returnError d:ℝ)) :
    (curvatureBox (nominalCoefficients d S) (returnError d) X).InReal
      (deriv (deriv (lanfordRealCoeffMap q)) x) := by
  let c := (d.tube 16).center+(t-d.mid) • Point.weightedRow (d.v 16)
  let X2 := X.mul X
  let Z := (embed (2/5)).mul (sub X2 (embed 1))
  let z := ((2:ℝ)/5)*(x^2-1)
  have h2 : X2.InReal (x^2) := pow_two x ▸ mul_real hx hx
  have h4 : (X2.mul X2).InReal (x^4) := by
    rw [show x^4=x^2*x^2 by ring]
    exact mul_real h2 h2
  have hZ : Z.InReal z := by
    simpa only [Z,z,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using
      mul_real (embed_real (2/5)) (sub_real h2 (embed_real 1))
  have hr := realCoeffs_in_boxes d t S ht
  obtain ⟨hP,hD⟩ := hornerBox_real hr hZ
  have hDD := horner_second_real hr hZ
  have hnom := add_real (add_real (mul_real (embed_real (-2)) hP)
    (mul_real (mul_real (embed_real (-4)) h2) hD))
    (mul_real (mul_real (embed_real (-16/25)) h4) hDD)
  push_cast at hnom
  have hxc : |HigherSeries.coord x|≤2/5 := by
    have hsq : x^2≤1 := by simpa using pow_le_one₀ (n:=2) (abs_nonneg x) hxi.le
    unfold HigherSeries.coord
    rw [abs_le]; constructor <;> linarith only [sq_nonneg x,hsq]
  have hbound := (chord_jet_bounds q c hxi (mag_real hx) (max_le (by norm_num) hxc) hErr).2.2
  have hc := nominal_curvature d t x
  change deriv (deriv (lanfordRealCoeffMap c)) x=_ at hc
  rw [hc] at hbound
  apply widen_real hnom
  push_cast
  exact hbound

#print axioms horner_second_deriv
#print axioms curvatureBox_real
end
end FeigenbaumTangency.LanfordFlipBox
