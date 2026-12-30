import Witness.LanfordFlipRectangleData
import Witness.LanfordFlipReadout

namespace FeigenbaumTangency.LanfordFlipBox

open LanfordGrid LanfordInterval Filter
open scoped Topology
noncomputable section

theorem box_real {a b : ℚ} {x : ℝ} (ha : (a:ℝ)≤x) (hb : x≤(b:ℝ)) :
    (box a b).InReal x := by
  have hs : 0≤(lanfordIntervalScale:ℝ) := by exact_mod_cast lanfordIntervalScale_pos.le
  exact ⟨(embed_real a).1.trans (mul_le_mul_of_nonneg_left ha hs),
    (mul_le_mul_of_nonneg_left hb hs).trans (embed_real b).2⟩

theorem sub_real {I J : LanfordInterval} {x y : ℝ} (hx : I.InReal x) (hy : J.InReal y) :
    (sub I J).InReal (x-y) := by
  simpa only [sub,sub_eq_add_neg] using add_real hx (neg_real hy)

theorem mag_real {I : LanfordInterval} {x : ℝ} (hx : I.InReal x) :
    |x|≤(mag I:ℝ) := by
  have hp : 0<(lanfordIntervalScale:ℝ) := by exact_mod_cast lanfordIntervalScale_pos
  have h := absUpper_real hx
  rw [mag,Rat.cast_div,Rat.cast_intCast,Rat.cast_intCast,le_div_iff₀ hp]
  rwa [mul_comm]

theorem widen_real {I : LanfordInterval} {x y : ℝ} {e : ℚ}
    (hx : I.InReal x) (hy : |y-x|≤(e:ℝ)) : (widen I e).InReal y := by
  have h := abs_le.mp hy
  have hbox : (box (-e) e).InReal (y-x) := by
    apply box_real
    · simpa only [Rat.cast_neg] using h.1
    · exact h.2
  have hsum := add_real hx hbox
  rwa [show x+(y-x)=y by ring] at hsum

private theorem sum_finite_row (r : List ℝ) (z : ℝ) :
    (hornerValue r z).1 = ∑' n, r.getD n 0 * z^n := by
  induction r with
  | nil => simp [hornerValue]
  | cons a r ih =>
    have hS : Summable (fun n => (a::r).getD n 0*z^n) := by
      apply summable_of_ne_finset_zero (s:=Finset.range (a::r).length)
      intro n hn
      rw [List.getD_eq_default _ _ (Nat.le_of_not_gt (fun h => hn (Finset.mem_range.mpr h))),zero_mul]
    rw [hS.tsum_eq_zero_add]
    change a+z*(hornerValue r z).1 = a*z^0+∑' n, r.getD n 0*z^(n+1)
    rw [ih,pow_zero,mul_one,←tsum_mul_left]
    congr 1
    apply tsum_congr
    intro n
    rw [pow_succ]
    ring

def realCoeffs (d : BulkCell) (t : ℝ) : List ℝ :=
  let a := d.points.getD 16 []
  let v := d.directions.getD 16 []
  (List.range (max a.length v.length)).map fun i =>
    (a.getD i 0:ℝ)/(unit:ℝ)+(t-d.mid)*((v.getD i 0:ℝ)/(unit:ℝ))

private theorem map_coefficients (d : BulkCell) (t : ℝ) (i : ℕ) :
    (realCoeffs d t).getD i 0 =
      (coeffs (d.points.getD 16 []) unit) i+(t-d.mid)*(coeffs (d.directions.getD 16 []) unit) i := by
  let a := d.points.getD 16 []
  let v := d.directions.getD 16 []
  let n := max a.length v.length
  unfold realCoeffs
  change ((List.range n).map (fun i =>
    (a.getD i 0:ℝ)/(unit:ℝ)+(t-d.mid)*((v.getD i 0:ℝ)/(unit:ℝ)))).getD i 0 = _
  rw [coeffs_apply,coeffs_apply]
  by_cases hi : i<n
  · have ht : i<((List.range n).map (fun i =>
      (a.getD i 0:ℝ)/(unit:ℝ)+(t-d.mid)*((v.getD i 0:ℝ)/(unit:ℝ)))).length := by simpa
    rw [List.getD_eq_getElem _ _ ht,List.getElem_map,List.getElem_range]
  · have hnot := Nat.le_of_not_gt hi
    have ha : a.length ≤ i := (le_max_left _ _).trans hnot
    have hv : v.length ≤ i := (le_max_right _ _).trans hnot
    rw [List.getD_eq_default _ _ (by simpa using hnot)]
    change 0=(a.getD i 0:ℝ)/(unit:ℝ)+(t-d.mid)*((v.getD i 0:ℝ)/(unit:ℝ))
    rw [List.getD_eq_default _ _ ha,List.getD_eq_default _ _ hv]
    simp

private theorem unweight_center (d : BulkCell) (t : ℝ) :
    lanfordUnweight ((d.tube 16).center+(t-d.mid) • Point.weightedRow (d.v 16))=
      coeffs (d.points.getD 16 []) unit+(t-d.mid) • coeffs (d.directions.getD 16 []) unit := by
  change lanfordUnweight (lanfordWeight (coeffs (d.points.getD 16 []) unit) +
    (t-d.mid) • lanfordWeight (coeffs (d.directions.getD 16 []) unit)) = _
  apply lp.ext
  funext i
  cases i with
  | zero =>
    simp only [lanfordUnweight_zero,lp.coeFn_add,Pi.add_apply,lp.coeFn_smul,Pi.smul_apply,
      smul_eq_mul,lanfordWeight_zero]
    ring
  | succ j =>
    simp only [lanfordUnweight_tail,lp.coeFn_add,Pi.add_apply,lp.coeFn_smul,Pi.smul_apply,
      lanfordWeight_tail]

/-- The finite terminal row is exactly a polynomial, not an
asymptotic approximation to that polynomial. The only error is
the separate affine tube radius from the replay. -/
theorem affine_center_real (d : BulkCell) (t x : ℝ)
    :
    lanfordRealCoeffMap ((d.tube 16).center+(t-d.mid) • Point.weightedRow (d.v 16)) x =
      1-x^2*(hornerValue (realCoeffs d t) ((x^2-1)/(5/2))).1 := by
  change 1-x^2*wienerEval ((x^2-1)/(5/2))
      (lanfordUnweight ((d.tube 16).center+(t-d.mid) • Point.weightedRow (d.v 16)))=_
  rw [unweight_center,sum_finite_row]
  congr 1
  unfold wienerEval
  congr 1
  apply tsum_congr
  intro n
  rw [map_coefficients d t]
  rfl

private theorem midRat_real (d : BulkCell) : (d.midRat:ℝ)=d.mid := by
  unfold BulkCell.midRat BulkCell.mid
  push_cast
  ring

theorem realCoeffs_in_boxes (d : BulkCell) (t : ℝ) (S : LanfordInterval)
    (ht : S.InReal t) : List.Forall₂ InReal (nominalCoefficients d S) (realCoeffs d t) := by
  have he := sub_real ht (embed_real d.midRat)
  rw [midRat_real] at he
  unfold nominalCoefficients realCoeffs
  let a := d.points.getD 16 []
  let v := d.directions.getD 16 []
  let L := List.range (max a.length v.length)
  change List.Forall₂ InReal (L.map _) (L.map _)
  induction L with
  | nil => exact List.Forall₂.nil
  | cons i is ih =>
    apply List.Forall₂.cons
    · have hh := add_real (embed_real ((a.getD i 0:ℚ)/(unit:ℚ)))
        (mul_real he (embed_real ((v.getD i 0:ℚ)/(unit:ℚ))))
      push_cast at hh
      exact hh
    · exact ih


theorem nominal_center_jet (d : BulkCell) (t x : ℝ)
    :
    let z := ((2:ℝ)/5)*(x^2-1)
    let J := hornerValue (realCoeffs d t) z
    let q := (d.tube 16).center+(t-d.mid) • Point.weightedRow (d.v 16)
    lanfordRealCoeffMap q x=1-x^2*J.1 ∧
    deriv (lanfordRealCoeffMap q) x=(-2*x)*J.1+((-4:ℝ)/5*x^2*x)*J.2 := by
  dsimp only
  have hForm (y : ℝ) := affine_center_real d t y
  have he (y : ℝ) : (y^2-1)/(5/2)=((2:ℝ)/5)*(y^2-1) := by ring
  simp_rw [he] at hForm
  refine ⟨hForm x,?_⟩
  have hd : HasDerivAt (fun y : ℝ => ((2:ℝ)/5)*(y^2-1)) ((4:ℝ)/5*x) x := by
    convert (((hasDerivAt_id x).pow 2).sub_const 1).const_mul ((2:ℝ)/5) using 1 <;> simp <;> ring
  have hp := (hornerValue_deriv (realCoeffs d t) (((2:ℝ)/5)*(x^2-1))).comp x hd
  have hx := (hasDerivAt_id x).pow 2
  have hh := (hasDerivAt_const x (1:ℝ)).sub (hx.mul hp)
  have hD := (hh.congr_of_eventuallyEq (Eventually.of_forall fun y => hForm y)).deriv
  rw [hD]
  simp
  ring

/-- The identical interval readout used in the finite certificate encloses
both the actual map and the actual spatial derivative. -/
theorem jetBox_real (d : BulkCell) (t : ℝ) (S X : LanfordInterval) (x : ℝ) (q : WienerCoeffs)
    (ht : S.InReal t) (hx : X.InReal x) (hInterior : |x|<1)

    (hErr : ‖q-((d.tube 16).center+(t-d.mid) • Point.weightedRow (d.v 16))‖≤(returnError d:ℝ)) :
    let Z := jetBox (nominalCoefficients d S) (returnError d) X
    Z.1.InReal (lanfordRealCoeffMap q x) ∧ Z.2.InReal (deriv (lanfordRealCoeffMap q) x) := by
  let e := returnError d
  let z := ((2:ℝ)/5)*(x^2-1)
  let J := hornerValue (realCoeffs d t) z
  let X2 := X.mul X
  let Z := (embed (2/5)).mul (sub X2 (embed 1))
  let P := hornerBox (nominalCoefficients d S) Z
  have hX2 : X2.InReal (x^2) := pow_two x ▸ mul_real hx hx
  have hZ : Z.InReal z := by
    have h := mul_real (embed_real (2/5)) (sub_real hX2 (embed_real 1))
    simpa [z] using h
  obtain ⟨hP,hPd⟩ := hornerBox_real (realCoeffs_in_boxes d t S ht) hZ
  have hV : (sub (embed 1) (X2.mul P.1)).InReal (1-x^2*J.1) := by
    simpa only [Rat.cast_one] using sub_real (embed_real 1) (mul_real hX2 hP)
  have hS : ((((embed (-2)).mul X).mul P.1) +
        ((((embed (-4/5)).mul X2).mul X).mul P.2)).InReal
      ((-2*x)*J.1+((-4:ℝ)/5*x^2*x)*J.2) := by
    have h := add_real (mul_real (mul_real (embed_real (-2)) hx) hP)
      (mul_real (mul_real (mul_real (embed_real (-4/5)) hX2) hx) hPd)
    simpa using h
  let c := (d.tube 16).center+(t-d.mid) • Point.weightedRow (d.v 16)
  have hM := mag_real hx
  have hM0 : 0≤(mag X:ℝ) := (abs_nonneg x).trans hM
  have hE0 : 0≤(e:ℝ) := (norm_nonneg _).trans hErr
  have hp2 : x^2≤(mag X:ℝ)^2 := by
    rw [← sq_abs x]
    exact pow_le_pow_left₀ (abs_nonneg _) hM _
  have hp3 : |x|^3≤(mag X:ℝ)^3 := pow_le_pow_left₀ (abs_nonneg _) hM _
  obtain ⟨heV,heS⟩ := lanford_coeff_value_slope_errors q c hInterior
  obtain ⟨hv,hs⟩ := nominal_center_jet d t x
  change |lanfordRealCoeffMap q x-lanfordRealCoeffMap c x|≤_ at heV
  change |deriv (lanfordRealCoeffMap q) x-deriv (lanfordRealCoeffMap c) x|≤_ at heS
  change lanfordRealCoeffMap c x=1-x^2*J.1 at hv
  change deriv (lanfordRealCoeffMap c) x=(-2*x)*J.1+((-4:ℝ)/5*x^2*x)*J.2 at hs
  rw [hv] at heV
  rw [hs] at heS
  refine ⟨widen_real hV (heV.trans ?_),widen_real hS (heS.trans ?_)⟩
  · push_cast
    exact mul_le_mul (mul_le_mul_of_nonneg_left hp2 (by norm_num))
      hErr (norm_nonneg _) (by positivity)
  · push_cast
    have hCoef : (4:ℝ)/5*|x|+(4:ℝ)/5*|x|^3 ≤ (4:ℝ)/5*((mag X:ℝ)+(mag X:ℝ)^3) := by
      nlinarith only [hM,hp3]
    exact mul_le_mul hCoef hErr (norm_nonneg _) (by positivity)

theorem doubleBox_real (d : BulkCell) (t : ℝ) (S X : LanfordInterval) (x : ℝ) (q : WienerCoeffs)
    (ht : S.InReal t) (hx : X.InReal x)
    (hX : mag X<1)
    (hY : mag (jetBox (nominalCoefficients d S) (returnError d) X).1<1)

    (hErr : ‖q-((d.tube 16).center+(t-d.mid) • Point.weightedRow (d.v 16))‖≤(returnError d:ℝ)) :
    let phi := lanfordRealCoeffMap q
    let D := doubleBox d S X
    D.1.InReal (phi (phi x)-x) ∧
      D.2.InReal (deriv (fun y => phi (phi y)) x) := by
  let phi := lanfordRealCoeffMap q
  let Y := jetBox (nominalCoefficients d S) (returnError d) X
  have hXi : |x|<1 := (mag_real hx).trans_lt (by exact_mod_cast hX)
  obtain ⟨hYval,hYslope⟩ := jetBox_real d t S X x q ht hx hXi hErr
  change Y.1.InReal (phi x) at hYval
  change Y.2.InReal (deriv phi x) at hYslope
  have hYi : |phi x|<1 := (mag_real hYval).trans_lt (by exact_mod_cast hY)
  obtain ⟨hRval,hRslope⟩ := jetBox_real d t S Y.1 (phi x) q ht hYval hYi hErr
  have hd := ((lanfordRealCoeffMap_analyticAt q hYi.le).differentiableAt.hasDerivAt.comp x
    (lanfordRealCoeffMap_analyticAt q hXi.le).differentiableAt.hasDerivAt).deriv
  change deriv (fun y => phi (phi y)) x = deriv phi (phi x)*deriv phi x at hd
  refine ⟨sub_real hRval hx,?_⟩
  rw [hd,mul_comm]
  exact mul_real hYslope hRslope

#print axioms affine_center_real
#print axioms jetBox_real
#print axioms doubleBox_real
end
end FeigenbaumTangency.LanfordFlipBox
