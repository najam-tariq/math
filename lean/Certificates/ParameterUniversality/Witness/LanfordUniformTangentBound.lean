import Witness.LanfordUniformVariation

namespace FeigenbaumTangency

open Set Filter Function Polynomial LanfordPolyBox
open scoped Topology NNReal BigOperators Polynomial
noncomputable section

private theorem corrected_head (η d : WienerCoeffs) :
    lanfordWeight (η-lanfordWienerPreconditioner (d-η)) 0 =
      10*η 0-((10000:ℝ)/3669)*(d 0-η 0) := by
  rw [lanfordWeight_zero]
  change 10*(η 0-(-(d 0-η 0)+wienerMonomial 0 ((1+(1000:ℝ)/3669)*(d 0-η 0)) 0))=_
  rw [wienerMonomial_apply,if_pos rfl]
  ring

private theorem corrected_tail (η d : WienerCoeffs) (i : ℕ) :
    lanfordWeight (η-lanfordWienerPreconditioner (d-η)) (i+1)=d (i+1) := by
  rw [lanfordWeight_tail]
  change η (i+1)-(-(d (i+1)-η (i+1))+
    wienerMonomial 0 ((1+(1000:ℝ)/3669)*(d 0-η 0)) (i+1))=_
  rw [wienerMonomial_apply,if_neg (by omega)]
  ring

private theorem corrected_difference_norm (η d q : WienerCoeffs) :
    ‖lanfordWeight (η-lanfordWienerPreconditioner (d-η))-
      lanfordWeight (η-lanfordWienerPreconditioner (q-η))‖ ≤ ((273:ℝ)/100)*‖d-q‖ := by
  rw [wiener_norm_tail_eq _,wiener_norm_tail_eq (d-q),lp.coeFn_sub,Pi.sub_apply]
  simp_rw [lp.coeFn_sub,Pi.sub_apply,corrected_tail]
  rw [corrected_head,corrected_head]
  have hh : 10*η 0-(10000/3669)*(d 0-η 0)-
      (10*η 0-(10000/3669)*(q 0-η 0))=(-(10000:ℝ)/3669)*(d 0-q 0) := by ring
  rw [hh,abs_mul,abs_of_neg (by norm_num : -(10000:ℝ)/3669<0)]
  have hS : 0≤∑' n, |d (n+1)-q (n+1)| := tsum_nonneg fun _ => abs_nonneg _
  linarith only [hS,abs_nonneg (d 0-q 0)]

set_option maxHeartbeats 2000000 in
/-- A uniform variation budget for the actual tangent over
the repaired ball, valid for every unit-norm direction. -/
theorem lanfordWeightedNewton_split_tangent_variation_le
    {p v : WienerCoeffs} (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hv : ‖v‖≤1) :
    let δ := lanfordWienerReturnTangent (lanfordUnweight p) (lanfordUnweight v) -
      lanfordWienerReturnTangent (lanfordUnweight lanfordWeightedCenter) (lanfordUnweight v)
    ‖δ‖ ≤ (53:ℝ)/1000 := by
  let p₀ := lanfordWeightedCenter
  let H := lanfordUnweight p
  let H₀ := lanfordUnweight p₀
  let η := lanfordUnweight v
  let a := lanfordWienerScale H
  let a₀ := lanfordWienerScale H₀
  let e := η 0
  let P := lanfordCenterHPolynomial
  have hP : H₀=lanfordRatWiener P := lanfordWeightedCenter_HPolynomial
  have hp' : dist p p₀ ≤ (6:ℝ)/10000 := hp
  have h₀' : dist p₀ p₀ ≤ (6:ℝ)/10000 := by rw [dist_self]; norm_num
  have hD : LanfordWienerDomain H := lanfordUnweight_domain_of_weighted_dist hp'
  have hD₀ : LanfordWienerDomain H₀ := lanfordUnweight_domain_of_weighted_dist h₀'
  have hD₀P : LanfordWienerDomain (lanfordRatWiener P) := hP ▸ hD₀
  have hPdist : ‖p-p₀‖≤(6:ℝ)/10000 := by simpa only [dist_eq_norm] using hp'
  have hHdist : ‖H-lanfordRatWiener P‖≤(6:ℝ)/10000 := by
    rw [←hP,show H=lanfordUnweight p from rfl,show H₀=lanfordUnweight p₀ from rfl,←unweight_sub]
    exact (unweight_norm _).trans hPdist
  have he : ‖e‖≤(1:ℝ)/10 := by simpa only [Real.norm_eq_abs,e,η] using constantAbsBound_of_norm hv
  have hη : ‖η‖≤1 := (unweight_norm _).trans hv
  have va : LanfordVariation a a₀ ((2:ℝ)/5) (60/1000000) := by
    have ha₀ := hD₀.scale_interval
    have hA : 0≤a₀ := by have hh := ha₀.1; change _≤a₀ at hh; linarith only [hh]
    refine ⟨by simpa only [Real.norm_eq_abs,abs_of_nonneg hA] using ha₀.2,?_⟩
    change ‖(lanfordUnweight p 0-1)-(lanfordUnweight p₀ 0-1)‖≤_
    simp only [lanfordUnweight_zero,Real.norm_eq_abs]
    have hh : p 0/10-1-(p₀ 0/10-1)=(p 0-p₀ 0)/10 := by ring
    rw [hh,abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤10)]
    have h := (wiener_abs_coeff_le (p-p₀) 0).trans hPdist
    change |p 0-p₀ 0|≤_ at h
    linarith only [h]
  have vi : LanfordVariation a⁻¹ a₀⁻¹ ((2506266:ℝ)/1000000) (377/1000000) :=
    (va.inverse (by norm_num : (0:ℝ)<399/1000) hD.scale_interval.1 hD₀.scale_interval.1).enlarge
      (by norm_num) (by norm_num)
  have ve : LanfordVariation e e ((1:ℝ)/10) 0 := LanfordVariation.constant _ he
  have hA : ‖lanfordWienerInput‖≤(7:ℝ)/2 := by
    have h := wienerLine_norm 1 (5/2)
    norm_num at h
    exact h
  have vA := LanfordVariation.constant lanfordWienerInput hA
  let X := lanfordWienerX1 H
  let X₀ := lanfordWienerX1 H₀
  let Z := lanfordWienerZ X
  let Z₀ := lanfordWienerZ X₀
  let B := lanfordWienerB H
  let B₀ := lanfordWienerB H₀
  let Y := lanfordWienerX2 H
  let Y₀ := lanfordWienerX2 H₀
  let T := lanfordWienerZ Y
  let T₀ := lanfordWienerZ Y₀
  have vX : LanfordVariation X X₀ ((56:ℝ)/100) (169/1000000) := by
    have h : LanfordVariation ((a*a) • lanfordWienerInput) ((a₀*a₀) • lanfordWienerInput)
        ((56:ℝ)/100) (169/1000000) :=
      ((va.scalar_mul va).smul vA).enlarge (by norm_num) (by norm_num)
    simpa only [lanfordWienerX1,pow_two,X,X₀,H,H₀,a,a₀] using h
  have vOne := LanfordVariation.constant (wienerConst 1)
    (show ‖wienerConst 1‖≤(1:ℝ) by rw [wienerMonomial_norm]; norm_num)
  have vZ : LanfordVariation Z Z₀ ((1:ℝ)/2) (68/1000000) := by
    have h := fixedScale ((2:ℝ)/5) (vX.sub vOne)
    refine ⟨hD₀.first_argument_norm,?_⟩
    exact h.dn.trans (by norm_num [Real.norm_eq_abs])
  have vH₁ : LanfordVariation (wienerComp H Z) (wienerComp H₀ Z₀) ((1666:ℝ)/1000) (673/1000000) := by
    rw [hP]
    exact (comp_reference_bounds vZ (show (1:ℝ)/2+68/1000000≤501/1000 by norm_num)
      (by norm_num) hHdist hD₀P).enlarge (by norm_num) (by norm_num)
  have vHd₁ : LanfordVariation (wienerCompInnerDerivative H Z) (wienerCompInnerDerivative H₀ Z₀)
      ((4:ℝ)/5) (1271/1000000) := by
    rw [hP]
    exact (derivative_reference_bounds vZ (show (1:ℝ)/2+68/1000000≤501/1000 by norm_num)
      (by norm_num) hHdist lanford_center_derivative_coeff_norm center_deriv_tail).enlarge (by norm_num) (by norm_num)
  have vB : LanfordVariation B B₀ ((11:ℝ)/8) (659/1000000) := by
    have h := vOne.sub (vX.cauchy_mul vH₁)
    refine ⟨lanford_center_B_norm,?_⟩
    exact h.dn.trans (by norm_num)
  have vY : LanfordVariation Y Y₀ ((1890625:ℝ)/1000000) (1813/1000000) :=
    (vB.cauchy_mul vB).enlarge (by norm_num) (by norm_num)
  have vT : LanfordVariation T T₀ ((7:ℝ)/10) (726/1000000) := by
    have h := fixedScale ((2:ℝ)/5) (vY.sub vOne)
    exact ⟨lanford_center_Z₂_norm,h.dn.trans (by norm_num [Real.norm_eq_abs])⟩
  have vH₂ : LanfordVariation (wienerComp H T) (wienerComp H₀ T₀) ((17724:ℝ)/10000) (1892/1000000) := by
    rw [hP]
    exact (comp_reference_bounds vT (show (7:ℝ)/10+726/1000000≤701/1000 by norm_num)
      (by norm_num) hHdist hD₀P).enlarge (by norm_num) (by norm_num)
  have vHd₂ : LanfordVariation (wienerCompInnerDerivative H T) (wienerCompInnerDerivative H₀ T₀)
      ((4:ℝ)/5) (3221/1000000) := by
    rw [hP]
    exact (derivative_reference_bounds vT (show (7:ℝ)/10+726/1000000≤701/1000 by norm_num)
      (by norm_num) hHdist lanford_center_derivative_coeff_norm center_deriv_tail).enlarge (by norm_num) (by norm_num)
  have vC : LanfordVariation (lanfordWienerSquareAt H Y) (lanfordWienerSquareAt H₀ Y₀)
      ((4350944:ℝ)/1000000) (6794/1000000) :=
    (vOne.sub (vY.cauchy_mul vH₂)).enlarge (by norm_num) (by norm_num)
  have vE₁ : LanfordVariation (wienerComp η Z) (wienerComp η Z₀) 1 ((137:ℝ)/1000000) :=
    (direction_comp_bounds hη vZ (show (1:ℝ)/2+68/1000000≤501/1000 by norm_num)
      (by norm_num)).enlarge (by norm_num) (by norm_num)
  have vE₂ : LanfordVariation (wienerComp η T) (wienerComp η T₀) 1 ((2429:ℝ)/1000000) :=
    (direction_comp_bounds hη vT (show (7:ℝ)/10+726/1000000≤701/1000 by norm_num)
      (by norm_num)).enlarge (by norm_num) (by norm_num)
  let ξ := (2*a*e) • lanfordWienerInput
  let ξ₀ := (2*a₀*e) • lanfordWienerInput
  have vTwo := LanfordVariation.constant (2:ℝ) (show ‖(2:ℝ)‖≤2 by norm_num [Real.norm_eq_abs])
  have vξ : LanfordVariation ξ ξ₀ ((28:ℝ)/100) (42/1000000) :=
    (((vTwo.scalar_mul va).scalar_mul ve).smul vA).enlarge (by norm_num) (by norm_num)
  let D₁ := lanfordWienerSquareTangent H X η ξ
  let D₁₀ := lanfordWienerSquareTangent H₀ X₀ η ξ₀
  have vD₁ : LanfordVariation D₁ D₁₀ ((1076656:ℝ)/1000000) (607/1000000) := by
    exact ((vX.cauchy_mul (vE₁.add (fixedScale ((2:ℝ)/5) (vHd₁.cauchy_mul vξ)))).add
      (vξ.cauchy_mul vH₁)).neg.enlarge (by norm_num [Real.norm_eq_abs]) (by norm_num [Real.norm_eq_abs])
  let ζ := wienerMul B D₁+wienerMul D₁ B
  let ζ₀ := wienerMul B₀ D₁₀+wienerMul D₁₀ B₀
  have vζ : LanfordVariation ζ ζ₀ ((2960804:ℝ)/1000000) (3090/1000000) :=
    ((vB.cauchy_mul vD₁).add (vD₁.cauchy_mul vB)).enlarge (by norm_num) (by norm_num)
  let D₂ := lanfordWienerSquareTangent H Y η ζ
  let D₂₀ := lanfordWienerSquareTangent H₀ Y₀ η ζ₀
  have vD₂ : LanfordVariation D₂ D₂₀ ((8929641:ℝ)/1000000) (28310/1000000) := by
    exact ((vY.cauchy_mul (vE₂.add (fixedScale ((2:ℝ)/5) (vHd₂.cauchy_mul vζ)))).add
      (vζ.cauchy_mul vH₂)).neg.enlarge (by norm_num [Real.norm_eq_abs]) (by norm_num [Real.norm_eq_abs])
  have vF : LanfordVariation (-e/a^2) (-e/a₀^2) ((628137:ℝ)/1000000) (189/1000000) := by
    have h : LanfordVariation (-(e*a⁻¹*a⁻¹)) (-(e*a₀⁻¹*a₀⁻¹))
        ((628137:ℝ)/1000000) (189/1000000) :=
      (((ve.scalar_mul vi).scalar_mul vi).neg).enlarge (by norm_num) (by norm_num)
    simpa only [div_eq_mul_inv,pow_two,mul_inv_rev,neg_mul,mul_assoc] using h
  let N := a⁻¹ • D₂+(-e/a^2) • lanfordWienerSquareAt H Y
  let N₀ := a₀⁻¹ • D₂₀+(-e/a₀^2) • lanfordWienerSquareAt H₀ Y₀
  have vN : LanfordVariation N N₀ ((25113045:ℝ)/1000000) (79421/1000000) :=
    ((vi.smul vD₂).add (vF.smul vC)).enlarge (by norm_num) (by norm_num)
  have hQ : ‖lanfordWienerDivide N-lanfordWienerDivide N₀‖≤
      ((2:ℝ)/3)*(79421/1000000) := by
    rw [←lanfordWienerDivideCLM_apply N,←lanfordWienerDivideCLM_apply N₀,←map_sub,lanfordWienerDivideCLM_apply]
    exact (lanfordWienerDivide_norm _).trans (mul_le_mul_of_nonneg_left vN.dn (by norm_num))
  exact hQ.trans (by norm_num)

theorem lanfordWeightedNewton_tangent_variation_le
    {p v : WienerCoeffs} (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hv : ‖v‖≤1) :
    ‖lanfordWeightedNewtonTangent p v-
      lanfordWeightedNewtonTangent lanfordWeightedCenter v‖ ≤ (15:ℝ)/100 := by
  let η := lanfordUnweight v
  let d := lanfordWienerReturnTangent (lanfordUnweight p) η
  let q := lanfordWienerReturnTangent (lanfordUnweight lanfordWeightedCenter) η
  have hQ : ‖d-q‖≤(53:ℝ)/1000 := lanfordWeightedNewton_split_tangent_variation_le hp hv
  have hn := corrected_difference_norm η d q
  exact (hn.trans (mul_le_mul_of_nonneg_left hQ (by norm_num))).trans (by norm_num)

#print axioms lanfordWeightedNewton_split_tangent_variation_le
#print axioms lanfordWeightedNewton_tangent_variation_le

end
end FeigenbaumTangency
