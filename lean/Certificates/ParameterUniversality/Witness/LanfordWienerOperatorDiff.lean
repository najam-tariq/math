import Witness.LanfordWienerSubstitutionDiff

namespace FeigenbaumTangency

open Set Filter Function
open scoped Topology NNReal BigOperators
noncomputable section

private theorem wienerMul_hasDerivAt
    {f g : ℝ→WienerCoeffs} {f' g' : WienerCoeffs} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => wienerMul (f s) (g s))
      (wienerMul (f t) g'+wienerMul f' (g t)) t :=
  (wienerMul_isBoundedBilinear.hasFDerivAt _).comp_hasDerivAt t (hf.prodMk hg)

theorem wienerComp_hasDerivAt
    {H Z : ℝ→WienerCoeffs} {η ξ : WienerCoeffs} {t : ℝ}
    (hH : HasDerivAt H η t) (hZ : HasDerivAt Z ξ t) (hDom : ‖Z t‖<1) :
    HasDerivAt (fun s => wienerComp (H s) (Z s))
      (wienerComp η (Z t)+wienerMul (wienerCompInnerDerivative (H t) (Z t)) ξ) t := by
  have hh := (wienerComp_hasFDerivAt (H t,Z t) hDom).comp_hasDerivAt t (hH.prodMk hZ)
  rw [wienerCompDifferential_apply _ _ hDom] at hh
  exact hh

def lanfordWienerSquareTangent (H X η ξ : WienerCoeffs) : WienerCoeffs :=
  -(wienerMul X
      (wienerComp η (lanfordWienerZ X) +
        ((2:ℝ)/5) • wienerMul (wienerCompInnerDerivative H (lanfordWienerZ X)) ξ) +
    wienerMul ξ (wienerComp H (lanfordWienerZ X)))

theorem lanfordWienerSquareAt_hasDerivAt
    {H X : ℝ→WienerCoeffs} {η ξ : WienerCoeffs} {t : ℝ}
    (hH : HasDerivAt H η t) (hX : HasDerivAt X ξ t) (hDom : ‖lanfordWienerZ (X t)‖<1) :
    HasDerivAt (fun s => lanfordWienerSquareAt (H s) (X s))
      (lanfordWienerSquareTangent (H t) (X t) η ξ) t := by
  have hZ : HasDerivAt (fun s => lanfordWienerZ (X s)) (((2:ℝ)/5) • ξ) t := by
    simpa only [lanfordWienerZ,Pi.smul_apply] using
      (hX.sub_const (wienerConst 1)).const_smul ((2:ℝ)/5)
  have hC := wienerComp_hasDerivAt hH hZ hDom
  have hh := (wienerMul_hasDerivAt hX hC).const_sub (wienerConst 1)
  simpa only [lanfordWienerSquareAt,lanfordWienerZ,lanfordWienerSquareTangent,
    wienerMul_smul_right] using hh

/-- The exact tangent of the normalized coefficient return.
The two occurrences of the real scale derivative use the
unweighted constant coefficient of the direction. -/
def lanfordWienerReturnTangent (H η : WienerCoeffs) : WienerCoeffs :=
  let a := lanfordWienerScale H
  let da := η 0
  let ξ₁ := (2*a*da) • lanfordWienerInput
  let B := lanfordWienerB H
  let dB := lanfordWienerSquareTangent H (lanfordWienerX1 H) η ξ₁
  let ξ₂ := wienerMul B dB+wienerMul dB B
  let C := lanfordWienerSquareAt H (lanfordWienerX2 H)
  let dC := lanfordWienerSquareTangent H (lanfordWienerX2 H) η ξ₂
  lanfordWienerDivide (a⁻¹ • dC+(-da/a^2) • C)

theorem lanfordWienerReturn_hasDerivAt
    {H : ℝ→WienerCoeffs} {η : WienerCoeffs} {t : ℝ}
    (hH : HasDerivAt H η t) (D : LanfordWienerDomain (H t)) :
    HasDerivAt (fun s => lanfordWienerReturn (H s)) (lanfordWienerReturnTangent (H t) η) t := by
  have hA : HasDerivAt (fun s => lanfordWienerScale (H s)) (η 0) t :=
    ((wienerCoeffCLM 0).hasFDerivAt.comp_hasDerivAt t hH).sub_const 1
  have ha : lanfordWienerScale (H t)≠0 := by
    have h := D.scale_interval.1
    linarith only [h]
  have hX₁ : HasDerivAt (fun s => lanfordWienerX1 (H s))
      ((2*lanfordWienerScale (H t)*η 0) • lanfordWienerInput) t := by
    simpa only [lanfordWienerX1,Nat.cast_ofNat,Nat.reduceSubDiff,pow_one] using
      (hA.pow 2).smul_const lanfordWienerInput
  have hB := lanfordWienerSquareAt_hasDerivAt hH hX₁
    (D.first_argument_norm.trans_lt (by norm_num))
  have hX₂ := wienerMul_hasDerivAt hB hB
  have hC := lanfordWienerSquareAt_hasDerivAt hH hX₂
    (D.second_argument_norm.trans_lt (by norm_num))
  have hd := ((hA.inv ha).smul hC).const_add (wienerConst 1)
  have hh := lanfordWienerDivideCLM.hasFDerivAt.comp_hasDerivAt t hd
  simpa only [lanfordWienerReturnTangent,lanfordWienerReturn,lanfordWienerDivideCLM_apply,
    lanfordWienerNumerator,lanfordWienerX2,lanfordWienerB] using hh

/-- Explicit direction of the actual weighted Newton map
used in the finite-column and tail estimates. -/
def lanfordWeightedNewtonTangent (p v : WienerCoeffs) : WienerCoeffs :=
  let H := lanfordUnweight p
  let η := lanfordUnweight v
  lanfordWeight (η-lanfordWienerPreconditioner (lanfordWienerReturnTangent H η-η))

private def wienerConstCLM : ℝ →L[ℝ] WienerCoeffs :=
  lp.singleContinuousLinearMap ℝ (fun _ : ℕ => ℝ) 1 0

private theorem wienerConstCLM_apply (r : ℝ) : wienerConstCLM r=wienerConst r := rfl

private theorem lanfordUnweight_hasDerivAt {p : ℝ→WienerCoeffs} {v : WienerCoeffs} {t : ℝ}
    (hp : HasDerivAt p v t) :
    HasDerivAt (fun s => lanfordUnweight (p s)) (lanfordUnweight v) t := by
  have h := ((wienerCoeffCLM 0).hasFDerivAt.comp_hasDerivAt t hp).const_mul (-(9:ℝ)/10)
  have hh := wienerConstCLM.hasFDerivAt.comp_hasDerivAt t h
  simpa only [lanfordUnweight,wienerConstCLM_apply,wienerCoeffCLM_apply,Function.comp_apply,neg_div]
    using hp.add hh

private theorem lanfordWeight_hasDerivAt {p : ℝ→WienerCoeffs} {v : WienerCoeffs} {t : ℝ}
    (hp : HasDerivAt p v t) :
    HasDerivAt (fun s => lanfordWeight (p s)) (lanfordWeight v) t := by
  have h := ((wienerCoeffCLM 0).hasFDerivAt.comp_hasDerivAt t hp).const_mul 9
  have hh := wienerConstCLM.hasFDerivAt.comp_hasDerivAt t h
  exact hp.add hh

private theorem lanfordWienerPreconditioner_hasDerivAt {p : ℝ→WienerCoeffs}
    {v : WienerCoeffs} {t : ℝ} (hp : HasDerivAt p v t) :
    HasDerivAt (fun s => lanfordWienerPreconditioner (p s)) (lanfordWienerPreconditioner v) t := by
  have h := ((wienerCoeffCLM 0).hasFDerivAt.comp_hasDerivAt t hp).const_mul (1+(1000:ℝ)/3669)
  have hh := wienerConstCLM.hasFDerivAt.comp_hasDerivAt t h
  exact hp.neg.add hh

/-- The candidate derivative calculation is the actual
derivative along every real curve through the repaired
ball, in particular along every affine direction. -/
theorem lanfordWeightedNewton_hasDerivAt
    {p : ℝ→WienerCoeffs} {v : WienerCoeffs} {t : ℝ}
    (h : HasDerivAt p v t) (D : LanfordWienerDomain (lanfordUnweight (p t))) :
    HasDerivAt (fun s => lanfordWeightedNewton (p s)) (lanfordWeightedNewtonTangent (p t) v) t := by
  have hH := lanfordUnweight_hasDerivAt h
  have hR := lanfordWienerReturn_hasDerivAt hH D
  have hP := lanfordWienerPreconditioner_hasDerivAt (hR.sub hH)
  exact lanfordWeight_hasDerivAt (hH.sub hP)

#print axioms lanfordWienerSquareAt_hasDerivAt
#print axioms lanfordWienerReturn_hasDerivAt
#print axioms lanfordWeightedNewton_hasDerivAt

end
end FeigenbaumTangency
