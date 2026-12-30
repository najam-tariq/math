import Witness.LanfordTangentCriterion

namespace FeigenbaumTangency

open Set Filter Function
open scoped Topology NNReal BigOperators
noncomputable section

/-- A bounded linear map on the actual weighted l1 space
has its uniform norm bounded by the norms of the unit
coefficient columns. This includes all infinite directions. -/
theorem wiener_norm_le_of_columns
    (L : WienerCoeffs →L[ℝ] WienerCoeffs) {K : ℝ}
    (hCol : ∀ n, ‖L (wienerMonomial n 1)‖≤K) (v : WienerCoeffs) :
    ‖L v‖≤K*‖v‖ := by
  let f := fun n : ℕ => wienerMonomial n (v n)
  have hf : HasSum f v := lp.hasSum_single (by norm_num) v
  have h : L v = ∑' n, L (f n) := (congrArg L hf.tsum_eq.symm).trans (L.map_tsum hf.summable)
  have hB (n : ℕ) : ‖L (f n)‖≤K*|v n| := by
    have he : f n=v n • wienerMonomial n 1 := by
      rw [wienerMonomial_smul,mul_one]
    rw [he,map_smul,norm_smul,Real.norm_eq_abs,mul_comm K]
    exact mul_le_mul_of_nonneg_left (hCol n) (abs_nonneg _)
  have hs := (wiener_abs_summable v).mul_left K
  have hNorm := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hB hs
  rw [h,wiener_norm_eq v,←tsum_mul_left]
  exact (norm_tsum_le_tsum_norm hNorm).trans (hNorm.tsum_le_tsum hB hs)

private def coefficientZeroInsertion : ℝ →L[ℝ] WienerCoeffs :=
  lp.singleContinuousLinearMap ℝ (fun _ : ℕ => ℝ) 1 0

private def unweightCLM : WienerCoeffs →L[ℝ] WienerCoeffs :=
  ContinuousLinearMap.id ℝ WienerCoeffs+
    coefficientZeroInsertion.comp ((-((9:ℝ)/10)) • wienerCoeffCLM 0)

private def weightCLM : WienerCoeffs →L[ℝ] WienerCoeffs :=
  ContinuousLinearMap.id ℝ WienerCoeffs+
    coefficientZeroInsertion.comp ((9:ℝ) • wienerCoeffCLM 0)

private def preconditionerCLM : WienerCoeffs →L[ℝ] WienerCoeffs :=
  -ContinuousLinearMap.id ℝ WienerCoeffs+
    coefficientZeroInsertion.comp ((1+(1000:ℝ)/3669) • wienerCoeffCLM 0)

private theorem wienerMul_differentiableAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E→WienerCoeffs} {x : E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y => wienerMul (f y) (g y)) x :=
  (wienerMul_isBoundedBilinear.hasFDerivAt _).differentiableAt.comp x (hf.prodMk hg)

private theorem lanfordWienerSquareAt_differentiableAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H X : E→WienerCoeffs} {x : E} (hH : DifferentiableAt ℝ H x) (hX : DifferentiableAt ℝ X x)
    (hZ : ‖lanfordWienerZ (X x)‖<1) :
    DifferentiableAt ℝ (fun y => lanfordWienerSquareAt (H y) (X y)) x := by
  have hZg : DifferentiableAt ℝ (fun y => lanfordWienerZ (X y)) x := by
    simpa only [lanfordWienerZ,Pi.smul_apply] using (hX.sub_const (wienerConst 1)).const_smul ((2:ℝ)/5)
  have hC := (wienerComp_hasFDerivAt (H x,lanfordWienerZ (X x)) hZ).differentiableAt.comp x
    (hH.prodMk hZg)
  have hM := wienerMul_differentiableAt hX hC
  exact (differentiableAt_const (c:=wienerConst 1)).sub hM

private theorem lanfordWienerReturn_differentiableAt {H : WienerCoeffs} (D : LanfordWienerDomain H) :
    DifferentiableAt ℝ lanfordWienerReturn H := by
  have ha : DifferentiableAt ℝ lanfordWienerScale H := (wienerCoeffCLM 0).differentiableAt.sub_const 1
  have hA₀ : lanfordWienerScale H ≠ 0 := by have hh := D.scale_interval.1; linarith only [hh]
  have hX₁ : DifferentiableAt ℝ lanfordWienerX1 H := (ha.pow 2).smul_const _
  have hB : DifferentiableAt ℝ lanfordWienerB H :=
    lanfordWienerSquareAt_differentiableAt differentiableAt_id hX₁ (D.first_argument_norm.trans_lt (by norm_num))
  have hX₂ : DifferentiableAt ℝ lanfordWienerX2 H := wienerMul_differentiableAt hB hB
  have hC := lanfordWienerSquareAt_differentiableAt differentiableAt_id hX₂
    (D.second_argument_norm.trans_lt (by norm_num))
  have hN : DifferentiableAt ℝ lanfordWienerNumerator H := (differentiableAt_const (c:=wienerConst 1)).add ((ha.inv hA₀).smul hC)
  exact lanfordWienerDivideCLM.differentiableAt.comp H hN

/-- The weighted operator is Fréchet differentiable at each
point of the repaired coefficient ball. -/
theorem lanfordWeightedNewton_differentiableAt {p : WienerCoeffs}
    (D : LanfordWienerDomain (lanfordUnweight p)) : DifferentiableAt ℝ lanfordWeightedNewton p := by
  have hU : DifferentiableAt ℝ lanfordUnweight p := unweightCLM.differentiableAt
  have hR := (lanfordWienerReturn_differentiableAt D).comp p hU
  have hJ := preconditionerCLM.differentiableAt.comp p (hR.sub hU)
  exact weightCLM.differentiableAt.comp p (hU.sub hJ)

/-- The certified directional formula is the action of the
Fréchet derivative, so the column proof applies to it. -/
theorem lanfordWeightedNewton_tangent_eq_fderiv {p : WienerCoeffs}
    (D : LanfordWienerDomain (lanfordUnweight p)) (v : WienerCoeffs) :
    lanfordWeightedNewtonTangent p v=fderiv ℝ lanfordWeightedNewton p v := by
  let g := fun t : ℝ => p+t • v
  have hg : HasDerivAt g v 0 := by
    simpa only [g,id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add p
  have hgp : g 0=p := by simp [g]
  have hD : LanfordWienerDomain (lanfordUnweight (g 0)) := by rwa [hgp]
  have hL := lanfordWeightedNewton_hasDerivAt hg hD
  have hR := (lanfordWeightedNewton_differentiableAt D).hasFDerivAt.comp_hasDerivAt_of_eq 0 hg hgp.symm
  rw [hgp] at hL
  exact hL.unique hR

/-- Once the finite and tail estimates cover every unit
column on the ball, the actual operator is a contraction. -/
theorem lanfordWeightedNewton_lipschitz_of_columns
    (h : ∀ p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000), ∀ j : ℕ,
      ‖lanfordWeightedNewtonTangent p (wienerMonomial j 1)‖≤(9:ℝ)/10) :
    LipschitzOnWith ((9:ℝ≥0)/10) lanfordWeightedNewton
      (Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000)) := by
  apply lanfordWeightedNewton_lipschitz_of_tangent
  intro p hp v
  have D := lanfordUnweight_domain_of_weighted_dist (Metric.mem_closedBall.mp hp)
  rw [lanfordWeightedNewton_tangent_eq_fderiv D]
  have hh (j : ℕ) : ‖(fderiv ℝ lanfordWeightedNewton p) (wienerMonomial j 1)‖≤(9:ℝ)/10 := by
    rw [←lanfordWeightedNewton_tangent_eq_fderiv D]
    exact h p hp j
  simpa only [NNReal.coe_div,NNReal.coe_ofNat] using wiener_norm_le_of_columns _ hh v

#print axioms wiener_norm_le_of_columns
#print axioms lanfordWeightedNewton_differentiableAt
#print axioms lanfordWeightedNewton_tangent_eq_fderiv
#print axioms lanfordWeightedNewton_lipschitz_of_columns

end
end FeigenbaumTangency
