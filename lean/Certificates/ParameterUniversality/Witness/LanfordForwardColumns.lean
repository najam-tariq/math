import Witness.LanfordForwardPrefix

namespace FeigenbaumTangency
noncomputable section
open Set
open LanfordGrid

private theorem wienerMul_zero_left' (H : WienerCoeffs) : wienerMul 0 H=0 := by
  change wienerMulCLM 0 H=0
  rw [map_zero,ContinuousLinearMap.zero_apply]

private theorem wienerMul_zero_right' (H : WienerCoeffs) : wienerMul H 0=0 := by
  rw [wienerMul_comm,wienerMul_zero_left']

private theorem unweight_monomial_tail {j : ℕ} (hj : 0 < j) :
    lanfordUnweight (wienerMonomial j 1)=wienerMonomial j 1 := by
  apply lp.ext
  funext n
  cases n with
  | zero => simp [wienerMonomial_apply,hj.ne]
  | succ n => exact lanfordUnweight_tail _ _

set_option maxHeartbeats 1200000 in
/-- On the exterior domain the high columns of the actual, unpreconditioned
return use just two powers of the corresponding substitution arguments. -/
theorem lanford_forward_tail_column_geometric
    {p : WienerCoeffs}
    (hD : LanfordForwardDomain (lanfordUnweight p))
    (ha : (29:ℝ)/100≤lanfordWienerScale (lanfordUnweight p))
    (hX : ‖lanfordWienerX1 (lanfordUnweight p)‖≤1)
    (hB : ‖lanfordWienerB (lanfordUnweight p)‖≤2)
    (hH : ‖lanfordUnweight p‖≤3)
    (hZ₁ : ‖lanfordWienerZ (lanfordWienerX1 (lanfordUnweight p))‖≤(51:ℝ)/100)
    (hZ₂ : ‖lanfordWienerZ (lanfordWienerX2 (lanfordUnweight p))‖≤(3:ℝ)/4)
    {j : ℕ} (hj : 0 < j) :
    ‖fderiv ℝ lanfordWeightedReturn p (wienerMonomial j 1)‖≤
      100*((3:ℝ)/4)^j+2100*((51:ℝ)/100)^j := by
  let H := lanfordUnweight p
  let η := wienerMonomial j 1
  let a := lanfordWienerScale H
  let X₁ := lanfordWienerX1 H
  let B := lanfordWienerB H
  let X₂ := lanfordWienerX2 H
  let Z₁ := lanfordWienerZ X₁
  let Z₂ := lanfordWienerZ X₂
  let U₁ := ((51:ℝ)/100)^j
  let U₂ := ((3:ℝ)/4)^j
  have hU₁ : 0≤U₁ := by dsimp [U₁]; positivity
  have hU₂ : 0≤U₂ := by dsimp [U₂]; positivity
  have hη : η 0=0 := by simp [η,wienerMonomial_apply,hj.ne]
  have hX₂ : ‖X₂‖≤4 := by
    change ‖wienerMul B B‖≤_
    exact (wienerMul_norm_le _ _).trans ((mul_le_mul hB hB (norm_nonneg _) (by norm_num)).trans
      (by norm_num))
  have hPow₁ : ‖wienerComp η Z₁‖≤U₁ := by
    rw [show η=wienerMonomial j 1 from rfl,wienerComp_monomial_one]
    exact (wienerPow_norm_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hZ₁ _)
  have hPow₂ : ‖wienerComp η Z₂‖≤U₂ := by
    rw [show η=wienerMonomial j 1 from rfl,wienerComp_monomial_one]
    exact (wienerPow_norm_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hZ₂ _)
  have hComp₂ : ‖wienerComp H Z₂‖≤3 :=
    (wienerComp_norm_le _ _ (hZ₂.trans (by norm_num))).trans hH
  have hDer : ‖wienerCompInnerDerivative H Z₂‖≤12 := by
    refine (wienerCompInnerDerivative_norm_le hZ₂ (by norm_num)).trans ?_
    have hTail := (wienerTail_sum_le_norm H).trans hH
    exact (mul_le_mul_of_nonneg_left hTail (by norm_num)).trans_eq (by norm_num)
  let dB := lanfordWienerSquareTangent H X₁ η 0
  let ξ₂ := wienerMul B dB+wienerMul dB B
  let dC := lanfordWienerSquareTangent H X₂ η ξ₂
  have hDB : ‖dB‖≤U₁ := by
    change ‖lanfordWienerSquareTangent H X₁ η 0‖≤_
    simp only [lanfordWienerSquareTangent,wienerMul_zero_right',wienerMul_zero_left',smul_zero,
      add_zero,norm_neg]
    exact (wienerMul_norm_le _ _).trans ((mul_le_mul hX hPow₁ (norm_nonneg _) (by norm_num)).trans_eq
      (one_mul _))
  have hDX₂ : ‖ξ₂‖≤4*U₁ := by
    change ‖wienerMul B dB+wienerMul dB B‖≤_
    have hh := norm_add_le (wienerMul B dB) (wienerMul dB B)
    have hL := (wienerMul_norm_le _ _).trans (mul_le_mul hB hDB (norm_nonneg _) (by norm_num))
    have hR := (wienerMul_norm_le _ _).trans (mul_le_mul hDB hB (norm_nonneg _) hU₁)
    linarith only [hh,hL,hR]
  have hQD : ‖wienerMul (wienerCompInnerDerivative H Z₂) ξ₂‖≤12*(4*U₁) :=
    (wienerMul_norm_le _ _).trans (mul_le_mul hDer hDX₂ (norm_nonneg _) (by norm_num))
  have hM : ‖wienerComp η Z₂+((2:ℝ)/5) • wienerMul (wienerCompInnerDerivative H Z₂) ξ₂‖≤
      U₂+((2:ℝ)/5)*(12*(4*U₁)) := by
    have hh := norm_add_le (wienerComp η Z₂) (((2:ℝ)/5) • wienerMul (wienerCompInnerDerivative H Z₂) ξ₂)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num)] at hh
    linarith only [hh,hPow₂,hQD]
  have hDC : ‖dC‖≤4*U₂+89*U₁ := by
    change ‖-(wienerMul X₂ (wienerComp η Z₂+
        ((2:ℝ)/5) • wienerMul (wienerCompInnerDerivative H Z₂) ξ₂)+
      wienerMul ξ₂ (wienerComp H Z₂))‖≤_
    rw [norm_neg]
    refine (norm_add_le _ _).trans ?_
    have hL := (wienerMul_norm_le _ _).trans (mul_le_mul hX₂ hM (norm_nonneg _) (by norm_num))
    have hR := (wienerMul_norm_le _ _).trans
      (mul_le_mul hDX₂ hComp₂ (norm_nonneg _) (mul_nonneg (by norm_num) hU₁))
    linarith only [hL,hR,hU₁]
  have ha' : (29:ℝ)/100≤a := ha
  have ha₀ : 0<a := by linarith only [ha']
  have hai : |a⁻¹|≤(345:ℝ)/100 := by
    rw [abs_of_pos (inv_pos.mpr ha₀),inv_eq_one_div,div_le_iff₀ ha₀]
    linarith only [ha']
  have hRetEq : lanfordWienerReturnTangent H η=lanfordWienerDivide (a⁻¹ • dC) := by
    unfold lanfordWienerReturnTangent
    simp only [hη,mul_zero,zero_smul,neg_zero,zero_div,add_zero]
    rfl
  have hRresult : ‖lanfordWienerReturnTangent H η‖≤
      ((2:ℝ)/3)*(((345:ℝ)/100)*(4*U₂+89*U₁)) := by
    rw [hRetEq]
    refine (lanfordWienerDivide_norm _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul hai hDC (norm_nonneg _) (by norm_num)
  rw [lanfordWeightedReturn_fderiv_apply_forward hD,unweight_monomial_tail hj]
  change ‖lanfordWeight (lanfordWienerReturnTangent H η)‖≤100*U₂+2100*U₁
  exact ((lanfordWeight_norm_for_modulus _).trans (mul_le_mul_of_nonneg_left hRresult
    (by norm_num))).trans (by linarith only [hU₁,hU₂])

/-- On the exterior test domain, checking the first sixteen columns is
enough for the operator bound. The other columns are bounded by two. -/
theorem lanford_forward_derivative_bound_of_first_sixteen
    {p : WienerCoeffs} (hD : LanfordForwardDomain (lanfordUnweight p))
    (ha : (29:ℝ)/100≤lanfordWienerScale (lanfordUnweight p))
    (hX : ‖lanfordWienerX1 (lanfordUnweight p)‖≤1)
    (hB : ‖lanfordWienerB (lanfordUnweight p)‖≤2)
    (hH : ‖lanfordUnweight p‖≤3)
    (hZ₁ : ‖lanfordWienerZ (lanfordWienerX1 (lanfordUnweight p))‖≤(51:ℝ)/100)
    (hZ₂ : ‖lanfordWienerZ (lanfordWienerX2 (lanfordUnweight p))‖≤(3:ℝ)/4)
    {L : ℝ} (hL : 2≤L)
    (hFirst : ∀ j<16, ‖fderiv ℝ lanfordWeightedReturn p (wienerMonomial j 1)‖≤L) :
    ‖fderiv ℝ lanfordWeightedReturn p‖≤L := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by linarith only [hL])
  apply norm_le_of_wiener_columns
  intro j
  by_cases hj : j<16
  · exact hFirst j hj
  · have h := lanford_forward_tail_column_geometric hD ha hX hB hH hZ₁ hZ₂ (j:=j) (by omega)
    have hr₁ : ((51:ℝ)/100)^j≤((51:ℝ)/100)^16 :=
      pow_right_anti₀ (by norm_num) (by norm_num) (by omega)
    have hr₂ : ((3:ℝ)/4)^j≤((3:ℝ)/4)^16 :=
      pow_right_anti₀ (by norm_num) (by norm_num) (by omega)
    exact (h.trans (add_le_add (mul_le_mul_of_nonneg_left hr₂ (by norm_num))
      (mul_le_mul_of_nonneg_left hr₁ (by norm_num)))).trans ((show 100*((3:ℝ)/4)^16+2100*((51:ℝ)/100)^16≤2 by norm_num).trans hL)

#print axioms lanford_forward_tail_column_geometric
#print axioms lanford_forward_derivative_bound_of_first_sixteen

end
end FeigenbaumTangency
