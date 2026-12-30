import Witness.LanfordWienerColumns

namespace FeigenbaumTangency

open Set Filter Function
open scoped Topology NNReal BigOperators
noncomputable section

private theorem coefficient_geometric_majorant {R : ℝ} (hR : 0≤R) (hR₁ : R<1) (n : ℕ) :
    ((n+1:ℕ):ℝ)*R^n ≤ 1/(1-R) := by
  have h : Summable (fun i : ℕ => R^i) := summable_geometric_of_lt_one hR hR₁
  calc
    _ = ∑ i∈Finset.range (n+1), R^n := by simp [nsmul_eq_mul]
    _ ≤ ∑ i∈Finset.range (n+1), R^i := by
      apply Finset.sum_le_sum
      intro i hi
      exact pow_right_anti₀ hR hR₁.le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    _ ≤ ∑' i : ℕ, R^i := h.sum_le_tsum _ (fun _ _ => by positivity)
    _ = _ := by rw [tsum_geometric_of_lt_one hR hR₁,one_div]

/-- The differentiated series in a strict disk is controlled
by the weighted coefficient mass, including infinitely many
terms and without a summability premise on the bare derivative. -/
theorem wienerCompInnerDerivative_norm_le {H Z : WienerCoeffs} {R : ℝ}
    (hZ : ‖Z‖ ≤ R) (hR₁ : R<1) :
    ‖wienerCompInnerDerivative H Z‖ ≤ (1/(1-R))*(∑' n, |H (n+1)|) := by
  have hR : 0≤R := (norm_nonneg _).trans hZ
  have hs := wienerCompInnerDerivative_terms_norm_summable H Z (hZ.trans_lt hR₁)
  unfold wienerCompInnerDerivative
  refine (norm_tsum_le_tsum_norm hs).trans ?_
  rw [←tsum_mul_left]
  refine hs.tsum_le_tsum (fun n => ?_) ((wiener_abs_tail_summable H).mul_left _)
  rw [norm_smul,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0:ℝ)≤((n+1:ℕ):ℝ))]
  have hh : ‖wienerPow Z n‖≤R^n :=
    (wienerPow_norm_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hZ _)
  calc
    _ ≤ (((n+1:ℕ):ℝ)*|H (n+1)|)*R^n := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = (((n+1:ℕ):ℝ)*R^n)*|H (n+1)| := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (coefficient_geometric_majorant hR hR₁ n) (abs_nonneg _)

theorem wienerComp_monomial_one (Z : WienerCoeffs) (j : ℕ) :
    wienerComp (wienerMonomial j 1) Z = wienerPow Z j := by
  unfold wienerComp
  rw [tsum_eq_single j]
  · simp [wienerMonomial_apply]
  · intro i hi
    simp [wienerMonomial_apply,hi]

private theorem lanfordUnweight_monomial_pos {j : ℕ} (hj : 0<j) :
    lanfordUnweight (wienerMonomial j 1)=wienerMonomial j 1 := by
  apply lp.ext
  funext n
  cases n with
  | zero => simp [wienerMonomial_apply,hj.ne]
  | succ n => exact lanfordUnweight_tail _ _

private theorem weighted_newton_tail_head
    (η d : WienerCoeffs) (hη : η 0=0) :
    lanfordWeight (η-lanfordWienerPreconditioner (d-η)) 0 = -(10000:ℝ)/3669*d 0 := by
  rw [lanfordWeight_zero]
  change 10*(η 0-(-(d 0-η 0)+wienerMonomial 0 ((1+(1000:ℝ)/3669)*(d 0-η 0)) 0))=_
  rw [wienerMonomial_apply,if_pos rfl,hη]
  ring

private theorem weighted_newton_tail_tail (η d : WienerCoeffs) (n : ℕ) :
    lanfordWeight (η-lanfordWienerPreconditioner (d-η)) (n+1)=d (n+1) := by
  rw [lanfordWeight_tail]
  change η (n+1)-(-(d (n+1)-η (n+1))+
    wienerMonomial 0 ((1+(1000:ℝ)/3669)*(d 0-η 0)) (n+1))=_
  rw [wienerMonomial_apply,if_neg (by omega)]
  ring

/-- On tail directions, the identity part cancels the
preconditioner identity; only the corrected return remains. -/
theorem weighted_newton_tail_norm_le (η d : WienerCoeffs) (hη : η 0=0) :
    ‖lanfordWeight (η-lanfordWienerPreconditioner (d-η))‖≤3*‖d‖ := by
  rw [wiener_norm_tail_eq (lanfordWeight _),wiener_norm_tail_eq d,weighted_newton_tail_head η d hη]
  simp_rw [weighted_newton_tail_tail]
  rw [abs_mul,abs_of_neg (by norm_num : -(10000:ℝ)/3669<0)]
  have h : 0 ≤ ∑' n, |d (n+1)| := tsum_nonneg (fun _ => abs_nonneg _)
  linarith only [h,abs_nonneg (d 0)]

private theorem wienerMul_zero_left (H : WienerCoeffs) : wienerMul 0 H=0 := by
  apply lp.ext
  funext n
  change wienerMul 0 H n=0
  simp only [wienerMul_apply,lp.coeFn_zero,Pi.zero_apply,zero_mul,Finset.sum_const_zero]

private theorem wienerMul_zero_right (H : WienerCoeffs) : wienerMul H 0=0 := by
  rw [wienerMul_comm,wienerMul_zero_left]

/-- High columns require no numerical polynomial replay.
The constant direction is zero, and only two geometric
powers remain. The bound is uniform on the repaired ball. -/
theorem lanfordWeightedNewton_tail_geometric
    {p : WienerCoeffs} (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    {R : ℝ} (hR : ‖lanfordWienerZ (lanfordWienerX2 (lanfordUnweight p))‖≤R)
    {j : ℕ} (hj : 0<j) :
    ‖lanfordWeightedNewtonTangent p (wienerMonomial j 1)‖ ≤
      3*((2:ℝ)/3*(251/100*(222/100*R^j+75/10*((1:ℝ)/2)^j))) := by
  let H := lanfordUnweight p
  let η := wienerMonomial j 1
  let a := lanfordWienerScale H
  let X₁ := lanfordWienerX1 H
  let B := lanfordWienerB H
  let X₂ := lanfordWienerX2 H
  let Z₁ := lanfordWienerZ X₁
  let Z₂ := lanfordWienerZ X₂
  let U₁ := ((1:ℝ)/2)^j
  let U₂ := R^j
  have hU₁ : 0≤U₁ := by dsimp [U₁]; positivity
  have hR0 : 0≤R := (norm_nonneg _).trans hR
  have hU₂ : 0≤U₂ := pow_nonneg hR0 _
  have hj₀ : 0<j := by omega
  have hη : η 0=0 := by simp [η,wienerMonomial_apply,hj₀.ne]
  have hD : LanfordWienerDomain H := lanfordUnweight_domain_of_weighted_dist hp
  have hX₁ : ‖X₁‖≤(56:ℝ)/100 := hD.first_input_norm
  have hB : ‖B‖≤(1487:ℝ)/1000 := hD.first_output_norm
  have hX₂ : ‖X₂‖≤(222:ℝ)/100 := by
    change ‖wienerMul B B‖≤_
    exact (wienerMul_norm_le _ _).trans ((mul_le_mul hB hB (norm_nonneg _) (by norm_num)).trans (by norm_num))
  have hZ₁ : ‖Z₁‖≤(1:ℝ)/2 := hD.first_argument_norm
  have hZ₂ : ‖Z₂‖≤(81:ℝ)/100 := hD.second_argument_norm
  have hPow₁ : ‖wienerComp η Z₁‖≤U₁ := by
    rw [show η=wienerMonomial j 1 from rfl,wienerComp_monomial_one]
    exact (wienerPow_norm_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hZ₁ _)
  have hPow₂ : ‖wienerComp η Z₂‖≤U₂ := by
    rw [show η=wienerMonomial j 1 from rfl,wienerComp_monomial_one]
    exact (wienerPow_norm_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hR _)
  have hH : ‖H‖≤(1932:ℝ)/1000 := by
    rw [wiener_norm_tail_eq,abs_of_nonneg (by have hh:=hD.constant_lower; linarith only [hh])]
    linarith only [hD.constant_upper,hD.tail_bound]
  have hComp₂ : ‖wienerComp H Z₂‖≤(1932:ℝ)/1000 :=
    (wienerComp_norm_le _ _ (hZ₂.trans (by norm_num))).trans hH
  have hDer : ‖wienerCompInnerDerivative H Z₂‖≤(28:ℝ)/10 :=
    (wienerCompInnerDerivative_norm_le hZ₂ (by norm_num)).trans
      ((mul_le_mul_of_nonneg_left hD.tail_bound (by norm_num)).trans (by norm_num))
  let dB := lanfordWienerSquareTangent H X₁ η 0
  let ξ₂ := wienerMul B dB+wienerMul dB B
  let dC := lanfordWienerSquareTangent H X₂ η ξ₂
  have hDB : ‖dB‖≤((56:ℝ)/100)*U₁ := by
    change ‖lanfordWienerSquareTangent H X₁ η 0‖≤_
    simp only [lanfordWienerSquareTangent,wienerMul_zero_right,wienerMul_zero_left,smul_zero,
      add_zero,norm_neg]
    exact (wienerMul_norm_le _ _).trans (mul_le_mul hX₁ hPow₁ (norm_nonneg _) (by norm_num))
  have hDX₂ : ‖ξ₂‖≤((167:ℝ)/100)*U₁ := by
    change ‖wienerMul B dB+wienerMul dB B‖≤_
    have hh := norm_add_le (wienerMul B dB) (wienerMul dB B)
    have hL := (wienerMul_norm_le _ _).trans (mul_le_mul hB hDB (norm_nonneg _) (by norm_num))
    have hR := (wienerMul_norm_le _ _).trans
      (mul_le_mul hDB hB (norm_nonneg _) (mul_nonneg (by norm_num) hU₁))
    linarith only [hh,hL,hR,hU₁]
  have hQD : ‖wienerMul (wienerCompInnerDerivative H Z₂) ξ₂‖≤(28:ℝ)/10*((167:ℝ)/100*U₁) :=
    (wienerMul_norm_le _ _).trans (mul_le_mul hDer hDX₂ (norm_nonneg _) (by norm_num))
  have hM : ‖wienerComp η Z₂+((2:ℝ)/5) • wienerMul (wienerCompInnerDerivative H Z₂) ξ₂‖ ≤
      U₂+((2:ℝ)/5)*((28:ℝ)/10*((167:ℝ)/100*U₁)) := by
    have hh := norm_add_le (wienerComp η Z₂) (((2:ℝ)/5) • wienerMul (wienerCompInnerDerivative H Z₂) ξ₂)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num)] at hh
    linarith only [hh,hPow₂,hQD]
  have hDC : ‖dC‖≤((222:ℝ)/100)*U₂+((75:ℝ)/10)*U₁ := by
    change ‖-(wienerMul X₂ (wienerComp η Z₂+
        ((2:ℝ)/5) • wienerMul (wienerCompInnerDerivative H Z₂) ξ₂)+
      wienerMul ξ₂ (wienerComp H Z₂))‖≤_
    rw [norm_neg]
    refine (norm_add_le _ _).trans ?_
    have hL := (wienerMul_norm_le _ _).trans (mul_le_mul hX₂ hM (norm_nonneg _) (by norm_num))
    have hR := (wienerMul_norm_le _ _).trans
      (mul_le_mul hDX₂ hComp₂ (norm_nonneg _) (mul_nonneg (by norm_num) hU₁))
    linarith only [hL,hR,hU₁]
  have ha : (399:ℝ)/1000≤a := hD.scale_interval.1
  have ha₀ : 0<a := by linarith only [ha]
  have hai : |a⁻¹|≤(251:ℝ)/100 := by
    rw [abs_of_pos (inv_pos.mpr ha₀),inv_eq_one_div,div_le_iff₀ ha₀]
    linarith only [ha]
  have hRetEq : lanfordWienerReturnTangent H η=lanfordWienerDivide (a⁻¹ • dC) := by
    unfold lanfordWienerReturnTangent
    simp only [hη,mul_zero,zero_smul,neg_zero,zero_div,add_zero]
    rfl
  have hRresult : ‖lanfordWienerReturnTangent H η‖ ≤
      ((2:ℝ)/3)*(((251:ℝ)/100)*(((222:ℝ)/100)*U₂+((75:ℝ)/10)*U₁)) := by
    rw [hRetEq]
    refine (lanfordWienerDivide_norm _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul hai hDC (norm_nonneg _) (by norm_num)
  have hT : lanfordWeightedNewtonTangent p (wienerMonomial j 1)=
      lanfordWeight (η-lanfordWienerPreconditioner (lanfordWienerReturnTangent H η-η)) := by
    unfold lanfordWeightedNewtonTangent
    rw [lanfordUnweight_monomial_pos hj₀]
  rw [hT]
  exact (weighted_newton_tail_norm_le η (lanfordWienerReturnTangent H η) hη).trans
    (mul_le_mul_of_nonneg_left hRresult (by norm_num))

theorem lanfordWeightedNewton_tail_columns
    {p : WienerCoeffs} (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    {j : ℕ} (hj : 13≤j) :
    ‖lanfordWeightedNewtonTangent p (wienerMonomial j 1)‖≤(3:ℝ)/4 := by
  have hD := lanfordUnweight_domain_of_weighted_dist hp
  have hh := lanfordWeightedNewton_tail_geometric hp hD.second_argument_norm (by omega : 0<j)
  have e₁ : ((1:ℝ)/2)^j≤((1:ℝ)/2)^13 := pow_right_anti₀ (by norm_num) (by norm_num) hj
  have e₂ : ((81:ℝ)/100)^j≤((81:ℝ)/100)^13 := pow_right_anti₀ (by norm_num) (by norm_num) hj
  norm_num at e₁ e₂
  linarith only [hh,e₁,e₂]

/-- Only the first thirteen columns need a finite-variation
certificate; the actual omitted columns are all covered
uniformly by the geometric proof. -/
theorem lanfordWeightedNewton_lipschitz_of_first_thirteen
    (h : ∀ p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000), ∀ j<13,
      ‖lanfordWeightedNewtonTangent p (wienerMonomial j 1)‖≤(9:ℝ)/10) :
    LipschitzOnWith ((9:ℝ≥0)/10) lanfordWeightedNewton
      (Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000)) := by
  apply lanfordWeightedNewton_lipschitz_of_columns
  intro p hp j
  rcases lt_or_ge j 13 with hj|hj
  · exact h p hp j hj
  · exact (lanfordWeightedNewton_tail_columns hp hj).trans (by norm_num)

#print axioms wienerCompInnerDerivative_norm_le
#print axioms weighted_newton_tail_norm_le
#print axioms lanfordWeightedNewton_tail_geometric
#print axioms lanfordWeightedNewton_tail_columns
#print axioms lanfordWeightedNewton_lipschitz_of_first_thirteen

end
end FeigenbaumTangency
