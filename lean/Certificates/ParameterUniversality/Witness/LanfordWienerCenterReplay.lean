import Witness.LanfordWeightedOperator

namespace FeigenbaumTangency

open Set Filter Function Polynomial FormalMultilinearSeries
open scoped ENNReal NNReal BigOperators Polynomial Topology
noncomputable section

private theorem wienerEval_hasSeries (f : WienerCoeffs) :
    HasFPowerSeriesAt (fun z => wienerEval z f) (FormalMultilinearSeries.ofScalars ℝ (fun n => f n)) 0 := by
  let p := FormalMultilinearSeries.ofScalars ℝ (fun n => f n)
  have hR : (1:ℝ≥0∞) ≤ p.radius := by
    have hh : ((1:ℝ≥0):ℝ≥0∞) ≤ p.radius := by
      apply p.le_radius_of_summable_norm
      simpa only [p,FormalMultilinearSeries.ofScalars_norm,NNReal.coe_one,one_pow,mul_one,
        Real.norm_eq_abs] using wiener_abs_summable f
    simpa using hh
  have he : p.sum = fun z => wienerEval z f := by
    funext z
    simpa only [wienerEval,smul_eq_mul] using (FormalMultilinearSeries.ofScalars_sum_eq (fun n => f n) z)
  rw [←he]
  exact (p.hasFPowerSeriesOnBall ((by norm_num : (0:ℝ≥0∞)<1).trans_le hR)).hasFPowerSeriesAt

/-- Evaluation near zero uniquely specifies all coefficients. -/
theorem wienerCoeffs_eq_of_eventually_eval_eq {f g : WienerCoeffs}
    (h : (fun z => wienerEval z f) =ᶠ[𝓝 (0:ℝ)] (fun z => wienerEval z g)) : f=g := by
  have he := (wienerEval_hasSeries f).eq_formalMultilinearSeries_of_eventually
    (wienerEval_hasSeries g) h
  apply lp.ext
  funext n
  simpa only [FormalMultilinearSeries.coeff_ofScalars] using
    congrArg (fun p : FormalMultilinearSeries ℝ ℝ ℝ => p.coeff n) he

def wienerPolynomial (P : ℝ[X]) : WienerCoeffs :=
  wienerOf P.coeff (summable_of_hasFiniteSupport (P.support.finite_toSet.subset (by
    intro n hn
    exact mem_support_iff.mpr (fun hh => hn (by simp [hh])))))

@[simp] theorem wienerPolynomial_apply (P : ℝ[X]) (n : ℕ) : wienerPolynomial P n=P.coeff n := rfl

theorem wienerEval_polynomial (P : ℝ[X]) (z : ℝ) :
    wienerEval z (wienerPolynomial P)=P.eval z := by
  unfold wienerEval
  simp only [wienerPolynomial_apply]
  rw [tsum_eq_sum (s:=P.support) (fun n hn => by rw [notMem_support_iff.mp hn,zero_mul]),
    Polynomial.eval_eq_sum,Polynomial.sum_def]

private abbrev lanfordRatMap := Rat.castHom ℝ

private theorem lanford_center_wiener_polynomial :
    lanfordUnweight lanfordWeightedCenter =
      wienerPolynomial ((lanfordListPolynomial lanfordCenterFactoredRat).map lanfordRatMap) := by
  apply lp.ext
  funext n
  have h := lanford_residual_center_matches_enclosure
  change lanfordUnweight lanfordWeightedCenter n=_
  rw [wienerPolynomial_apply,coeff_map,lanfordListPolynomial_coeff]
  cases n with
  | zero => simpa only [lanfordUnweight_zero,lanfordWeightedCenter_zero] using h.1.symm
  | succ n => simpa only [lanfordUnweight_tail,lanfordWeightedCenter_tail] using (h.2 n).symm

/-- At the exact center the full Wiener return agrees,
coefficient by coefficient, with rational polynomial division. -/
theorem lanfordWienerReturn_center_polynomial (Q : ℚ[X])
    (hQ : lanfordCenteredInput*Q=lanfordCenterReturnNumerator) :
    lanfordWienerReturn (lanfordUnweight lanfordWeightedCenter)=
      wienerPolynomial (Q.map lanfordRatMap) := by
  let H := lanfordUnweight lanfordWeightedCenter
  have hH : LanfordWienerDomain H := lanfordUnweight_domain_of_weighted_dist (by
    rw [dist_self]
    norm_num)
  have ha : lanfordWienerScale H=(↑lanfordCenterRatScale:ℝ) := by
    rw [lanfordWienerScale,show H = lanfordUnweight lanfordWeightedCenter from rfl,
      lanfordUnweight_zero,lanfordWeightedCenter_zero,lanfordCenterRatScale,Rat.cast_sub,Rat.cast_one,
      lanford_residual_center_matches_enclosure.1]
  have hSquare (x : ℝ) : lanfordWienerSquaredEval H x=(lanfordCenterSquaredPolynomial.map lanfordRatMap).eval x := by
    rw [lanfordWienerSquaredEval,show H = lanfordUnweight lanfordWeightedCenter from rfl,
      lanford_center_wiener_polynomial,wienerEval_polynomial]
    simp only [lanfordCenterSquaredPolynomial,Polynomial.map_sub,Polynomial.map_one,Polynomial.map_mul,
      Polynomial.map_X,Polynomial.map_comp,Polynomial.map_C,eval_sub,eval_mul,eval_one,eval_X,
      eval_comp,eval_C,Rat.coe_castHom,Rat.cast_div,Rat.cast_ofNat]
    congr 2
    ring
  apply wienerCoeffs_eq_of_eventually_eval_eq
  have hN : Metric.ball (0:ℝ) (1/4) ∈ 𝓝 (0:ℝ) :=
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num))
  filter_upwards [hN] with z hz
  have hZ : |z|<(1:ℝ)/4 := by simpa [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] using hz
  have hz' : |z|≤1 := hZ.le.trans (by norm_num)
  have hNZ := lanfordWienerDivide_eval hz' (lanfordWienerNumerator_root hH)
  change wienerEval z (lanfordWienerNumerator H) =
    (1+(5/2)*z)*wienerEval z (lanfordWienerReturn H) at hNZ
  have hPol : wienerEval z (lanfordWienerNumerator H) =
      (lanfordCenterReturnNumerator.map lanfordRatMap).eval z := by
    rw [lanfordWienerNumerator_eval hH hz']
    simp only [hSquare,ha,lanfordCenterReturnNumerator,lanfordCenteredInput,Polynomial.map_add,
      Polynomial.map_mul,Polynomial.map_one,Polynomial.map_comp,Polynomial.map_C,Polynomial.map_X,
      eval_add,eval_one,eval_mul,eval_comp,eval_C,eval_X,Rat.coe_castHom,Rat.cast_mul,
      Rat.cast_ofNat,Rat.cast_inv,pow_two,div_eq_mul_inv]
    ring
  have hLin : 1+(5/2)*z≠0 := by
    have hl := (abs_lt.mp hZ).1
    linarith only [hl]
  rw [wienerEval_polynomial]
  apply mul_left_cancel₀ hLin
  rw [←hNZ,hPol,←hQ,Polynomial.map_mul,eval_mul]
  congr 1
  simp [lanfordCenteredInput]

/-- The coefficient-space distance of the Newton center
step is precisely the full polynomial norm checked by the
residual replay, not a norm of a truncated operator. -/
theorem lanfordWeightedNewton_center_dist_eq (Q : ℚ[X])
    (hQ : lanfordCenteredInput*Q=lanfordCenterReturnNumerator) :
    dist (lanfordWeightedNewton lanfordWeightedCenter) lanfordWeightedCenter =
      (↑(lanfordCenterDisplacement Q):ℝ) := by
  let H := lanfordUnweight lanfordWeightedCenter
  let d : ℚ[X] := Q-lanfordListPolynomial lanfordCenterFactoredRat
  let D := lanfordWienerReturn H-H
  have hD (n : ℕ) : D n=(↑(d.coeff n):ℝ) := by
    dsimp only [D,d,H]
    rw [lanfordWienerReturn_center_polynomial Q hQ,lanford_center_wiener_polynomial]
    change wienerPolynomial (Q.map lanfordRatMap) n-
      wienerPolynomial ((lanfordListPolynomial lanfordCenterFactoredRat).map lanfordRatMap) n=_
    simp [coeff_map,coeff_sub]
  have hh : (lanfordWeightedNewton lanfordWeightedCenter-lanfordWeightedCenter) 0 =
      -10*(D 0)/((3669:ℝ)/1000) := by
    change (lanfordWeight (H-lanfordWienerPreconditioner D)-lanfordWeightedCenter) 0 = _
    rw [lp.coeFn_sub,Pi.sub_apply,lanfordWeight_zero]
    change 10*(H 0-(-D 0+wienerMonomial 0 ((1+(1000:ℝ)/3669)*D 0) 0))-
      lanfordWeightedCenter 0=_
    rw [show H 0=lanfordWeightedCenter 0/10 from lanfordUnweight_zero _,wienerMonomial_apply,if_pos rfl]
    ring
  have ht (n : ℕ) :
      (lanfordWeightedNewton lanfordWeightedCenter-lanfordWeightedCenter) (n+1)=D (n+1) := by
    change (lanfordWeight (H-lanfordWienerPreconditioner D)-lanfordWeightedCenter) (n+1) = _
    rw [lp.coeFn_sub,Pi.sub_apply,lanfordWeight_tail]
    change H (n+1)-(-D (n+1)+wienerMonomial 0 ((1+(1000:ℝ)/3669)*D 0) (n+1))-
      lanfordWeightedCenter (n+1)=_
    rw [show H (n+1)=lanfordWeightedCenter (n+1) from lanfordUnweight_tail _ _,
      wienerMonomial_apply,if_neg (by omega),add_zero]
    ring
  have hTail : (∑' n, |(↑(d.coeff (n+1)):ℝ)|)=∑ n∈Finset.range d.natDegree, |(↑(d.coeff (n+1)):ℝ)| := by
    apply tsum_eq_sum
    intro n hn
    have hlt : d.natDegree<n+1 := Nat.lt_succ_of_le (Nat.le_of_not_gt (fun hn' => hn (Finset.mem_range.mpr hn')))
    rw [coeff_eq_zero_of_natDegree_lt hlt,Rat.cast_zero,abs_zero]
  rw [dist_eq_norm,wiener_norm_tail_eq,hh,hD]
  simp_rw [ht,hD]
  rw [hTail]
  simp only [lanfordCenterDisplacement,Rat.cast_add,Rat.cast_abs,Rat.cast_div,Rat.cast_mul,
    Rat.cast_ofNat,Rat.cast_sum,Rat.cast_ofNat]
  congr 1
  rw [show (-10:ℝ)*(d.coeff 0 : ℝ)/((3669:ℝ)/1000)=
    -(10*(d.coeff 0 : ℝ)/((3669:ℝ)/1000)) by ring,abs_neg]

#print axioms wienerCoeffs_eq_of_eventually_eval_eq
#print axioms lanfordWienerReturn_center_polynomial
#print axioms lanfordWeightedNewton_center_dist_eq

end
end FeigenbaumTangency
