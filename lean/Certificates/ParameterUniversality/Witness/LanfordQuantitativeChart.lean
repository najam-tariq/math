import Witness.LanfordRealTangentBridge
import Witness.LanfordActualHyperbolicity
import Witness.LanfordStableCoordinates
import Witness.LanfordActualStableLevel
import Witness.LanfordBackwardOrbit

namespace FeigenbaumTangency
open Set
noncomputable section

/-- The Newton contraction leaves a certified buffer of one hundred-thousandth
between its fixed point and the boundary of the coefficient domain. -/
theorem lanford_fixed_point_center_margin {p : WienerCoeffs}
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hFix : lanfordWeightedNewton p=p) :
    dist p lanfordWeightedCenter ≤ (59:ℝ)/100000 := by
  have hC : lanfordWeightedCenter∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) :=
    Metric.mem_closedBall_self (by norm_num)
  have hLip := (lipschitzOnWith_iff_dist_le_mul.mp lanford_weighted_contraction_certified) p hp _ hC
  change dist (lanfordWeightedNewton p) (lanfordWeightedNewton lanfordWeightedCenter) ≤
    (9:ℝ)/10*dist p lanfordWeightedCenter at hLip
  rw [hFix] at hLip
  have ht := dist_triangle p (lanfordWeightedNewton lanfordWeightedCenter) lanfordWeightedCenter
  have hm := lanford_weighted_center_displacement_le
  linarith only [hLip,ht,hm]

/-- Norm bounds for the actual change of coordinates, in the max norm
on the scalar and Wiener tail pair. -/
theorem wienerStableChart_operator_norm_bounds
    {ell : WienerCoeffs →L[ℝ] ℝ} {e : WienerCoeffs}
    (h0 : ell wienerOriginUnit=1) (he : ell e=1)
    (hL : ‖ell‖≤1) (hE : ‖e‖≤(3:ℝ)/2) (hT : ‖wienerTail e‖≤(1:ℝ)/3) :
    let C := wienerStableChart ell e h0 he
    ‖C.toContinuousLinearMap‖≤(4:ℝ)/3 ∧
      ‖C.symm.toContinuousLinearMap‖≤(7:ℝ)/2 := by
  dsimp only
  have hEval (w : WienerCoeffs) : ‖ell w‖≤‖w‖ := by
    simpa only [one_mul] using
      (ell.le_opNorm w).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg w))
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro w
    change ‖wienerStableChart ell e h0 he w‖≤_
    rw [wienerStableChart_apply,Prod.norm_def]
    have hh : ‖wienerTail w-ell w • wienerTail e‖≤((4:ℝ)/3)*‖w‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul]
      have hp := mul_le_mul (hEval w) hT (norm_nonneg _) (norm_nonneg _)
      linarith only [hp,wienerTail_norm_le w]
    rw [←wienerTailCLM_apply,map_sub,map_smul,wienerTailCLM_apply,wienerTailCLM_apply]
    exact max_le (by linarith only [hEval w,norm_nonneg w]) hh
  · apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro z
    change ‖(wienerStableChart ell e h0 he).symm z‖≤_
    rw [wienerStableChart_symm_apply,wienerStableInsertion_apply]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul]
    have hi := norm_sub_le (wienerZeroPrepend z.2) (ell (wienerZeroPrepend z.2) • wienerOriginUnit)
    rw [norm_smul,wienerOriginUnit,wienerMonomial_norm,abs_one,mul_one,wienerZeroPrepend_norm] at hi
    have hZ := hEval (wienerZeroPrepend z.2)
    rw [wienerZeroPrepend_norm] at hZ
    have hx := mul_le_mul (norm_fst_le z) hE (norm_nonneg _) (norm_nonneg _)
    change ‖wienerZeroPrepend z.2 - ell (wienerZeroPrepend z.2) • wienerOriginUnit‖ ≤ _ at hi
    linarith only [hx,hi,hZ,norm_snd_le z]

/-- An explicit chart ball maps strictly inside the certified coefficient ball. -/
theorem lanford_quantitative_chart_ball
    {p : WienerCoeffs} {C : WienerCoeffs ≃L[ℝ] ℝ×WienerCoeffs}
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hFix : lanfordWeightedNewton p=p)
    (hC : ‖C.symm.toContinuousLinearMap‖≤(7:ℝ)/2)
    {z : ℝ×WienerCoeffs} (hz : ‖z‖≤(1:ℝ)/400000) :
    p+C.symm z∈Metric.ball lanfordWeightedCenter ((6:ℝ)/10000) := by
  have hDz : ‖C.symm z‖≤((7:ℝ)/2)*((1:ℝ)/400000) :=
    (C.symm.toContinuousLinearMap.le_opNorm z).trans
      (mul_le_mul hC hz (norm_nonneg _) (by norm_num))
  have ht := dist_triangle (p+C.symm z) p lanfordWeightedCenter
  rw [dist_eq_norm (p+C.symm z) p,add_sub_cancel_left] at ht
  exact Metric.mem_ball.mpr (by linarith only [ht,hDz,lanford_fixed_point_center_margin hp hFix])

/-- Once an operator-norm modulus at the fixed point is supplied, this
radius is sufficient for the backward graph contraction. -/
def lanfordQuantitativeGraphRadius (M : ℝ) : ℝ :=
  min ((1:ℝ)/400000) (1/(1700*(M+1)))

theorem lanford_quantitative_graph_radius_pos {M : ℝ} (hM : 0≤M) :
    0<lanfordQuantitativeGraphRadius M := by
  unfold lanfordQuantitativeGraphRadius
  exact lt_min (by norm_num) (by positivity)

set_option maxHeartbeats 600000 in
/-- Turn a numerical bound for the derivative variation into an explicit
radius and a quadratic stable-coordinate error for the exact backward graph. -/
theorem exists_lanford_quantitative_backward_graph
    {p : WienerCoeffs}
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hNewton : lanfordWeightedNewton p=p) (hpFix : lanfordWeightedReturn p=p)
    {M : ℝ} (hM : 0≤M)
    (hMod : ∀ q∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000),
      ‖lanfordReturnDerivative q-lanfordReturnDerivative p‖≤M*‖q-p‖) :
    ∃ (ell : WienerCoeffs→L[ℝ] ℝ) (e : WienerCoeffs) (lam : ℝ)
      (h0 : ell wienerOriginUnit=1) (he : ell e=1) (ψ : ℝ→WienerCoeffs),
      (7:ℝ)/2≤lam ∧ lanfordReturnDerivative p e=lam • e ∧
      ‖ell‖≤1 ∧ ‖e‖≤(3:ℝ)/2 ∧
      (∀ v, ell (lanfordReturnDerivative p v)=lam*ell v) ∧
      (∀ v, ell v=0 → ‖wienerTail (lanfordReturnDerivative p v)‖≤((49:ℝ)/50)*‖wienerTail v‖) ∧
      let C := wienerStableChart ell e h0 he
      let r := lanfordQuantitativeGraphRadius M
      ‖C.toContinuousLinearMap‖≤(4:ℝ)/3 ∧ ‖C.symm.toContinuousLinearMap‖≤(7:ℝ)/2 ∧
      ψ 0=0 ∧ HasDerivAt ψ 0 0 ∧ LipschitzOnWith 1 ψ (Metric.closedBall 0 r) ∧
      (∀ x : ℝ, |x|≤r → ‖ψ x‖≤850*M*|x|^2) ∧
      ∀ x : ℝ, |x|≤r → ∃ z : ℕ→LanfordStablePoint, z 0=(x,ψ x) ∧
        (∀ n : ℕ, z n=lanfordReturnInStableChart p C (z (n+1))) ∧
        (∀ n : ℕ, ‖z n‖≤backwardOrbitRate^n*|x|) := by
  obtain ⟨ell,e,lam,hLam,he,h0,hAe,hEll,hTail,_,hL,hE,hT⟩ :=
    lanfordReturn_derivative_hyperbolic_quantitative hp
  let C := wienerStableChart ell e h0 he
  let J := C.symm.toContinuousLinearMap
  let L := C.toContinuousLinearMap
  obtain ⟨hL',hJ⟩ := wienerStableChart_operator_norm_bounds h0 he hL hE hT
  change ‖L‖≤(4:ℝ)/3 at hL'
  change ‖J‖≤(7:ℝ)/2 at hJ
  obtain ⟨B,hB,hDiag⟩ := wienerStableChart_conjugates_derivative h0 he hAe hEll hTail
  let A := lanfordStableDiagonal lam B
  let H := fun z : LanfordStablePoint => lanfordReturnInStableChart p C z-A z
  let r := lanfordQuantitativeGraphRadius M
  have hr : 0<r := lanford_quantitative_graph_radius_pos hM
  have hDom (z : LanfordStablePoint) (hz : ‖z‖≤r) :
      p+J z∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) :=
    Metric.ball_subset_closedBall (lanford_quantitative_chart_ball hp hNewton hJ
      (hz.trans (min_le_left _ _)))
  have hA : A=L.comp ((lanfordReturnDerivative p).comp J) := by
    apply ContinuousLinearMap.ext
    intro z
    exact (hDiag z).symm
  let V := fun z : LanfordStablePoint =>
    L.comp ((lanfordReturnDerivative (p+J z)-lanfordReturnDerivative p).comp J)
  have hD (z : LanfordStablePoint) (hz : ‖z‖≤r) : HasFDerivAt H (V z) z := by
    have hR := lanfordWeightedReturn_hasFDerivAt (lanfordUnweight_domain_of_weighted_dist (hDom z hz))
    have hh := (L.hasFDerivAt.comp z ((hR.comp z (J.hasFDerivAt.const_add p)).sub_const p)).sub
      (A.hasFDerivAt (x:=z))
    have hf : HasFDerivAt H (L.comp ((lanfordReturnDerivative (p+J z)).comp J)-A) z := hh
    apply hf.congr_fderiv
    rw [hA]
    apply ContinuousLinearMap.ext
    intro w
    simp only [V,ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,map_sub]
  have hVN (z : LanfordStablePoint) (hz : ‖z‖≤r) : ‖V z‖≤17*M*‖z‖ := by
    have hh := hMod _ (hDom z hz)
    rw [add_sub_cancel_left] at hh
    have hb := hh.trans (mul_le_mul_of_nonneg_left (J.le_opNorm z) hM)
    let D := lanfordReturnDerivative (p+J z)-lanfordReturnDerivative p
    have hprod : ‖L‖*‖J‖^2 ≤ 17 := by
      exact (mul_le_mul hL' (pow_le_pow_left₀ (norm_nonneg J) hJ 2)
        (sq_nonneg _) (by norm_num)).trans (by norm_num)
    calc
      ‖V z‖ ≤ ‖L‖*‖D.comp J‖ := L.opNorm_comp_le _
      _ ≤ ‖L‖*(‖D‖*‖J‖) := mul_le_mul_of_nonneg_left (D.opNorm_comp_le _) (norm_nonneg _)
      _ ≤ ‖L‖*((M*(‖J‖*‖z‖))*‖J‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb (norm_nonneg _)) (norm_nonneg _)
      _ = (‖L‖*‖J‖^2)*(M*‖z‖) := by ring
      _ ≤ 17*M*‖z‖ := by rw [mul_assoc (17:ℝ) M]; exact mul_le_mul_of_nonneg_right hprod (by positivity)
  have hMean (s : ℝ) (hs : s≤r) (x y : LanfordStablePoint) (hx : ‖x‖ ≤ s) (hy : ‖y‖ ≤ s) :
      ‖H x-H y‖≤(17*M*s)*‖x-y‖ := by
    have hz (z : LanfordStablePoint) (h : z∈Metric.closedBall 0 s) : ‖z‖ ≤ s := by
      simpa only [Metric.mem_closedBall,dist_zero_right] using h
    refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜:=ℝ) (f:=H) (f':=V)
      (fun z h => (hD z ((hz z h).trans hs)).hasFDerivWithinAt)
      (fun z h => (hVN z ((hz z h).trans hs)).trans
        (mul_le_mul_of_nonneg_left (hz z h) (by positivity)))
      (convex_closedBall (0:LanfordStablePoint) s) ?_ ?_
    · simpa only [Metric.mem_closedBall,dist_zero_right] using hy
    · simpa only [Metric.mem_closedBall,dist_zero_right] using hx
  have hH0 : H 0=0 := by simp [H,lanfordReturnInStableChart,hpFix]
  have hrM : 17*M*r≤(1:ℝ)/100 := by
    have hh : r≤1/(1700*(M+1)) := min_le_right _ _
    have h := (le_div_iff₀ (by positivity : 0<1700*(M+1))).mp hh
    nlinarith only [h,hr.le]
  have hHL (x y : LanfordStablePoint) (hx : ‖x‖≤r) (hy : ‖y‖≤r) :
      ‖H x-H y‖≤((1:ℝ)/100)*‖x-y‖ :=
    (hMean r le_rfl x y hx hy).trans (mul_le_mul_of_nonneg_right hrM (norm_nonneg _))
  have hQuad (z : LanfordStablePoint) (hz : ‖z‖≤r) : ‖H z‖≤(17*M)*‖z‖^2 := by
    have hh := hMean ‖z‖ hz z 0 le_rfl (by simpa only [norm_zero] using norm_nonneg z)
    rw [hH0,sub_zero,sub_zero] at hh
    exact hh.trans_eq (by ring)
  have hD0 : HasFDerivAt H (0 : LanfordStablePoint→L[ℝ] LanfordStablePoint) 0 := by
    simpa only [V,map_zero,add_zero,sub_self,ContinuousLinearMap.zero_comp,
      ContinuousLinearMap.comp_zero] using hD 0 (by simpa only [norm_zero] using hr.le)
  have hlam : 0<lam := by linarith only [hLam]
  have hInv : |lam⁻¹|≤(1:ℝ)/2 := by
    rw [abs_of_pos (inv_pos.mpr hlam)]
    exact (inv_anti₀ (by norm_num : (0:ℝ)<7/2) hLam).trans (by norm_num)
  obtain ⟨ψ,hψ0,hψD,hψL,hψQ,_,hOrbit⟩ :=
    exists_differentiable_weighted_backward_graph hr hlam.ne' hInv hB hH0 hHL hD0
  refine ⟨ell,e,lam,h0,he,ψ,hLam,hAe,hL,hE,hEll,hTail,hL',hJ,hψ0,hψD,hψL,?_,?_⟩
  · intro x hx
    exact (hψQ (17*M) (by positivity) hQuad x hx).trans_eq (by ring)
  · intro x hx
    obtain ⟨z,hz,hzR,hzN⟩ := hOrbit x hx
    refine ⟨z,hz,fun n => (hzR n).trans ?_,hzN⟩
    change A (z (n+1))+(lanfordReturnInStableChart p C (z (n+1))-A (z (n+1)))=_
    abel

#print axioms lanford_fixed_point_center_margin
#print axioms wienerStableChart_operator_norm_bounds
#print axioms lanford_quantitative_chart_ball
#print axioms exists_lanford_quantitative_backward_graph

end
end FeigenbaumTangency
