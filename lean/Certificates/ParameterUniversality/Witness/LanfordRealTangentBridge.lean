import Witness.LanfordRealReturn
import Witness.LanfordCertifiedFixedPoint

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology
noncomputable section

abbrev lanfordRealCoeffMap (p : WienerCoeffs) := lanfordWienerRealMap (lanfordUnweight p)

def lanfordRealCoeffDirection (v : WienerCoeffs) (x : ℝ) : ℝ :=
  lanfordRealCoeffMap v x-1

private theorem old_squared_argument_lt_one {x : ℝ} (hx : |x|≤1) :
    |(x^2-1)/(5/2)|<1 := by
  have hsq : x^2≤1 := by
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg x) hx 2
  rw [abs_lt]
  exact ⟨by linarith only [sq_nonneg x],by linarith only [hsq]⟩

private theorem lanfordRealCoeffMap_raw_at {q : WienerCoeffs} {x : ℝ}
    (hx : |(x^2-1)/(5/2)|≤1) :
    lanfordRealCoeffMap q x=lanfordRawMap (q 0) (fun n => q (n+1)) x := by
  change 1-x^2*wienerEval ((x^2-1)/(5/2)) (lanfordUnweight q)=_
  rw [lanfordUnweight_eval hx,lanfordRawMap]

theorem lanfordRealCoeffMap_analyticAt (q : WienerCoeffs) {x : ℝ} (hx : |x|≤1) :
    AnalyticAt ℝ (lanfordRealCoeffMap q) x := by
  have hz := old_squared_argument_lt_one hx
  have he : ∀ᶠ y in 𝓝 x, |(y^2-1)/(5/2)|<1 :=
    (isOpen_lt (((continuous_id.pow 2).sub continuous_const).div_const (5/2)).abs
      continuous_const).mem_nhds hz
  have hA := lanfordRawMap_analyticAt (u:=q 0) (wiener_abs_tail_summable q) hz
  exact hA.congr (he.mono fun y hy => (lanfordRealCoeffMap_raw_at (q:=q) hy.le).symm)

def lanfordRealCoeffDirectionCLM (x : ℝ) (hx : |x|≤1) : WienerCoeffs →L[ℝ] ℝ :=
  let J := lp.singleContinuousLinearMap ℝ (fun _ : ℕ => ℝ) 1 0
  let K := ContinuousLinearMap.id ℝ WienerCoeffs+
    J.comp ((-((9:ℝ)/10)) • wienerCoeffCLM 0)
  (-(x^2)) • (wienerEvalCLM ((x^2-1)/(5/2)) (old_squared_argument_lt_one hx).le).comp K

theorem lanfordRealCoeffMap_eq_affine (q : WienerCoeffs) {x : ℝ} (hx : |x|≤1) :
    lanfordRealCoeffMap q x=1+lanfordRealCoeffDirectionCLM x hx q := by
  change 1-x^2*wienerEval ((x^2-1)/(5/2)) (lanfordUnweight q)=
    1+(-(x^2))*wienerEval ((x^2-1)/(5/2)) (lanfordUnweight q)
  ring

theorem lanfordRealCoeffDirectionCLM_apply (v : WienerCoeffs) {x : ℝ} (hx : |x|≤1) :
    lanfordRealCoeffDirectionCLM x hx v = lanfordRealCoeffDirection v x := by
  rw [lanfordRealCoeffDirection,lanfordRealCoeffMap_eq_affine v hx]
  ring

theorem lanfordWeightedReturn_real_intertwines {p : WienerCoeffs}
    (D : LanfordWienerDomain (lanfordUnweight p)) {x : ℝ} (hx : |x|≤1) :
    lanfordRealCoeffMap (lanfordWeightedReturn p) x=normalizedRealReturn (lanfordRealCoeffMap p) x := by
  change lanfordWienerRealMap (lanfordUnweight (lanfordWeight (lanfordWienerReturn (lanfordUnweight p)))) x=_
  rw [lanford_unweight_weight]
  exact lanfordWienerReturn_real_intertwines D hx

private theorem weighted_ball_real_inner_points {p : WienerCoeffs}
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000)) {x : ℝ}
    (hx : |x|≤1) :
    let F := lanfordRealCoeffMap p
    F 1≠0 ∧ |F 1*x|≤1 ∧ |F (F 1*x)|≤1 := by
  let H := lanfordUnweight p
  let a := lanfordWienerScale H
  obtain ⟨F,b,ψ,W,U,q,B⟩ := (lanford_enclosure_of_weighted_dist hp).exists_branch_setup
  have hScale : a=b := by
    rw [show a=lanfordWienerScale (lanfordUnweight p) from rfl,
      lanfordWienerScale,lanfordUnweight_zero,B.scale_formula]
  have h1 : lanfordRealCoeffMap p 1= -b := by
    rw [←hScale]
    simp [a,H,lanfordRealCoeffMap,lanfordWienerRealMap,lanfordWienerSquaredEval,lanfordWienerScale,wienerEval_zero_arg]
  have hF (y : ℝ) (hy : y∈Icc (-1:ℝ) 1) : lanfordRealCoeffMap p y=F y :=
    (lanfordUnweight_real_old (abs_le.mpr hy)).trans (B.agrees_near_old y hy).eq_of_nhds.symm
  have hs : |-b*x|≤1 := by
    rw [abs_mul,abs_neg,abs_of_pos B.branch.scale_pos]
    exact (mul_le_of_le_one_right B.branch.scale_pos.le hx).trans B.branch.scale_lt_one.le
  have hOld := B.chart.old_mapsTo (abs_le.mp hs)
  dsimp only
  rw [h1,hF _ (abs_le.mp hs)]
  exact ⟨neg_ne_zero.mpr B.branch.scale_pos.ne',hs,abs_le.mpr
    ⟨by linarith only [hOld.1,B.branch.scale_lt_one],hOld.2⟩⟩

/-- Differentiating the exact intertwining gives the real
action of the analytic derivative on every coefficient
direction. All real evaluation points used are in the old interval. -/
theorem lanfordReturnDerivative_real_intertwines {p : WienerCoeffs}
    (hp : p∈Metric.ball lanfordWeightedCenter ((6:ℝ)/10000)) (v : WienerCoeffs)
    {x : ℝ} (hx : |x|≤1) :
    lanfordRealCoeffDirection (lanfordReturnDerivative p v) x =
      normalizedRealReturnTangent (lanfordRealCoeffMap p) (lanfordRealCoeffDirection v) x := by
  let F := lanfordRealCoeffMap p
  let h := lanfordRealCoeffDirection v
  let Q := lanfordRealCoeffDirectionCLM x hx
  let P := fun t : ℝ => p+t • v
  have hP : HasDerivAt P v 0 := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add p
  have hP0 : P 0=p := by simp [P]
  have hPnear : ∀ᶠ t in 𝓝 0, P t∈Metric.ball lanfordWeightedCenter ((6:ℝ)/10000) :=
    hP.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (hP0.symm ▸ hp))
  have hp' := Metric.ball_subset_closedBall hp
  have hD := lanfordUnweight_domain_of_weighted_dist hp'
  have hA := (lanfordWeightedReturn_hasFDerivAt hD).comp_hasDerivAt_of_eq 0 hP hP0.symm
  have hQ := ((Q.hasFDerivAt.comp_hasDerivAt 0 hA)).const_add (1:ℝ)
  have hAffine (t y : ℝ) (hy : |y|≤1) : lanfordRealCoeffMap (P t) y=F y+t*h y := by
    rw [lanfordRealCoeffMap_eq_affine (P t) hy]
    change 1+lanfordRealCoeffDirectionCLM y hy (p+t • v)=F y+t*h y
    rw [map_add,map_smul,smul_eq_mul,
      show F y=1+lanfordRealCoeffDirectionCLM y hy p from lanfordRealCoeffMap_eq_affine p hy,
      lanfordRealCoeffDirectionCLM_apply v hy]
    simp only [h,add_assoc]
  have hPts : F 1≠0 ∧ |F 1*x|≤1 ∧ |F (F 1*x)|≤1 := weighted_ball_real_inner_points hp' hx
  have hdF (y : ℝ) (hy : |y|≤1) : DifferentiableAt ℝ F y := (lanfordRealCoeffMap_analyticAt p hy).differentiableAt
  have hdh (y : ℝ) (hy : |y|≤1) : DifferentiableAt ℝ h y :=
    (lanfordRealCoeffMap_analyticAt v hy).differentiableAt.sub_const _
  have hReal := normalizedRealReturn_affine_hasDerivAt hPts.1 (hdF _ hPts.2.1)
    (hdF _ hPts.2.2) (hdh _ hPts.2.1) (hdh _ hPts.2.2)
  let U := fun t => lanfordRealCoeffMap (P t) 1*x
  let V := fun t => lanfordRealCoeffMap (P t) (U t)
  have hNear : (fun t => 1+Q (lanfordWeightedReturn (P t))) =ᶠ[𝓝 0]
      (fun t => normalizedRealReturn (fun y => F y+t*h y) x) := by
    filter_upwards [hPnear] with t ht
    have hDt := lanfordUnweight_domain_of_weighted_dist (Metric.ball_subset_closedBall ht)
    have hPt := weighted_ball_real_inner_points (Metric.ball_subset_closedBall ht) hx
    change lanfordRealCoeffMap (P t) 1≠0 ∧ |U t|≤1 ∧ |V t|≤1 at hPt
    rw [←lanfordRealCoeffMap_eq_affine _ hx,lanfordWeightedReturn_real_intertwines hDt hx]
    unfold normalizedRealReturn
    have h1 : U t=(F 1+t*h 1)*x := congrArg (fun y : ℝ => y*x) (hAffine t 1 (by norm_num))
    have h2 : V t=F (U t)+t*h (U t) := hAffine t _ hPt.2.1
    have h3 := hAffine t (V t) hPt.2.2
    change lanfordRealCoeffMap (P t) (V t)/lanfordRealCoeffMap (P t) 1=
      (F (F ((F 1+t*h 1)*x)+t*h ((F 1+t*h 1)*x))+
        t*h (F ((F 1+t*h 1)*x)+t*h ((F 1+t*h 1)*x)))/(F 1+t*h 1)
    rw [h3,h2,h1,hAffine t 1 (by norm_num)]
  have hEq := (hQ.congr_of_eventuallyEq hNear.symm).unique hReal
  exact (lanfordRealCoeffDirectionCLM_apply _ hx).symm.trans hEq

/-- The certified fixed point lies in the interior of the
ball used for the coefficient-to-real derivative bridge. -/
theorem lanford_certified_fixed_point_mem_open_ball {p : WienerCoeffs}
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hFix : lanfordWeightedNewton p=p) :
    p∈Metric.ball lanfordWeightedCenter ((6:ℝ)/10000) := by
  have hC : lanfordWeightedCenter∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) :=
    Metric.mem_closedBall_self (by norm_num)
  have hLip := (lipschitzOnWith_iff_dist_le_mul.mp lanford_weighted_contraction_certified) p hp _ hC
  change dist (lanfordWeightedNewton p) (lanfordWeightedNewton lanfordWeightedCenter) ≤
    (9:ℝ)/10*dist p lanfordWeightedCenter at hLip
  rw [hFix] at hLip
  have ht := dist_triangle p (lanfordWeightedNewton lanfordWeightedCenter) lanfordWeightedCenter
  have hm := lanford_weighted_center_displacement_le
  exact Metric.mem_ball.mpr (by linarith only [hLip,ht,hm])

#print axioms lanfordReturnDerivative_real_intertwines
#print axioms lanford_certified_fixed_point_mem_open_ball

end
end FeigenbaumTangency
