import Witness.LanfordDerivativeModulus
import Mathlib.Analysis.Calculus.MeanValue

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology
noncomputable section

/-- The conditions needed by the exact Wiener return, without the tighter
coefficient bounds used to certify the fixed point. -/
structure LanfordForwardDomain (H : WienerCoeffs) : Prop where
  scale_ne : lanfordWienerScale H≠0
  first_norm : ‖lanfordWienerZ (lanfordWienerX1 H)‖<1
  second_norm : ‖lanfordWienerZ (lanfordWienerX2 H)‖<1

theorem LanfordWienerDomain.forwardDomain {H : WienerCoeffs} (D : LanfordWienerDomain H) :
    LanfordForwardDomain H :=
  ⟨ne_of_gt ((by norm_num : (0:ℝ)<399/1000).trans_le D.scale_interval.1),
    D.first_argument_norm.trans_lt (by norm_num),D.second_argument_norm.trans_lt (by norm_num)⟩

theorem lanfordWienerNumerator_eval_forward {H : WienerCoeffs} (D : LanfordForwardDomain H)
    {z : ℝ} (hz : |z|≤1) :
    let a := lanfordWienerScale H
    let x := 1+(5/2)*z
    wienerEval z (lanfordWienerNumerator H) =
      1+lanfordWienerSquaredEval H ((lanfordWienerSquaredEval H (a^2*x))^2)/a := by
  have hI : wienerEval z (lanfordWienerX1 H)=(lanfordWienerScale H)^2*(1+(5/2)*z) := by
    rw [lanfordWienerX1,wienerEval_smul hz,lanfordWienerInput,wienerEval_line hz]
  have hB : wienerEval z (lanfordWienerB H) =
      lanfordWienerSquaredEval H ((lanfordWienerScale H)^2*(1+(5/2)*z)) := by
    rw [lanfordWienerB,lanfordWienerSquareAt_eval hz
      D.first_norm.le,hI]
  have hX₂ : wienerEval z (lanfordWienerX2 H) =
      (lanfordWienerSquaredEval H ((lanfordWienerScale H)^2*(1+(5/2)*z)))^2 := by
    rw [lanfordWienerX2,wienerEval_mul hz,hB]
    ring
  rw [lanfordWienerNumerator,wienerEval_add hz,wienerEval_monomial,pow_zero,mul_one,
    wienerEval_smul hz,lanfordWienerSquareAt_eval hz
      D.second_norm.le,hX₂]
  dsimp
  ring

theorem lanfordWienerNumerator_root_forward {H : WienerCoeffs} (D : LanfordForwardDomain H) :
    wienerEval (-((2:ℝ)/5)) (lanfordWienerNumerator H)=0 := by
  have hh := lanfordWienerNumerator_eval_forward D (z:=-(2:ℝ)/5) (by norm_num)
  have h0 : lanfordWienerSquaredEval H 0=1 := by simp [lanfordWienerSquaredEval]
  have h1 : lanfordWienerSquaredEval H 1= -lanfordWienerScale H := by
    simp [lanfordWienerSquaredEval,lanfordWienerScale,wienerEval_zero_arg]
  have ha : lanfordWienerScale H≠0 := D.scale_ne
  dsimp only at hh
  simp only [neg_div] at hh
  rw [hh,show (1:ℝ)+(5/2)*(-((2:ℝ)/5))=0 by norm_num,mul_zero,h0,one_pow,h1,
    neg_div,div_self ha]
  norm_num

theorem lanfordWienerReturn_real_intertwines_forward {H : WienerCoeffs} (D : LanfordForwardDomain H)
    {x : ℝ} (hx : |x|≤1) :
    lanfordWienerRealMap (lanfordWienerReturn H) x =
      normalizedRealReturn (lanfordWienerRealMap H) x := by
  let z := (x^2-1)/(5/2)
  let a := lanfordWienerScale H
  have hsq : x^2≤1 := by
    have hh := pow_le_pow_left₀ (abs_nonneg x) hx 2
    simpa only [sq_abs,one_pow] using hh
  have hz : |z|≤1 := by dsimp [z]; rw [abs_le]; constructor <;> linarith only [sq_nonneg x,hsq]
  have ha : a≠0 := D.scale_ne
  have h1 : lanfordWienerRealMap H 1= -a := by
    simp [a,lanfordWienerRealMap,lanfordWienerSquaredEval,lanfordWienerScale,wienerEval_zero_arg]
  have hh := lanfordWienerDivide_eval hz (lanfordWienerNumerator_root_forward D)
  change wienerEval z (lanfordWienerNumerator H)=(1+(5/2)*z)*wienerEval z (lanfordWienerReturn H) at hh
  rw [lanfordWienerNumerator_eval_forward D hz,show 1+(5/2)*z=x^2 by dsimp [z]; ring] at hh
  have hfx : a^2*x^2=(-a*x)^2 := by ring
  change 1+lanfordWienerSquaredEval H ((lanfordWienerSquaredEval H (a^2*x^2))^2)/a=
    x^2*wienerEval z (lanfordWienerReturn H) at hh
  rw [hfx] at hh
  unfold normalizedRealReturn
  rw [h1]
  change 1-x^2*wienerEval z (lanfordWienerReturn H)=
    lanfordWienerSquaredEval H ((lanfordWienerSquaredEval H ((-a*x)^2))^2)/(-a)
  rw [div_neg]
  linarith only [hh]

theorem lanfordWienerReturn_hasDerivAt_forward
    {H : ℝ→WienerCoeffs} {η : WienerCoeffs} {t : ℝ}
    (hH : HasDerivAt H η t) (D : LanfordForwardDomain (H t)) :
    HasDerivAt (fun s => lanfordWienerReturn (H s)) (lanfordWienerReturnTangent (H t) η) t := by
  have hA : HasDerivAt (fun s => lanfordWienerScale (H s)) (η 0) t :=
    ((wienerCoeffCLM 0).hasFDerivAt.comp_hasDerivAt t hH).sub_const 1
  have ha : lanfordWienerScale (H t)≠0 := D.scale_ne
  have hX₁ : HasDerivAt (fun s => lanfordWienerX1 (H s))
      ((2*lanfordWienerScale (H t)*η 0) • lanfordWienerInput) t := by
    simpa only [lanfordWienerX1,Nat.cast_ofNat,Nat.reduceSubDiff,pow_one] using
      (hA.pow 2).smul_const lanfordWienerInput
  have hB := lanfordWienerSquareAt_hasDerivAt hH hX₁
    D.first_norm
  have hX₂ := (wienerMul_isBoundedBilinear.hasFDerivAt _).comp_hasDerivAt t (hB.prodMk hB)
  have hC := lanfordWienerSquareAt_hasDerivAt hH hX₂
    D.second_norm
  have hd := ((hA.inv ha).smul hC).const_add (wienerConst 1)
  have hh := lanfordWienerDivideCLM.hasFDerivAt.comp_hasDerivAt t hd
  simpa only [lanfordWienerReturnTangent,lanfordWienerReturn,lanfordWienerDivideCLM_apply,
    lanfordWienerNumerator,lanfordWienerX2,lanfordWienerB] using hh

private theorem strict_wienerSquare
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E→WienerCoeffs} {f' g' : E →L[ℝ] WienerCoeffs} {x : E}
    (hf : HasStrictFDerivAt f f' x) (hg : HasStrictFDerivAt g g' x)
    (hZ : ‖lanfordWienerZ (g x)‖<1) :
    ∃ D : E →L[ℝ] WienerCoeffs, HasStrictFDerivAt (fun y => lanfordWienerSquareAt (f y) (g y)) D x := by
  have hG := (hg.sub_const (wienerConst 1)).const_smul ((2:ℝ)/5)
  have hP := hf.prodMk hG
  have hc := (wienerComp_hasStrictFDerivAt (f x,lanfordWienerZ (g x)) hZ)
  have hS := hc.comp x hP
  have hm := (wienerMul_isBoundedBilinear.hasStrictFDerivAt
    (g x,wienerComp (f x) (lanfordWienerZ (g x)))).comp x (hg.prodMk hS)
  exact ⟨_,(hasStrictFDerivAt_const (wienerConst 1) x).sub hm⟩

private theorem strict_lanfordWienerReturn_forward {H : WienerCoeffs} (D : LanfordForwardDomain H) :
    ∃ Q : WienerCoeffs →L[ℝ] WienerCoeffs, HasStrictFDerivAt lanfordWienerReturn Q H := by
  have hA := ((wienerCoeffCLM 0).hasStrictFDerivAt (x:=H)).sub_const 1
  have hA' : lanfordWienerScale H≠0 := D.scale_ne
  have hX1 := (hA.pow 2).smul_const lanfordWienerInput
  obtain ⟨B',hB⟩ :=
    strict_wienerSquare (hasStrictFDerivAt_id H) hX1
      D.first_norm
  have hB' : HasStrictFDerivAt lanfordWienerB B' H := hB
  have hX2 := (wienerMul_isBoundedBilinear.hasStrictFDerivAt
    (lanfordWienerB H,lanfordWienerB H)).comp H (hB'.prodMk hB')
  obtain ⟨_,hC⟩ :=
    strict_wienerSquare (hasStrictFDerivAt_id H) hX2
      D.second_norm
  have hAI := (hasStrictFDerivAt_inv' hA').comp H hA
  have hN := (hAI.smul hC).const_add (wienerConst 1)
  exact ⟨_,lanfordWienerDivideCLM.hasStrictFDerivAt.comp H hN⟩

theorem lanfordWeightedReturn_real_intertwines_forward {p : WienerCoeffs}
    (D : LanfordForwardDomain (lanfordUnweight p)) {x : ℝ} (hx : |x|≤1) :
    lanfordRealCoeffMap (lanfordWeightedReturn p) x=normalizedRealReturn (lanfordRealCoeffMap p) x := by
  change lanfordWienerRealMap (lanfordUnweight (lanfordWeight (lanfordWienerReturn (lanfordUnweight p)))) x=_
  rw [lanford_unweight_weight]
  exact lanfordWienerReturn_real_intertwines_forward D hx

theorem lanfordWeightedReturn_hasStrictFDerivAt_forward {p : WienerCoeffs}
    (D : LanfordForwardDomain (lanfordUnweight p)) :
    HasStrictFDerivAt lanfordWeightedReturn (fderiv ℝ lanfordWeightedReturn p) p := by
  let J := lp.singleContinuousLinearMap ℝ (fun _ : ℕ => ℝ) 1 0
  let V := ContinuousLinearMap.id ℝ WienerCoeffs+
    J.comp ((-((9:ℝ)/10)) • wienerCoeffCLM 0)
  let W := ContinuousLinearMap.id ℝ WienerCoeffs+
    J.comp ((9:ℝ) • wienerCoeffCLM 0)
  obtain ⟨Q,hQ⟩ := strict_lanfordWienerReturn_forward D
  have hh : HasStrictFDerivAt lanfordWeightedReturn (W.comp (Q.comp V)) p :=
    W.hasStrictFDerivAt.comp p (hQ.comp p V.hasStrictFDerivAt)
  simpa only [hh.hasFDerivAt.fderiv] using hh

theorem lanfordWeightedReturn_fderiv_apply_forward {p : WienerCoeffs}
    (D : LanfordForwardDomain (lanfordUnweight p)) (v : WienerCoeffs) :
    fderiv ℝ lanfordWeightedReturn p v=
      lanfordWeight (lanfordWienerReturnTangent (lanfordUnweight p) (lanfordUnweight v)) := by
  let J := lp.singleContinuousLinearMap ℝ (fun _ : ℕ => ℝ) 1 0
  let V := ContinuousLinearMap.id ℝ WienerCoeffs+
    J.comp ((-((9:ℝ)/10)) • wienerCoeffCLM 0)
  let W := ContinuousLinearMap.id ℝ WienerCoeffs+
    J.comp ((9:ℝ) • wienerCoeffCLM 0)
  let P := fun t : ℝ => p+t • v
  have hP : HasDerivAt P v 0 := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add p
  have hP0 : P 0=p := by simp only [P,zero_smul,add_zero]
  have hR := (lanfordWeightedReturn_hasStrictFDerivAt_forward D).hasFDerivAt
  rw [←hP0] at hR
  have hF := hR.comp_hasDerivAt 0 hP
  have hV := V.hasFDerivAt.comp_hasDerivAt 0 hP
  have hT := lanfordWienerReturn_hasDerivAt_forward hV
    (show LanfordForwardDomain (V (P 0)) by rw [hP0]; exact D)
  have hw := W.hasFDerivAt.comp_hasDerivAt 0 hT
  have he := hF.unique hw
  simpa only [Function.comp_apply,hP0] using he

private theorem wienerMul_pair_forward_error (a b c e : WienerCoeffs) :
    ‖wienerMul a b-wienerMul c e‖≤‖a-c‖*‖b‖+‖c‖*‖b-e‖ := by
  have he : wienerMul a b-wienerMul c e=wienerMul (a-c) b+wienerMul c (b-e) := by
    rw [wienerMul_sub_left,wienerMul_sub_right]
    abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (wienerMul_norm_le _ _) (wienerMul_norm_le _ _))

set_option maxHeartbeats 800000 in
/-- A rational error ball about an approximate forward iterate remains in
the convergence domain whenever the center satisfies the indicated guard
margins. The bounds do not depend on proximity to the fixed point. -/
theorem lanford_forward_guard_of_center {p q : WienerCoeffs}
    (hd : ‖p-q‖≤(1:ℝ)/10000) (hK : ‖lanfordUnweight q‖≤2)
    (hb0 : (3:ℝ)/10≤lanfordWienerScale (lanfordUnweight q))
    (hb1 : lanfordWienerScale (lanfordUnweight q)≤(9:ℝ)/20)
    (hZ : ‖lanfordWienerZ (lanfordWienerX1 (lanfordUnweight q))‖≤(7:ℝ)/10)
    (hT : ‖lanfordWienerZ (lanfordWienerX2 (lanfordUnweight q))‖≤(7:ℝ)/10) :
    let H := lanfordUnweight p
    (29:ℝ)/100≤lanfordWienerScale H ∧ lanfordWienerScale H≤(1:ℝ)/2 ∧
    ‖lanfordWienerZ (lanfordWienerX1 H)‖≤(3:ℝ)/4 ∧
    ‖lanfordWienerZ (lanfordWienerX2 H)‖≤(3:ℝ)/4 := by
  let H := lanfordUnweight p
  let K := lanfordUnweight q
  let d := ‖p-q‖
  let a := lanfordWienerScale H
  let b := lanfordWienerScale K
  have hd0 : 0≤d := norm_nonneg _
  have hHK : ‖H-K‖≤d := by
    change ‖lanfordUnweight p-lanfordUnweight q‖≤_
    rw [←unweight_sub]
    exact unweight_norm _
  have hH : ‖H‖≤3 := by
    have hh := norm_add_le (H-K) K
    rw [sub_add_cancel] at hh
    change ‖K‖≤2 at hK
    linarith only [hd,hHK,hK,hh]
  have hab : |a-b|≤d := by
    have h := (wiener_abs_coeff_le (H-K) 0).trans hHK
    change |H 0-K 0|≤d at h
    change |(H 0-1)-(K 0-1)|≤d
    simpa only [sub_sub_sub_cancel_right] using h
  have ha0 : (29:ℝ)/100≤a := by
    change (3:ℝ)/10≤b at hb0
    linarith only [hd,hb0,(abs_le.mp hab).1]
  have ha1 : a≤(1:ℝ)/2 := by
    change b≤(9:ℝ)/20 at hb1
    linarith only [hd,hb1,(abs_le.mp hab).2]
  have hSum0 : 0≤a+b := by
    change (3:ℝ)/10≤b at hb0
    linarith only [ha0,hb0]
  have hSum1 : a+b≤1 := by
    change b≤(9:ℝ)/20 at hb1
    linarith only [ha1,hb1]
  have hpow : |a^2-b^2|≤d := by
    rw [show a^2-b^2=(a-b)*(a+b) by ring,abs_mul,abs_of_nonneg hSum0]
    exact (mul_le_mul hab hSum1 hSum0 hd0).trans_eq (mul_one _)
  have hA : ‖lanfordWienerInput‖≤(7:ℝ)/2 := by
    have h := wienerLine_norm 1 (5/2)
    norm_num at h
    exact h
  let X := lanfordWienerX1 H
  let X₀ := lanfordWienerX1 K
  let Z := lanfordWienerZ X
  let Z₀ := lanfordWienerZ X₀
  have hXd : ‖X-X₀‖≤4*d := by
    change ‖a^2 • lanfordWienerInput-b^2 • lanfordWienerInput‖≤_
    rw [←sub_smul,norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul hpow hA (norm_nonneg _) hd0).trans (by linarith only [hd0])
  have hXnorm (c : ℝ) (hc : 0≤c) (hc' : c≤(1:ℝ)/2) :
      ‖c^2 • lanfordWienerInput‖≤1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul (pow_le_pow_left₀ hc hc' 2) hA (norm_nonneg _) (by norm_num)).trans
      (by norm_num)
  have hX : ‖X‖≤1 := hXnorm a (by linarith only [ha0]) ha1
  have hX₀ : ‖X₀‖≤1 := hXnorm b
    (by change (3:ℝ)/10≤b at hb0; linarith only [hb0])
    (by change b≤(9:ℝ)/20 at hb1; linarith only [hb1])
  have hZerr (x y : WienerCoeffs) :
      ‖lanfordWienerZ x-lanfordWienerZ y‖=((2:ℝ)/5)*‖x-y‖ := by
    rw [lanfordWienerZ,lanfordWienerZ,←smul_sub,sub_sub_sub_cancel_right,norm_smul,
      Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤2/5)]
  have hZd : ‖Z-Z₀‖≤((8:ℝ)/5)*d := by
    change ‖lanfordWienerZ X-lanfordWienerZ X₀‖≤_
    rw [hZerr]
    exact (mul_le_mul_of_nonneg_left hXd (by norm_num)).trans_eq (by ring)
  have hZ₀ : ‖Z₀‖≤(3:ℝ)/4 := hZ.trans (by norm_num)
  have hZ₁ : ‖Z‖≤(3:ℝ)/4 := by
    have hh := norm_add_le (Z-Z₀) Z₀
    rw [sub_add_cancel] at hh
    change ‖Z₀‖≤(7:ℝ)/10 at hZ
    linarith only [hh,hZd,hd,hZ]
  let U := wienerComp H Z
  let U₀ := wienerComp K Z₀
  have hU : ‖U‖≤3 := (wienerComp_norm_le _ _ (hZ₁.trans (by norm_num))).trans hH
  have hU₀ : ‖U₀‖≤2 := (wienerComp_norm_le _ _ (hZ₀.trans (by norm_num))).trans hK
  have hUd : ‖U-U₀‖≤14*d := by
    have hv := wienerComp_pair_variation hK hHK hZ₁ hZ₀ (by norm_num)
      (show LanfordVariation Z Z₀ ((3:ℝ)/4) (((8:ℝ)/5)*d) from ⟨hZ₀,hZd⟩)
    exact hv.dn.trans (by nlinarith only [hd0])
  let B := lanfordWienerB H
  let B₀ := lanfordWienerB K
  have hBd : ‖B-B₀‖≤26*d := by
    change ‖(wienerConst 1-wienerMul X U)-(wienerConst 1-wienerMul X₀ U₀)‖≤_
    rw [sub_sub_sub_cancel_left,norm_sub_rev]
    exact ((wienerMul_pair_forward_error X U X₀ U₀).trans
      (add_le_add (mul_le_mul hXd hU (norm_nonneg _) (by positivity))
        (mul_le_mul hX₀ hUd (norm_nonneg _) (by norm_num)))).trans_eq (by ring)
  have hB₀ : ‖B₀‖≤3 := by
    change ‖wienerConst 1-wienerMul X₀ U₀‖≤_
    refine (norm_sub_le _ _).trans ?_
    have hn := (wienerMul_norm_le X₀ U₀).trans (mul_le_mul hX₀ hU₀ (norm_nonneg _) (by norm_num))
    change ‖wienerMonomial 0 1‖+_≤_
    rw [wienerMonomial_norm,abs_one]
    linarith only [hn]
  have hB : ‖B‖≤4 := by
    have h := norm_add_le (B-B₀) B₀
    rw [sub_add_cancel] at h
    linarith only [h,hBd,hB₀,hd]
  have hYd : ‖lanfordWienerX2 H-lanfordWienerX2 K‖≤182*d := by
    change ‖wienerMul B B-wienerMul B₀ B₀‖≤_
    exact ((wienerMul_pair_forward_error B B B₀ B₀).trans
      (add_le_add (mul_le_mul hBd hB (norm_nonneg _) (by positivity))
        (mul_le_mul hB₀ hBd (norm_nonneg _) (by norm_num)))).trans_eq (by ring)
  refine ⟨ha0,ha1,hZ₁,?_⟩
  have h := norm_add_le (lanfordWienerZ (lanfordWienerX2 H)-lanfordWienerZ (lanfordWienerX2 K))
    (lanfordWienerZ (lanfordWienerX2 K))
  rw [sub_add_cancel,hZerr] at h
  change ‖lanfordWienerZ (lanfordWienerX2 K)‖≤(7:ℝ)/10 at hT
  linarith only [h,hYd,hd,hT]

theorem lanford_forward_domain_of_center {p q : WienerCoeffs}
    (hd : ‖p-q‖≤(1:ℝ)/10000) (hK : ‖lanfordUnweight q‖≤2)
    (hb0 : (3:ℝ)/10≤lanfordWienerScale (lanfordUnweight q))
    (hb1 : lanfordWienerScale (lanfordUnweight q)≤(9:ℝ)/20)
    (hZ : ‖lanfordWienerZ (lanfordWienerX1 (lanfordUnweight q))‖≤(7:ℝ)/10)
    (hT : ‖lanfordWienerZ (lanfordWienerX2 (lanfordUnweight q))‖≤(7:ℝ)/10) :
    LanfordForwardDomain (lanfordUnweight p) := by
  obtain ⟨ha,_,h1,h2⟩ := lanford_forward_guard_of_center hd hK hb0 hb1 hZ hT
  exact ⟨by linarith only [ha],h1.trans_lt (by norm_num),h2.trans_lt (by norm_num)⟩

/-- The finite numerical inputs for a single forward enclosure. -/
structure LanfordForwardStep (c c' : WienerCoeffs) (r r' L ε : ℝ) : Prop where
  guard : ∀ q∈Metric.closedBall c r, LanfordForwardDomain (lanfordUnweight q)
  derivative_bound : ∀ q∈Metric.closedBall c r, ‖fderiv ℝ lanfordWeightedReturn q‖≤L
  residual : ‖lanfordWeightedReturn c-c'‖≤ε
  budget : L*r+ε≤r'
  nonneg : 0≤L

theorem LanfordForwardStep.map_ball {c c' u : WienerCoeffs} {r r' L ε : ℝ}
    (h : LanfordForwardStep c c' r r' L ε) (hu : ‖u-c‖≤r) :
    ‖lanfordWeightedReturn u-c'‖≤r' := by
  have huB : u∈Metric.closedBall c r := Metric.mem_closedBall.mpr (by rwa [dist_eq_norm])
  have hc : c∈Metric.closedBall c r := Metric.mem_closedBall_self ((norm_nonneg _).trans hu)
  have hv : ‖lanfordWeightedReturn u-lanfordWeightedReturn c‖≤L*‖u-c‖ :=
    Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜:=ℝ)
      (fun q hq => ((lanfordWeightedReturn_hasStrictFDerivAt_forward
        (h.guard q hq)).hasFDerivAt).hasFDerivWithinAt)
      h.derivative_bound (convex_closedBall c r) hc huB
  have hh := norm_add_le (lanfordWeightedReturn u-lanfordWeightedReturn c)
    (lanfordWeightedReturn c-c')
  rw [sub_add_sub_cancel] at hh
  exact hh.trans ((add_le_add (hv.trans (mul_le_mul_of_nonneg_left hu h.nonneg)) h.residual).trans h.budget)

/-- A finite sequence of approximate returns with error radii. Each
residual is measured against the actual infinite coefficient return. -/
structure LanfordForwardTube (u : WienerCoeffs) (c : ℕ→WienerCoeffs) (r : ℕ→ℝ) (N : ℕ) : Prop where
  seed : ‖u-c 0‖≤r 0
  step : ∀ n<N, ∃ L ε, LanfordForwardStep (c n) (c (n+1)) (r n) (r (n+1)) L ε

theorem LanfordForwardTube.error {u : WienerCoeffs} {c : ℕ→WienerCoeffs}
    {r : ℕ→ℝ} {N : ℕ} (h : LanfordForwardTube u c r N) :
    ∀ n≤N, ‖(lanfordWeightedReturn^[n]) u-c n‖≤r n := by
  intro n
  induction n with
  | zero => exact fun _ => h.seed
  | succ n ih =>
    intro hn
    obtain ⟨_,_,hstep⟩ := h.step n (Nat.lt_of_succ_le hn)
    rw [Function.iterate_succ_apply']
    exact hstep.map_ball (ih (Nat.le_of_lt (Nat.lt_of_succ_le hn)))

theorem LanfordForwardTube.domain {u : WienerCoeffs} {c : ℕ→WienerCoeffs}
    {r : ℕ→ℝ} {N : ℕ} (h : LanfordForwardTube u c r N) (n : ℕ) (hn : n<N) :
    LanfordForwardDomain (lanfordUnweight ((lanfordWeightedReturn^[n]) u)) := by
  obtain ⟨_,_,hstep⟩ := h.step n hn
  exact hstep.guard _ (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact h.error n hn.le))

theorem lanford_forward_endpoint_error {u c : WienerCoeffs} {r : ℝ} (h : ‖u-c‖≤r) :
    |lanfordRealCoeffMap u 1-lanfordRealCoeffMap c 1|≤r/10 := by
  simp only [lanfordRealCoeffMap_endpoint]
  have hh := (wiener_abs_coeff_le (u-c) 0).trans h
  change |u 0-c 0|≤r at hh
  rw [show (1-u 0/10)-(1-c 0/10)= -(u 0-c 0)/10 by ring,
    abs_div,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ)≤10)]
  exact div_le_div_of_nonneg_right hh (by norm_num)

/-- If the numerical tubes hold continuously across the parameter bracket,
strict endpoint signs certify a first zero at depth N. Earlier endpoints
are strictly negative for every parameter in the bracket. -/
theorem lanford_forward_crossing_of_tubes
    {a b : ℝ} (hab : a≤b) {N : ℕ}
    {Γ : ℝ→WienerCoeffs} (hΓ : ContinuousOn Γ (Icc a b))
    {c : ℝ→ℕ→WienerCoeffs} {r : ℝ→ℕ→ℝ}
    (hTube : ∀ t∈Icc a b, LanfordForwardTube (Γ t) (c t) (r t) N)
    (hEarlier : ∀ t∈Icc a b, ∀ n<N, 10+r t n<(c t n) 0)
    (hLeft : 10+r a N<(c a N) 0) (hRight : (c b N) 0+r b N<10) :
    ∃ t∈Ioo a b,
      lanfordRealCoeffMap ((lanfordWeightedReturn^[N]) (Γ t)) 1=0 ∧
      ∀ n<N, lanfordRealCoeffMap ((lanfordWeightedReturn^[n]) (Γ t)) 1<0 := by
  let P := fun (n : ℕ) (t : ℝ) => (lanfordWeightedReturn^[n]) (Γ t)
  let F := fun n t => lanfordRealCoeffMap (P n t) 1
  have hCont (n : ℕ) (hn : n≤N) : ContinuousOn (P n) (Icc a b) := by
    induction n with
    | zero => exact hΓ
    | succ n ih =>
      intro t ht
      have hn' := Nat.lt_of_succ_le hn
      have hC := (lanfordWeightedReturn_hasStrictFDerivAt_forward
        ((hTube t ht).domain n hn')).continuousAt
      have hcc : ContinuousWithinAt (lanfordWeightedReturn ∘ P n) (Icc a b) t :=
        ContinuousAt.comp_continuousWithinAt (f:=P n) (x:=t) hC (ih hn'.le t ht)
      simpa only [P,Function.comp_def,Function.iterate_succ_apply'] using hcc
  have hCF : ContinuousOn (F N) (Icc a b) := by
    have hc : Continuous (fun u : WienerCoeffs => lanfordRealCoeffMap u 1) := by
      simp only [lanfordRealCoeffMap_endpoint]
      exact continuous_const.sub ((wienerCoeffCLM 0).continuous.div_const 10)
    exact hc.continuousOn.comp (hCont N le_rfl) (mapsTo_univ _ _)
  have hErr (t : ℝ) (ht : t∈Icc a b) (n : ℕ) (hn : n≤N) :
      |F n t-(1-(c t n) 0/10)|≤r t n/10 := by
    rw [←lanfordRealCoeffMap_endpoint]
    exact lanford_forward_endpoint_error ((hTube t ht).error n hn)
  have hL : F N a<0 := by
    linarith only [(abs_le.mp (hErr a (left_mem_Icc.mpr hab) N le_rfl)).2,hLeft]
  have hR : 0<F N b := by
    linarith only [(abs_le.mp (hErr b (right_mem_Icc.mpr hab) N le_rfl)).1,hRight]
  obtain ⟨t,ht,ht0⟩ := intermediate_value_Icc hab hCF
    (show (0:ℝ)∈Icc (F N a) (F N b) from ⟨hL.le,hR.le⟩)
  refine ⟨t,⟨lt_of_le_of_ne ht.1 ?_,lt_of_le_of_ne ht.2 ?_⟩,ht0,fun n hn => ?_⟩
  · rintro rfl
    exact hL.ne ht0
  · rintro rfl
    exact hR.ne ht0.symm
  · exact (show F n t<0 by
      linarith only [(abs_le.mp (hErr t ht n hn.le)).2,hEarlier t ht n hn])

/-- A residual computed at any center in the certified ball gives an
enclosure for the same exact fixed point, with no change of chart. -/
theorem lanford_fixed_point_distance_of_newton_residual {p q : WienerCoeffs}
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hq : q∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hFix : lanfordWeightedNewton p=p) :
    ‖p-q‖≤10*‖lanfordWeightedNewton q-q‖ := by
  have hLip := (lipschitzOnWith_iff_dist_le_mul.mp lanford_weighted_contraction_certified) p hp q hq
  change dist (lanfordWeightedNewton p) (lanfordWeightedNewton q)≤((9:ℝ)/10)*dist p q at hLip
  rw [hFix,dist_eq_norm,dist_eq_norm] at hLip
  have hT := dist_triangle p (lanfordWeightedNewton q) q
  simp only [dist_eq_norm] at hT
  linarith only [hLip,hT]

#print axioms lanfordWeightedReturn_real_intertwines_forward
#print axioms lanfordWeightedReturn_hasStrictFDerivAt_forward
#print axioms lanfordWeightedReturn_fderiv_apply_forward
#print axioms lanford_forward_guard_of_center
#print axioms lanford_forward_domain_of_center
#print axioms LanfordForwardStep.map_ball
#print axioms LanfordForwardTube.error
#print axioms LanfordForwardTube.domain
#print axioms lanford_forward_endpoint_error
#print axioms lanford_forward_crossing_of_tubes
#print axioms lanford_fixed_point_distance_of_newton_residual

end
end FeigenbaumTangency
