import Witness.LanfordBackwardOrbit
import Witness.LanfordActualStableLevel
import Witness.LanfordSmoothExpandingLine
import Witness.LanfordActualReturnQuadratic

namespace FeigenbaumTangency
open Set Function Filter
open scoped Topology NNReal
noncomputable section

/-- The exact real endpoint is affine in the weighted coefficient head. -/
theorem lanfordRealCoeffMap_endpoint (p : WienerCoeffs) :
    lanfordRealCoeffMap p 1=1-p 0/10 := by
  have h := oldCoeffDirection_one p
  change lanfordRealCoeffMap p 1-1=-(p 0/10) at h
  linarith only [h]

set_option maxHeartbeats 1000000 in
/-- A local expanding curve of the actual weighted Lanford return, with a
backward itinerary of the exact operator in its certified domain. The
numerical crossing requires continuation beyond this local construction. -/
theorem exists_lanford_actual_expanding_curve :
    ∃ p∈Metric.ball lanfordWeightedCenter ((6:ℝ)/10000), lanfordWeightedNewton p=p ∧
      lanfordWeightedReturn p=p ∧
      ∃ (lam : ℝ) (ell : WienerCoeffs→L[ℝ] ℝ) (e : WienerCoeffs) (C : LanfordStableChart)
        (r : ℝ) (Γ : ℝ → WienerCoeffs) (M : ℝ),
        0<r ∧ 0≤M ∧ (7:ℝ)/2≤lam ∧ ell e=1 ∧ e 0≠0 ∧
        lanfordReturnDerivative p e=lam • e ∧
        Γ 0=p ∧ HasDerivAt Γ e 0 ∧ lanfordRealCoeffMap p 1<0 ∧
        HasDerivAt (fun t => lanfordRealCoeffMap (Γ t) 1) (-(e 0/10)) 0 ∧
        (∀ t : ℝ, ell (Γ t-p)=t) ∧
        ContinuousOn Γ (Metric.closedBall 0 r) ∧
        HasDerivAt (fun t => ell (lanfordWeightedReturn (Γ t)-p)) lam 0 ∧
        (∀ x : ℝ, |x|≤r → ‖Γ x-p-x • e‖≤M*x^2 ∧
          |ell (lanfordWeightedReturn (Γ x)-p)-lam*x|≤M*x^2) ∧
        (∀ x y : ℝ, |x|≤r → |y|≤r →
          |ell (lanfordWeightedReturn (Γ x)-p)-ell (lanfordWeightedReturn (Γ y)-p)-lam*(x-y)|
            ≤ (1:ℝ)/100*|x-y|) ∧
        (∀ x : ℝ, |x|≤r → ‖C (lanfordWeightedReturn (Γ x)-p)‖≤(lam+1/100)*|x|) ∧
        (∀ x : ℝ, |x| ≤ backwardOrbitRate*r →
          ‖C (lanfordWeightedReturn (Γ x)-p)‖≤r →
          lanfordWeightedReturn (Γ x)=Γ (ell (lanfordWeightedReturn (Γ x)-p))) ∧
        ∀ x : ℝ, |x|≤r → ∃ orbit : ℕ → WienerCoeffs,
          orbit 0=Γ x ∧
          (∀ n : ℕ, lanfordWeightedReturn (orbit (n+1))=orbit n) ∧
          (∀ n : ℕ, EqOn (normalizedRealReturn (lanfordRealCoeffMap (orbit (n+1))))
            (lanfordRealCoeffMap (orbit n)) (Icc (-1:ℝ) 1)) ∧
          (∀ n : ℕ, orbit n∈Metric.ball lanfordWeightedCenter ((6:ℝ)/10000) ∧
            ‖C (orbit n-p)‖≤backwardOrbitRate^n*|x|) := by
  obtain ⟨p,hp,_⟩ := existsUnique_lanford_weighted_fixed
  have hpB : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) := Metric.mem_closedBall.mpr hp.1
  have hpO := lanford_certified_fixed_point_mem_open_ball hpB hp.2
  have hpD := lanfordUnweight_domain_of_weighted_dist hp.1
  have hpFix : lanfordWeightedReturn p=p := by
    unfold lanfordWeightedReturn
    rw [lanfordWeightedNewton_fixed_implies_return_fixed hp.2]
    apply lp.ext
    funext n
    cases n with
    | zero => rw [lanfordWeight_zero,lanfordUnweight_zero]; ring
    | succ n => rw [lanfordWeight_tail,lanfordUnweight_tail]
  obtain ⟨ell,e,lam,hLam,he,hEll0,hAe,hEll,hTail,_⟩ := lanfordReturn_derivative_hyperbolic hpB
  have he0 : e≠0 := by
    intro h
    rw [h,map_zero] at he
    exact zero_ne_one he
  have hHead := lanford_expanding_vector_head_ne_zero hpB hLam he0 hAe
  let C := wienerStableChart ell e hEll0 he
  obtain ⟨B,hB,hDiag⟩ := wienerStableChart_conjugates_derivative hEll0 he hAe hEll hTail
  let f := lanfordReturnInStableChart p C
  let A := lanfordStableDiagonal lam B
  let H := fun z : LanfordStablePoint => f z-A z
  have hf' : HasStrictFDerivAt f A 0 := lanfordReturnInStableChart_hasStrictFDerivAt hpD hDiag
  have hH : HasStrictFDerivAt H (0 : LanfordStablePoint →L[ℝ] LanfordStablePoint) 0 := by
    have hh := hf'.sub (A.hasStrictFDerivAt (x:=0))
    change HasStrictFDerivAt H (A-A) 0 at hh
    simpa only [sub_self] using hh
  have hH0 : H 0=0 := by simp [H,f,lanfordReturnInStableChart,hpFix,A]
  have hf : diagonalOrbitMap lam B H=f := by
    funext z
    change A z+(f z-A z)=f z
    abel
  obtain ⟨V,hV,hLip⟩ := hH.exists_lipschitzOnWith_of_nnnorm_lt ((1:ℝ≥0)/100)
    (by rw [nnnorm_zero]; norm_num)
  have hOC : Continuous (fun z : LanfordStablePoint => p+C.symm z) :=
    continuous_const.add C.symm.continuous
  have hDomEv : ∀ᶠ z in 𝓝 (0:LanfordStablePoint),
      p+C.symm z∈Metric.ball lanfordWeightedCenter ((6:ℝ)/10000) := by
    have hh : p+C.symm (0:LanfordStablePoint)∈Metric.ball lanfordWeightedCenter ((6:ℝ)/10000) := by
      simpa only [map_zero,add_zero] using hpO
    exact hOC.continuousAt.tendsto.eventually (Metric.isOpen_ball.mem_nhds hh)
  have hVN : ∀ᶠ z in 𝓝 (0:LanfordStablePoint), z∈V := hV
  obtain ⟨δ,hδ,hδV⟩ := Metric.mem_nhds_iff.mp (hVN.and hDomEv)
  obtain ⟨rQ,hrQ,K,hK,hQuad⟩ := lanfordWeightedReturn_local_quadratic_remainder hpD
  let J := C.symm.toContinuousLinearMap
  let r := min (δ/2) (rQ/(‖J‖+1))
  have hJ₁ : 0<‖J‖+1 := by positivity
  have hr : 0<r := lt_min (half_pos hδ) (div_pos hrQ hJ₁)
  have hn (z : LanfordStablePoint) (hz : ‖z‖≤r) :
      z∈V ∧ p+C.symm z∈Metric.ball lanfordWeightedCenter ((6:ℝ)/10000) := hδV
    (by rw [Metric.mem_ball,dist_zero_right]; exact (hz.trans (min_le_left _ _)).trans_lt (half_lt_self hδ))
  have hHL (x y : LanfordStablePoint) (hx : ‖x‖≤r) (hy : ‖y‖≤r) :
      ‖H x-H y‖≤((1:ℝ)/100)*‖x-y‖ := by
    simpa only [NNReal.coe_div,NNReal.coe_ofNat] using
      (lipschitzOnWith_iff_norm_sub_le.mp hLip) (hn x hx).1 (hn y hy).1
  let Kc := ‖C.toContinuousLinearMap‖*K*‖J‖^2
  have hKc : 0≤Kc := by dsimp [Kc]; positivity
  have hHQ (z : LanfordStablePoint) (hz : ‖z‖≤r) : ‖H z‖≤Kc*‖z‖^2 := by
    have hJz : ‖J z‖≤‖J‖*‖z‖ := J.le_opNorm z
    have hSmall : ‖p+J z-p‖≤rQ := by
      rw [add_sub_cancel_left]
      have hh := (le_div_iff₀ hJ₁).1 (hz.trans (min_le_right _ _))
      exact hJz.trans (by nlinarith only [hh,norm_nonneg z])
    have he : H z = C (lanfordWeightedReturn (p+J z)-lanfordWeightedReturn p-
        lanfordReturnDerivative p (p+J z-p)) := by
      have hh : A z=C (lanfordReturnDerivative p (J z)) := (hDiag z).symm
      change C (lanfordWeightedReturn (p+J z)-p)-A z=_
      rw [hh,hpFix,add_sub_cancel_left]
      simp only [map_sub]
    have hB := hQuad _ hSmall
    rw [add_sub_cancel_left] at hB
    rw [he,add_sub_cancel_left]
    refine (C.toContinuousLinearMap.le_opNorm _).trans ?_
    calc
      _ ≤ ‖C.toContinuousLinearMap‖*(K*(‖J‖*‖z‖)^2) :=
        mul_le_mul_of_nonneg_left (hB.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg (J z)) hJz 2) hK)) (norm_nonneg _)
      _ = Kc*‖z‖^2 := by dsimp only [Kc]; ring
  have hlam : 0<lam := by linarith only [hLam]
  have hq : |lam⁻¹|≤(1:ℝ)/2 := by
    rw [abs_of_pos (inv_pos.mpr hlam)]
    exact (inv_anti₀ (by norm_num : (0:ℝ)<7/2) hLam).trans (by norm_num)
  obtain ⟨ψ,hψ0,hψD,hψL,hψQuad,hFwd,hOrbit⟩ :=
    exists_differentiable_weighted_backward_graph hr hlam.ne' hq hB hH0 hHL hH.hasFDerivAt
  let Γ := fun x => p+C.symm (x,ψ x)
  have hΓ0 : Γ 0=p := by simp only [Γ,hψ0,show ((0:ℝ),(0:WienerCoeffs))=0 from rfl,map_zero,add_zero]
  have hCE : C.symm ((1:ℝ),(0:WienerCoeffs))=e := by
    rw [show C=wienerStableChart ell e hEll0 he from rfl,wienerStableChart_symm_apply,map_zero,one_smul,add_zero]
  have hΓD : HasDerivAt Γ e 0 := by
    have h := (C.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_id (0:ℝ)).prodMk hψD)).const_add p
    change HasDerivAt Γ (C.symm ((1:ℝ),(0:WienerCoeffs))) 0 at h
    rwa [hCE] at h
  have hEnd : HasDerivAt (fun t => lanfordRealCoeffMap (Γ t) 1) (-(e 0/10)) 0 := by
    simp only [lanfordRealCoeffMap_endpoint]
    have he := (wienerCoeffCLM 0).hasFDerivAt.comp_hasDerivAt 0 hΓD
    have hh := ((hasDerivAt_const (0:ℝ) (1:ℝ))).sub (he.div_const (10:ℝ))
    simpa only [Function.comp_apply,zero_sub,wienerCoeffCLM_apply] using hh
  have hEll' (t : ℝ) : ell (Γ t-p)=t := by
    have h := congrArg Prod.fst (C.apply_symm_apply (t,ψ t))
    change ell (C.symm (t,ψ t))=t at h
    change ell (p+C.symm (t,ψ t)-p)=t
    rwa [add_sub_cancel_left]
  have hCont : ContinuousOn Γ (Metric.closedBall 0 r) := hOC.comp_continuousOn
    (continuous_id.continuousOn.prodMk hψL.continuousOn)
  have hInduced : HasDerivAt (fun t => ell (lanfordWeightedReturn (Γ t)-p)) lam 0 := by
    have he' := (lanfordWeightedReturn_hasStrictFDerivAt hpD).hasFDerivAt.comp_hasDerivAt_of_eq
      0 hΓD hΓ0.symm
    have hh := ell.hasFDerivAt.comp_hasDerivAt 0 (he'.sub_const p)
    change HasDerivAt (fun t => ell (lanfordWeightedReturn (Γ t)-p))
      (ell (lanfordReturnDerivative p e)) 0 at hh
    rwa [hAe,map_smul,smul_eq_mul,he,mul_one] at hh
  have hChart (x : ℝ) (hx : |x|≤r) : ‖(x,ψ x)‖≤r := by
    obtain ⟨z,h0,_,hz⟩ := hOrbit x hx
    have hh := hz 0
    rw [h0,pow_zero,one_mul] at hh
    exact hh.trans hx
  let M := max (‖J‖*(50*Kc)) Kc
  have hM : 0≤M := hKc.trans (le_max_right _ _)
  have hBoth (x : ℝ) (hx : |x|≤r) :
      ‖Γ x-p-x • e‖≤M*x^2 ∧
      |ell (lanfordWeightedReturn (Γ x)-p)-lam*x|≤M*x^2 := by
    have hPt : ‖(x,ψ x)‖≤|x| := by
      obtain ⟨z,h0,_,hz⟩ := hOrbit x hx
      have hh := hz 0
      simpa only [h0,pow_zero,one_mul] using hh
    constructor
    · have hEq : Γ x-p-x • e=J (0,ψ x) := by
        change p+C.symm (x,ψ x)-p-x • e=C.symm (0,ψ x)
        rw [add_sub_cancel_left]
        have he : C.symm (x,(0:WienerCoeffs))=x • e := by
          rw [show C=wienerStableChart ell e hEll0 he from rfl,wienerStableChart_symm_apply,map_zero,add_zero]
        rw [←he,←map_sub,Prod.mk_sub_mk,sub_self,sub_zero]
      rw [hEq]
      have hh := hψQuad Kc hKc hHQ x hx
      have hJn := J.le_opNorm ((0:ℝ),ψ x)
      rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)] at hJn
      exact ((hJn.trans (mul_le_mul_of_nonneg_left hh (norm_nonneg _))).trans_eq
        (by rw [sq_abs]; ring)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    · change |(H (x,ψ x)).1|≤_
      exact (((norm_fst_le (H (x,ψ x))).trans (hHQ _ (hPt.trans hx))).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hPt 2) hKc)).trans
        (by rw [sq_abs]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  have hCoord (x y : ℝ) (hx : |x|≤r) (hy : |y|≤r) :
      |ell (lanfordWeightedReturn (Γ x)-p)-ell (lanfordWeightedReturn (Γ y)-p)-lam*(x-y)|
        ≤ (1:ℝ)/100*|x-y| := by
    let T := fun t => ell (lanfordWeightedReturn (Γ t)-p)
    have hI (t : ℝ) : T t-lam*t=(H (t,ψ t)).1 := rfl
    have hxB : x∈Metric.closedBall 0 r := by
      simpa only [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] using hx
    have hyB : y∈Metric.closedBall 0 r := by
      simpa only [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] using hy
    have hψ := (lipschitzOnWith_iff_norm_sub_le.mp hψL) hxB hyB
    have hPair : ‖(x,ψ x)-(y,ψ y)‖≤|x-y| := by
      change ‖(x-y,ψ x-ψ y)‖≤_
      rw [Prod.norm_def,Real.norm_eq_abs]
      exact max_le le_rfl (by simpa only [NNReal.coe_one,one_mul,Real.norm_eq_abs] using hψ)
    change |T x-T y-lam*(x-y)|≤_
    rw [show T x-T y-lam*(x-y)=(T x-lam*x)-(T y-lam*y) by ring,hI x,hI y]
    exact ((norm_fst_le (H (x,ψ x)-H (y,ψ y))).trans
      (hHL _ _ (hChart x hx) (hChart y hy))).trans (mul_le_mul_of_nonneg_left hPair (by norm_num))
  have hForwardSize (x : ℝ) (hx : |x|≤r) :
      ‖C (lanfordWeightedReturn (Γ x)-p)‖≤(lam+1/100)*|x| := by
    let z : LanfordStablePoint := (x,ψ x)
    change ‖f z‖≤_
    have hPt : ‖z‖≤|x| := by
      obtain ⟨w,hw0,_,hw⟩ := hOrbit x hx
      have hh := hw 0
      simpa only [z,hw0,pow_zero,one_mul] using hh
    have hHx : ‖H z‖≤(1:ℝ)/100*‖z‖ := by
      have hh := hHL z 0 (hPt.trans hx) (by simpa using hr.le)
      simpa only [hH0,sub_zero] using hh
    have hA : ‖A z‖≤lam*‖z‖ := by
      change ‖(lam*z.1,B z.2)‖≤_
      rw [Prod.norm_def,Real.norm_eq_abs,abs_mul,abs_of_pos hlam]
      exact max_le (mul_le_mul_of_nonneg_left (norm_fst_le z) hlam.le)
        ((B.le_opNorm _).trans (mul_le_mul (by linarith only [hB,hLam]) (norm_snd_le z)
          (norm_nonneg _) hlam.le))
    have hAdd : f z=A z+H z := by dsimp [H]; abel
    rw [hAdd]
    exact (((norm_add_le _ _).trans (add_le_add hA hHx)).trans_eq
      (by ring)).trans (mul_le_mul_of_nonneg_left hPt (by positivity))
  have hInv (x : ℝ) (hx : |x| ≤ backwardOrbitRate*r)
      (hy : ‖C (lanfordWeightedReturn (Γ x)-p)‖≤r) :
      lanfordWeightedReturn (Γ x)=Γ (ell (lanfordWeightedReturn (Γ x)-p)) := by
    let Y := lanfordWeightedReturn (Γ x)
    let s := ell (Y-p)
    have hy' : ‖diagonalOrbitMap lam B H (x,ψ x)‖≤r := by
      rw [hf]
      exact hy
    have h := hFwd x hx hy'
    change (diagonalOrbitMap lam B H (x,ψ x)).2=ψ ((diagonalOrbitMap lam B H (x,ψ x)).1) at h
    rw [hf] at h
    change (C (Y-p)).2=ψ s at h
    have heq : C (Y-p)=(s,ψ s) := Prod.ext rfl h
    have hV := congrArg C.symm heq
    rw [C.symm_apply_apply] at hV
    change Y=p+C.symm (s,ψ s)
    rw [←hV]
    abel
  have hBaseEnd : lanfordRealCoeffMap p 1<0 := by
    have hs := hpD.scale_interval.1
    rw [lanfordWienerScale,lanfordUnweight_zero] at hs
    rw [lanfordRealCoeffMap_endpoint]
    linarith only [hs]
  refine ⟨p,hpO,hp.2,hpFix,lam,ell,e,C,r,Γ,M,hr,hM,hLam,he,hHead,hAe,hΓ0,hΓD,hBaseEnd,hEnd,hEll',hCont,hInduced,hBoth,hCoord,hForwardSize,hInv,
    fun x hx => ?_⟩
  obtain ⟨z,hz0,hz,hzB⟩ := hOrbit x hx
  let w := fun n => p+C.symm (z n)
  have hBound (n : ℕ) : ‖z n‖≤r :=
    (hzB n).trans ((mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀
      (by norm_num [backwardOrbitRate]) (by norm_num [backwardOrbitRate]))).trans hx)
  have hwM (n : ℕ) : w n∈Metric.ball lanfordWeightedCenter ((6:ℝ)/10000) :=
    (hn _ (hBound n)).2
  have hwR (n : ℕ) : lanfordWeightedReturn (w (n+1))=w n := by
    have hStep := hz n
    rw [hf,show f=lanfordReturnInStableChart p C from rfl] at hStep
    change lanfordWeightedReturn (p+C.symm (z (n+1)))=p+C.symm (z n)
    rw [hStep,lanfordReturnInStableChart,C.symm_apply_apply]
    abel
  refine ⟨w,by rw [show w 0=p+C.symm (z 0) from rfl,hz0],hwR,fun n y hy => ?_,fun n => ?_⟩
  · have hDom := lanfordUnweight_domain_of_weighted_dist (Metric.mem_ball.mp (hwM (n+1))).le
    have h := lanfordWeightedReturn_real_intertwines hDom (abs_le.mpr hy)
    rw [hwR n] at h
    exact h.symm
  · refine ⟨hwM n,?_⟩
    change ‖C (p+C.symm (z n)-p)‖≤_
    rw [add_sub_cancel_left,C.apply_symm_apply]
    exact hzB n

/-- Reparameterize the local branch by unit infinitesimal endpoint
displacement, the orientation used by the continuation scout. -/
theorem lanford_expanding_endpoint_unit_speed {Γ : ℝ → WienerCoeffs} {e : WienerCoeffs}
    (he : e 0≠0)
    (h : HasDerivAt (fun t => lanfordRealCoeffMap (Γ t) 1) (-(e 0/10)) 0) :
    HasDerivAt (fun s => lanfordRealCoeffMap (Γ (s/(-(e 0/10)))) 1) 1 0 := by
  let d := -(e 0/10)
  have hd : d≠0 := neg_ne_zero.mpr (div_ne_zero he (by norm_num))
  have hScale : HasDerivAt (fun s : ℝ => s/d) (1/d) 0 := (hasDerivAt_id 0).div_const d
  have hD := h.comp_of_eq 0 hScale (by simp)
  change HasDerivAt (fun s => lanfordRealCoeffMap (Γ (s/d)) 1) (d*(1/d)) 0 at hD
  rwa [mul_one_div,div_self hd] at hD

#print axioms lanfordRealCoeffMap_endpoint
#print axioms exists_lanford_actual_expanding_curve
#print axioms lanford_expanding_endpoint_unit_speed
end
end FeigenbaumTangency
