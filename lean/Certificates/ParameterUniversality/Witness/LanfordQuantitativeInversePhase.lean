import Witness.LanfordInverseSignedPhase
import Witness.LanfordInversePhaseRegular
import Witness.LanfordDepth32FirstZero
import Witness.LanfordBackwardGraphChords

namespace FeigenbaumTangency
open Set Filter Function
open scoped NNReal Topology
noncomputable section
open LanfordGrid

def lanfordPhaseRadius : ℝ := lanfordQuantitativeGraphRadius 150000/2

theorem lanfordPhaseRadius_eq : lanfordPhaseRadius=(1:ℝ)/510003400 := by
  unfold lanfordPhaseRadius lanfordQuantitativeGraphRadius
  rw [min_eq_right (by norm_num)]
  norm_num

/-- Quantitative chart, expanding graph, and inverse phase for one
and the same exact fixed point. -/
structure LanfordCertifiedPhaseGraph (p : WienerCoeffs) where
  ell : WienerCoeffs→L[ℝ] ℝ
  e : WienerCoeffs
  lam : ℝ
  Γ : ℝ→WienerCoeffs
  b : ℝ→ℝ
  κ : ℝ→ℝ
  K : ℝ
  lam_lower : (7:ℝ)/2 ≤ lam
  K_nonneg : 0 ≤ K
  left_unit : ell wienerOriginUnit=1
  left_e : ell e=1
  left_norm : ‖ell‖ ≤ 1
  e_norm : ‖e‖≤(3:ℝ)/2
  right_eigen : lanfordReturnDerivative p e=lam • e
  left_eigen : ∀ v, ell (lanfordReturnDerivative p v)=lam*ell v
  stable : ∀ v, ell v=0 → ‖wienerTail (lanfordReturnDerivative p v)‖≤((49:ℝ)/50)*‖wienerTail v‖
  origin : Γ 0=p
  continuousOn : ContinuousOn Γ (Metric.closedBall 0 lanfordPhaseRadius)
  domain : ∀ x, |x| ≤ lanfordPhaseRadius → Γ x∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000)
  quadratic : ∀ x, |x| ≤ lanfordPhaseRadius → ‖Γ x-(p+x • e)‖ ≤ 446250000*x^2
  inverse_size : ∀ x, |x| ≤ lanfordPhaseRadius → |b x|≤(lam-1/100)⁻¹*|x|
  inverse_residual : ∀ x, |x| ≤ lanfordPhaseRadius →
    |x-lam*b x|≤(1:ℝ)/100*|b x|
  inverse_sign : ∀ x, |x| ≤ lanfordPhaseRadius → x≠0 → 0 < x*b x
  inverse_return : ∀ x, |x| ≤ lanfordPhaseRadius → lanfordWeightedReturn (Γ (b x))=Γ x
  phase_scale : ∀ x, |x| ≤ lanfordPhaseRadius → κ (b x)=lam⁻¹*κ x
  phase_quad : ∀ x, |x| ≤ lanfordPhaseRadius → |κ x-x| ≤ K*x^2
  inverse_continuous : ContinuousOn b (Icc (-lanfordPhaseRadius) lanfordPhaseRadius)
  phase_continuous : ContinuousOn κ (Icc (-lanfordPhaseRadius) lanfordPhaseRadius)
  phase_strictMono : StrictMonoOn κ (Icc (-lanfordPhaseRadius) lanfordPhaseRadius)
  chord_quad : ∀ x y, |x|≤lanfordPhaseRadius → |y|≤lanfordPhaseRadius →
    ‖Γ x-Γ y-(x-y) • e‖≤446250000*max |x| |y| *|x-y|

set_option maxHeartbeats 2000000 in
theorem exists_lanford_certified_phase_graph {p : WienerCoeffs}
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hNewton : lanfordWeightedNewton p=p) (hpFix : lanfordWeightedReturn p=p) :
    Nonempty (LanfordCertifiedPhaseGraph p) := by
  let M : ℝ := 150000
  have hM : 0 ≤ M := by norm_num [M]
  have hMod (q : WienerCoeffs) (hq : q∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000)) :
      ‖lanfordReturnDerivative q-lanfordReturnDerivative p‖ ≤ M*‖q-p‖ :=
    lanfordReturnDerivative_variation_le hq hp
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
  have hr : 0 < r := lanford_quantitative_graph_radius_pos hM
  have hDom (z : LanfordStablePoint) (hz : ‖z‖ ≤ r) :
      p+J z∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) :=
    Metric.ball_subset_closedBall (lanford_quantitative_chart_ball hp hNewton hJ
      (hz.trans (min_le_left _ _)))
  have hA : A=L.comp ((lanfordReturnDerivative p).comp J) := by
    apply ContinuousLinearMap.ext
    intro z
    exact (hDiag z).symm
  let V := fun z : LanfordStablePoint =>
    L.comp ((lanfordReturnDerivative (p+J z)-lanfordReturnDerivative p).comp J)
  have hD (z : LanfordStablePoint) (hz : ‖z‖ ≤ r) : HasFDerivAt H (V z) z := by
    have hR := lanfordWeightedReturn_hasFDerivAt (lanfordUnweight_domain_of_weighted_dist (hDom z hz))
    have hh := (L.hasFDerivAt.comp z ((hR.comp z (J.hasFDerivAt.const_add p)).sub_const p)).sub
      (A.hasFDerivAt (x:=z))
    have hf : HasFDerivAt H (L.comp ((lanfordReturnDerivative (p+J z)).comp J)-A) z := hh
    apply hf.congr_fderiv
    rw [hA]
    apply ContinuousLinearMap.ext
    intro w
    simp only [V,ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,map_sub]
  have hVN (z : LanfordStablePoint) (hz : ‖z‖ ≤ r) : ‖V z‖ ≤ 17*M*‖z‖ := by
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
  have hMean (s : ℝ) (hs : s ≤ r) (x y : LanfordStablePoint) (hx : ‖x‖ ≤ s) (hy : ‖y‖ ≤ s) :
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
    have hh : r ≤ 1/(1700*(M+1)) := min_le_right _ _
    have h := (le_div_iff₀ (by positivity : 0 < 1700*(M+1))).mp hh
    nlinarith only [h,hr.le]
  have hHL (x y : LanfordStablePoint) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
      ‖H x-H y‖≤((1:ℝ)/100)*‖x-y‖ :=
    (hMean r le_rfl x y hx hy).trans (mul_le_mul_of_nonneg_right hrM (norm_nonneg _))
  have hQuad (z : LanfordStablePoint) (hz : ‖z‖ ≤ r) : ‖H z‖≤(17*M)*‖z‖^2 := by
    have hh := hMean ‖z‖ hz z 0 le_rfl (by simpa only [norm_zero] using norm_nonneg z)
    rw [hH0,sub_zero,sub_zero] at hh
    exact hh.trans_eq (by ring)
  have hD0 : HasFDerivAt H (0 : LanfordStablePoint→L[ℝ] LanfordStablePoint) 0 := by
    simpa only [V,map_zero,add_zero,sub_self,ContinuousLinearMap.zero_comp,
      ContinuousLinearMap.comp_zero] using hD 0 (by simpa only [norm_zero] using hr.le)
  have hlam : 0 < lam := by linarith only [hLam]
  have hInv : |lam⁻¹|≤(1:ℝ)/2 := by
    rw [abs_of_pos (inv_pos.mpr hlam)]
    exact (inv_anti₀ (by norm_num : (0:ℝ) < 7/2) hLam).trans (by norm_num)
  obtain ⟨ψ,hψ0,hψD,hψL,hψQ,hForward,hOrbit⟩ :=
    exists_differentiable_weighted_backward_graph hr hlam.ne' hInv hB hH0 hHL hD0
  let s := lanfordPhaseRadius
  have hs : 0 < s := half_pos hr
  have hsr : s ≤ r := half_le_self hr.le
  let Γ := fun x : ℝ => p+J (x,ψ x)
  let f := lanfordReturnInStableChart p C
  let g := fun x : ℝ => (f (x,ψ x)).1
  have hGraph (x : ℝ) (hx : |x| ≤ r) : ‖((x,ψ x):LanfordStablePoint)‖ ≤ |x| := by
    obtain ⟨z,hz,_,hn⟩ := hOrbit x hx
    simpa only [hz,pow_zero,one_mul] using hn 0
  have hg (x : ℝ) : g x-lam*x=(H (x,ψ x)).1 := by
    change (f (x,ψ x)).1-lam*x=(f (x,ψ x)-A (x,ψ x)).1
    rfl
  have hg0 : g 0=0 := by simp [g,f,lanfordReturnInStableChart,hψ0,hpFix,
    show (((0:ℝ), (0:WienerCoeffs)) : LanfordStablePoint)=0 from rfl]
  have hgQ (x : ℝ) (hx : |x| ≤ s) : |g x-lam*x|≤(17*M)*x^2 := by
    rw [hg]
    have hP := hGraph x (hx.trans hsr)
    exact ((norm_fst_le (H (x,ψ x))).trans (hQuad _ (hP.trans (hx.trans hsr)))).trans
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hP 2)
        (by positivity)).trans_eq (by rw [sq_abs]))
  have hgD (x y : ℝ) (hx : |x| ≤ s) (hy : |y| ≤ s) : |g x-g y-lam*(x-y)|≤(1:ℝ)/100*|x-y| := by
    have hxB : x∈Metric.closedBall 0 r := by
      simpa only [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] using hx.trans hsr
    have hyB : y∈Metric.closedBall 0 r := by
      simpa only [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] using hy.trans hsr
    have hψ := (lipschitzOnWith_iff_norm_sub_le.mp hψL) hxB hyB
    have hPair : ‖((x,ψ x):LanfordStablePoint)-(y,ψ y)‖ ≤ |x-y| := by
      change ‖(x-y,ψ x-ψ y)‖ ≤ _
      rw [Prod.norm_def,Real.norm_eq_abs]
      exact max_le le_rfl (by simpa only [NNReal.coe_one,one_mul,Real.norm_eq_abs] using hψ)
    rw [show g x-g y-lam*(x-y)=(g x-lam*x)-(g y-lam*y) by ring,hg,hg]
    exact ((norm_fst_le (H (x,ψ x)-H (y,ψ y))).trans
      (hHL _ _ ((hGraph x (hx.trans hsr)).trans (hx.trans hsr))
        ((hGraph y (hy.trans hsr)).trans (hy.trans hsr)))).trans
      (mul_le_mul_of_nonneg_left hPair (by norm_num))
  have hgL : LipschitzOnWith ⟨lam+1/100,by positivity⟩ g (Icc (-s) s) := by
    rw [lipschitzOnWith_iff_norm_sub_le]
    intro x hx y hy
    have hh := abs_add_le (g x-g y-lam*(x-y)) (lam*(x-y))
    rw [sub_add_cancel,abs_mul,abs_of_pos hlam] at hh
    simpa only [Real.norm_eq_abs,NNReal.coe_mk] using
      (hh.trans (add_le_add (hgD x y (abs_le.mpr hx) (abs_le.mpr hy)) le_rfl)).trans_eq (by ring)
  obtain ⟨b,κ,K,hK,hInv⟩ := local_inverse_linearizing_coordinate hs hLam
    (show 0 ≤ 17*M by positivity) hg0 hgL.continuousOn hgD hgQ
  have hRate : 1 < lam-1/100 := by linarith only [hLam]
  have hq0 : 0<(lam-1/100)⁻¹ := inv_pos.mpr (zero_lt_one.trans hRate)
  have hq1 : (lam-1/100)⁻¹ ≤ 1 := ((inv_lt_one₀ (zero_lt_one.trans hRate)).2 hRate).le
  have hCont : ContinuousOn Γ (Metric.closedBall 0 s) := by
    have hψ := hψL.continuousOn.mono
      (show Metric.closedBall (0:ℝ) s ⊆ Metric.closedBall (0:ℝ) r from Metric.closedBall_subset_closedBall hsr)
    exact (continuous_const.add J.continuous).comp_continuousOn (continuous_id.continuousOn.prodMk hψ)
  have hDomΓ (x : ℝ) (hx : |x| ≤ s) :
      Γ x∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) :=
    hDom _ ((hGraph x (hx.trans hsr)).trans (hx.trans hsr))
  have hQΓ (x : ℝ) (hx : |x| ≤ s) : ‖Γ x-(p+x • e)‖ ≤ 446250000*x^2 := by
    have hAx : C.symm (x,0)=x • e := by
      rw [show C=wienerStableChart ell e h0 he from rfl,wienerStableChart_symm_apply,map_zero,add_zero]
    have hE : Γ x-(p+x • e)=J ((0:ℝ),ψ x) := by
      change p+C.symm (x,ψ x)-(p+x • e)=_
      rw [←hAx,add_sub_add_left_eq_sub,←map_sub,Prod.mk_sub_mk,sub_self,sub_zero]
      rfl
    rw [hE]
    refine (J.le_opNorm ((0:ℝ),ψ x)).trans ?_
    rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
    exact (mul_le_mul hJ (hψQ _ (by positivity : 0 ≤ 17*M) hQuad x (hx.trans hsr))
      (norm_nonneg _) (by norm_num)).trans_eq (by dsimp [M]; rw [sq_abs]; ring)
  have hInvPair (y : ℝ) (hy : |y| ≤ s) : f (b y,ψ (b y))=(y,ψ y) := by
    obtain ⟨hgb,hb,_,_,_⟩ := hInv y hy
    have hbS : |b y| ≤ s := (hb.trans (mul_le_of_le_one_left (abs_nonneg y) hq1)).trans hy
    have hyR : |b y| ≤ backwardOrbitRate*r := hbS.trans (by
      change r/2≤backwardOrbitRate*r
      norm_num [backwardOrbitRate]
      linarith only [hr.le])
    have hFsz : ‖f (b y,ψ (b y))‖ ≤ r := by
      let z : LanfordStablePoint := (b y,ψ (b y))
      have hz := hGraph (b y) (hbS.trans hsr)
      have hZr := hz.trans (hbS.trans hsr)
      have hHn : ‖H z‖≤((1:ℝ)/100)*‖z‖ := by
        have hh := hHL z 0 hZr (by simpa using hr.le)
        simpa only [hH0,sub_zero] using hh
      have hAn : ‖A z‖ ≤ lam*‖z‖ := by
        change ‖(lam*z.1,B z.2)‖ ≤ _
        rw [Prod.norm_def,norm_mul,Real.norm_eq_abs lam,abs_of_pos hlam]
        exact max_le (mul_le_mul_of_nonneg_left (norm_fst_le z) hlam.le)
          ((B.le_opNorm _).trans (mul_le_mul (hB.trans (by linarith only [hLam]))
            (norm_snd_le z) (norm_nonneg _) hlam.le))
      have hfEq : f z=A z+H z := by dsimp only [H]; abel
      change ‖f z‖ ≤ _
      rw [hfEq]
      have hh := (norm_add_le (A z) (H z)).trans (add_le_add hAn hHn)
      have hRat : (lam+1/100)*(lam-1/100)⁻¹ ≤ 2 := by
        rw [←div_eq_mul_inv,div_le_iff₀ (zero_lt_one.trans hRate)]
        linarith only [hLam]
      refine hh.trans ?_
      calc
        _ = (lam+1/100)*‖z‖ := by ring
        _ ≤ (lam+1/100)*|b y| := mul_le_mul_of_nonneg_left hz (by positivity)
        _ ≤ (lam+1/100)*((lam-1/100)⁻¹*|y|) := mul_le_mul_of_nonneg_left hb (by positivity)
        _ = ((lam+1/100)*(lam-1/100)⁻¹)*|y| := by ring
        _ ≤ 2*|y| := mul_le_mul_of_nonneg_right hRat (abs_nonneg _)
        _ ≤ r := by change |y| ≤ r/2 at hy; linarith only [hy]
    have hDiagF (z : LanfordStablePoint) : diagonalOrbitMap lam B H z=f z := by
      change A z+(f z-A z)=f z
      abel
    have hfwd := hForward (b y) hyR
    simp only [hDiagF] at hfwd
    exact Prod.ext hgb ((hfwd hFsz).trans (congrArg ψ hgb))
  have hInvR (y : ℝ) (hy : |y| ≤ s) : lanfordWeightedReturn (Γ (b y))=Γ y := by
    have hPair := hInvPair y hy
    have hId := congrArg C.symm hPair
    change C.symm (C (lanfordWeightedReturn (Γ (b y))-p))=C.symm (y,ψ y) at hId
    rw [C.symm_apply_apply] at hId
    change lanfordWeightedReturn (Γ (b y))=p+C.symm (y,ψ y)
    rw [←hId,add_sub_cancel]
  have hStay (x : ℝ) (hx : |x| ≤ s) : |b x|≤|x| :=
    ((hInv x hx).2.1).trans (mul_le_of_le_one_left (abs_nonneg _) hq1)
  have hBInv (x y : ℝ) (hx : |x| ≤ s) (hy : |y| ≤ s) : |b x-b y|≤|x-y| := by
    have hh := hgD (b x) (b y) ((hStay x hx).trans hx) ((hStay y hy).trans hy)
    rw [(hInv x hx).1,(hInv y hy).1] at hh
    have hA := abs_add_le (lam*(b x-b y)-(x-y)) (x-y)
    rw [sub_add_cancel,abs_mul,abs_of_pos hlam,abs_sub_comm (lam*(b x-b y))] at hA
    have hT := hA.trans (add_le_add_left hh _)
    have hP := mul_le_mul_of_nonneg_right hRate.le (abs_nonneg (b x-b y))
    linarith only [hT,hP]
  have hψdiff (x y : ℝ) (hx : |x| ≤ s) (hy : |y| ≤ s) : ‖ψ x-ψ y‖≤|x-y| := by
    have hh := (lipschitzOnWith_iff_norm_sub_le.mp hψL)
      (show x ∈ Metric.closedBall 0 r by simpa only [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] using hx.trans hsr)
      (show y ∈ Metric.closedBall 0 r by simpa only [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] using hy.trans hsr)
    simpa only [NNReal.coe_one,one_mul,Real.norm_eq_abs] using hh
  let H₂ := fun x : ℝ => (H (x,ψ x)).2
  have hH₂ (x y : ℝ) (hx : |x| ≤ s) (hy : |y| ≤ s) :
      ‖H₂ x-H₂ y‖≤(17*M)*max |x| |y| *|x-y| := by
    let R := max |x| |y|
    have hR : R ≤ r := (max_le hx hy).trans hsr
    have hX : ‖((x,ψ x):LanfordStablePoint)‖ ≤ R :=
      (hGraph x (hx.trans hsr)).trans (le_max_left _ _)
    have hY : ‖((y,ψ y):LanfordStablePoint)‖ ≤ R :=
      (hGraph y (hy.trans hsr)).trans (le_max_right _ _)
    have hP : ‖((x,ψ x):LanfordStablePoint)-(y,ψ y)‖≤|x-y| := by
      change ‖(x-y,ψ x-ψ y)‖ ≤ _
      rw [Prod.norm_def,Real.norm_eq_abs]
      exact max_le le_rfl (hψdiff x y hx hy)
    exact ((norm_snd_le (H (x,ψ x)-H (y,ψ y))).trans (hMean R hR _ _ hX hY)).trans
      (mul_le_mul_of_nonneg_left hP (by dsimp only [R]; positivity))
  have hRec (x : ℝ) (hx : |x| ≤ s) : ψ x=B (ψ (b x))+H₂ (b x) := by
    have hQ := congrArg Prod.snd (hInvPair x hx)
    change (f (b x,ψ (b x))).2=ψ x at hQ
    change ψ x=B (ψ (b x))+((f (b x,ψ (b x))).2-B (ψ (b x)))
    rw [hQ]
    abel
  have hChord (x y : ℝ) (hx : |x| ≤ s) (hy : |y| ≤ s) :
      ‖Γ x-Γ y-(x-y) • e‖ ≤ 446250000*max |x| |y| *|x-y| := by
    have hS := backward_graph_chord_bound (ρ:=(49:ℝ)/50) (by norm_num) (by norm_num)
      hB (show 0 ≤ 17*M by positivity) hStay hBInv hψdiff hRec hH₂ hx hy
    have hAx : C.symm (x-y,0)=(x-y) • e := by
      rw [show C=wienerStableChart ell e h0 he from rfl,wienerStableChart_symm_apply,map_zero,add_zero]
    have hJx : Γ x-Γ y-(x-y) • e=J ((0:ℝ),ψ x-ψ y) := by
      change (p+C.symm (x,ψ x))-(p+C.symm (y,ψ y))-(x-y) • e=_
      rw [←hAx,add_sub_add_left_eq_sub,←map_sub,←map_sub,Prod.mk_sub_mk,Prod.mk_sub_mk,sub_self,sub_zero]
      rfl
    rw [hJx]
    refine (J.le_opNorm ((0:ℝ),ψ x-ψ y)).trans ?_
    rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
    exact (mul_le_mul hJ hS (norm_nonneg _) (by norm_num)).trans_eq (by dsimp [M]; ring)
  obtain ⟨hbC,hκC,hκM⟩ := inverse_phase_continuous_strictMono hs hLam hK hgD
    (fun y hy => ⟨(hInv y hy).1,(hInv y hy).2.1⟩)
    (fun y hy => (hInv y hy).2.2.2.2)
  have hInverseResidual (y : ℝ) (hy : |y| ≤ s) : |y-lam*b y|≤(1:ℝ)/100*|b y| := by
    have hm := hgD (b y) 0 ((hStay y hy).trans hy) (by simpa using hs.le)
    rwa [hg0,sub_zero,sub_zero,(hInv y hy).1] at hm
  refine ⟨⟨ell,e,lam,Γ,b,κ,K,hLam,hK,h0,he,hL,hE,hAe,hEll,hTail,?_,hCont,
    hDomΓ,hQΓ,fun y hy => (hInv y hy).2.1,hInverseResidual,?_,hInvR,fun y hy => (hInv y hy).2.2.2.1,?_,hbC,hκC,hκM,hChord⟩⟩
  · simp [Γ,hψ0,show (((0:ℝ),(0:WienerCoeffs)):LanfordStablePoint)=0 from rfl]
  · intro y hy hy0
    have hB := (hInv y hy).2.1
    have hbS : |b y| ≤ s := (hB.trans (mul_le_of_le_one_left (abs_nonneg _) hq1)).trans hy
    have hgb := (hInv y hy).1
    have hm := hgD (b y) 0 hbS (by simpa using hs.le)
    rw [hg0,sub_zero,sub_zero,hgb] at hm
    rcases lt_trichotomy (b y) 0 with hneg | hz | hpos
    · rw [abs_of_neg hneg] at hm
      have hyNeg : y < 0 := by nlinarith only [(abs_le.mp hm).2,mul_pos (neg_pos.mpr hneg) (show 0 < lam-1/100 by linarith only [hRate])]
      exact mul_pos_of_neg_of_neg hyNeg hneg
    · rw [hz,mul_zero,sub_zero,abs_zero,mul_zero] at hm
      exact (hy0 (abs_eq_zero.mp (le_antisymm hm (abs_nonneg _)))).elim
    · rw [abs_of_pos hpos] at hm
      have hyPos : 0 < y := by nlinarith only [(abs_le.mp hm).1,mul_pos hpos (show 0 < lam-1/100 by linarith only [hRate])]
      exact mul_pos hyPos hpos
  · intro y hy
    have h := (hInv y hy).2.2.2.2 0
    simpa only [pow_zero,one_mul,mul_one,iterate_zero_apply,abs_sub_comm] using h

#print axioms lanfordPhaseRadius_eq
#print axioms exists_lanford_certified_phase_graph

end
end FeigenbaumTangency
