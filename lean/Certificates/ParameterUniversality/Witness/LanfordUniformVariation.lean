import Witness.LanfordCenterGeometryBound
import Witness.LanfordVariationCalculus
import Witness.LanfordWienerTailColumns

namespace FeigenbaumTangency

open Set Filter Function Polynomial LanfordPolyBox
open scoped Topology NNReal BigOperators Polynomial
noncomputable section

theorem fixedScale {x x₀ : WienerCoeffs} {C D : ℝ} (a : ℝ)
    (h : LanfordVariation x x₀ C D) : LanfordVariation (a • x) (a • x₀) (‖a‖*C) (‖a‖*D) := by
  simpa only [zero_mul,add_zero] using (LanfordVariation.constant a le_rfl).smul h

theorem unweight_norm (p : WienerCoeffs) : ‖lanfordUnweight p‖≤‖p‖ := by
  rw [wiener_norm_tail_eq (lanfordUnweight p),wiener_norm_tail_eq p,lanfordUnweight_zero]
  simp_rw [lanfordUnweight_tail]
  rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤10)]
  linarith only [abs_nonneg (p 0)]

theorem unweight_sub (p q : WienerCoeffs) :
    lanfordUnweight (p-q)=lanfordUnweight p-lanfordUnweight q := by
  apply lp.ext
  funext n
  cases n with
  | zero => simp only [lanfordUnweight_zero,lp.coeFn_sub,Pi.sub_apply]; ring
  | succ n => simp only [lanfordUnweight_tail,lp.coeFn_sub,Pi.sub_apply]

theorem constantAbsBound_of_norm {v : WienerCoeffs} (hv : ‖v‖≤1) :
    |lanfordUnweight v 0|≤(1:ℝ)/10 := by
  have h := (wiener_abs_coeff_le v 0).trans hv
  rw [lanfordUnweight_zero,abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤10)]
  linarith only [h]

theorem comp_reference_bounds {H Z Z₀ : WienerCoeffs} {P : ℚ[X]} {C D R : ℝ}
    (hZ : LanfordVariation Z Z₀ C D) (hDom : C+D≤R) (hR : R<1)
    (hdiff : ‖H-lanfordRatWiener P‖≤(6:ℝ)/10000)
    (hDom₀ : LanfordWienerDomain (lanfordRatWiener P)) :
    LanfordVariation (wienerComp H Z) (wienerComp (lanfordRatWiener P) Z₀)
      ((14:ℝ)/10+C*((532:ℝ)/1000)) ((6:ℝ)/10000+(1/(1-R))*((532:ℝ)/1000)*D) := by
  let H₀ := lanfordRatWiener P
  have hw : ‖Z₀‖≤R := hZ.cn.trans (by linarith only [hDom,hZ.d_nonneg])
  have hx := hZ.actual_norm.trans hDom
  have hR₀ : 0≤R := (norm_nonneg _).trans hw
  have hpos : 0≤1/(1-R) := by positivity [sub_pos.mpr hR]
  have hM0 : 0≤(∑' n, |H₀ (n+1)|) := tsum_nonneg (fun _ => abs_nonneg _)
  have hmt : (∑' n, |H₀ (n+1)|)≤(532:ℝ)/1000 := hDom₀.tail_bound
  have hConst (x : ℝ) : ‖wienerConst x‖=|x| := wienerMonomial_norm _ _
  constructor
  · have hdiff := wienerComp_sub_const_norm H₀ Z₀ (hw.trans hR.le)
    have hA := norm_add_le (wienerComp H₀ Z₀-wienerConst (H₀ 0)) (wienerConst (H₀ 0))
    have hh := mul_le_mul hZ.cn hmt hM0 hZ.c_nonneg
    have ha : 0≤H₀ 0 := by have hl := hDom₀.constant_lower; linarith only [hl]
    rw [sub_add_cancel,hConst,abs_of_nonneg ha] at hA
    linarith only [hA,hdiff,hh,hDom₀.constant_upper]
  · have hh := wienerComp_reference_variation (H:=H) (K:=H₀) hx hw hR
    exact hh.trans (add_le_add hdiff
      (mul_le_mul (mul_le_mul_of_nonneg_left hmt hpos) hZ.dn (norm_nonneg _) (by positivity)))

theorem derivative_reference_bounds {H Z Z₀ : WienerCoeffs} {P : ℚ[X]} {C D R : ℝ}
    (hZ : LanfordVariation Z Z₀ C D) (hDom : C+D≤R) (hR : R<1)
    (hdiff : ‖H-lanfordRatWiener P‖≤(6:ℝ)/10000)
    (hP : ‖lanfordRatWiener P.derivative‖≤(4:ℝ)/5)
    (hPt : (∑' n, |lanfordRatWiener P.derivative (n+1)|)≤(1:ℝ)/2) :
    LanfordVariation (wienerCompInnerDerivative H Z)
      (wienerCompInnerDerivative (lanfordRatWiener P) Z₀) ((4:ℝ)/5)
      ((1/(1-R))*((6:ℝ)/10000)+(1/(1-R))*((1:ℝ)/2)*D) := by
  have hw : ‖Z₀‖≤R := hZ.cn.trans (by linarith only [hDom,hZ.d_nonneg])
  have hx := hZ.actual_norm.trans hDom
  have hpos : 0≤1/(1-R) := by positivity [sub_pos.mpr hR]
  constructor
  · rw [←lanfordRatWiener_derivative_eval]
    exact (wienerComp_norm_le _ _ (hw.trans hR.le)).trans hP
  · have hh := wienerCompInnerDerivative_reference_variation (H:=H) (P:=P) hx hw hR
    exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left hdiff hpos)
      (mul_le_mul (mul_le_mul_of_nonneg_left hPt hpos) hZ.dn (norm_nonneg _) (by positivity)))

theorem direction_comp_bounds {η Z Z₀ : WienerCoeffs} {C D R : ℝ}
    (hη : ‖η‖≤1) (hZ : LanfordVariation Z Z₀ C D) (hDom : C+D≤R) (hR : R<1) :
    LanfordVariation (wienerComp η Z) (wienerComp η Z₀) 1 (D/(1-R)) := by
  have hw : ‖Z₀‖≤R := hZ.cn.trans (by linarith only [hDom,hZ.d_nonneg])
  have hx := hZ.actual_norm.trans hDom
  have hp : 0≤1/(1-R) := by positivity [sub_pos.mpr hR]
  have hTail : (∑' n, |η (n+1)|)≤1 := by
    rw [wiener_norm_tail_eq η] at hη
    linarith only [hη,abs_nonneg (η 0)]
  refine ⟨(wienerComp_norm_le _ _ (hw.trans hR.le)).trans hη,?_⟩
  have h0 := wienerComp_inner_sub_norm_le (H:=η) hx hw hR
  have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hTail hp) hZ.dn (norm_nonneg _) (by positivity)
  exact (h0.trans h1).trans_eq (by ring)

theorem center_deriv_tail : (∑' n, |lanfordRatWiener lanfordCenterHPolynomial.derivative (n+1)|)≤(1:ℝ)/2 := by
  have hd := LanfordPolyBox.lanford_center_derivative_coeff_norm
  rw [wiener_norm_tail_eq] at hd
  have h0 : (3:ℝ)/10 ≤ |lanfordRatWiener lanfordCenterHPolynomial.derivative 0| := by
    rw [lanfordRatWiener_apply,coeff_derivative,lanfordCenterHPolynomial,lanfordListPolynomial_coeff]
    norm_num [lanfordCenterFactoredRat,List.getD]
  linarith only [hd,h0]

end
end FeigenbaumTangency
