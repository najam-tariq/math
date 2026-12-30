import Witness.ExponentialShapeCore
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace FeigenbaumTangency

open Set Filter Function
open scoped Topology
noncomputable section

theorem embedding_peak_over_eps_tendsto_zero {P : ℝ→ℝ} (hP : P 0<0) (pStar : ℝ) :
    Tendsto (fun eps => embedding P pStar eps 0/eps) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (-(P 0)) (neg_pos.mpr hP)).comp
    tendsto_inv_nhdsGT_zero
  have h' := h.const_mul pStar
  convert h' using 1
  · funext eps
    simp only [Function.comp_apply,Real.rpow_one,neg_neg,embedding,div_eq_mul_inv]
    ring
  · rw [mul_zero]

theorem embedding_peak_tendsto_zero {P : ℝ→ℝ} (hP : P 0<0) (pStar : ℝ) :
    Tendsto (fun eps => embedding P pStar eps 0) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have ht : Tendsto (fun eps : ℝ => eps) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left inf_le_left
  have h := (embedding_peak_over_eps_tendsto_zero hP pStar).mul ht
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with eps (he : 0<eps)
  exact div_mul_cancel₀ _ he.ne'

private theorem scaled_secant_limit {P J : ℝ→ℝ} {pStar C m : ℝ}
    (hP : P 0<0) (hp : 0<pStar) (hC : C≠0) (hJ : HasDerivAt J m 0) :
    Tendsto (fun eps => (J (C*embedding P pStar eps 0)-J 0)/(C*embedding P pStar eps 0))
      (𝓝[>] (0:ℝ)) (𝓝 m) := by
  let x (eps : ℝ) := C*embedding P pStar eps 0
  have hx : Tendsto x (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using (embedding_peak_tendsto_zero hP pStar).const_mul C
  have hx' : Tendsto x (𝓝[>] (0:ℝ)) (𝓝[≠] (0:ℝ)) := by
    refine tendsto_inf.mpr ⟨hx,tendsto_principal.mpr ?_⟩
    exact Eventually.of_forall (fun eps => mul_ne_zero hC (embedding_positive P hp eps 0).ne')
  have h := (hasDerivAt_iff_tendsto_slope.mp hJ).comp hx'
  simpa only [Function.comp_apply,x,slope_fun_def_field,sub_zero] using h

/-- The small interval of radius a constant times the physical
peak is exponentially smaller than epsilon itself. The increment
of any differentiable coefficient on that scale is negligible
after dividing by epsilon. -/
theorem scaled_increment_over_eps_tendsto_zero {P A : ℝ→ℝ} {pStar C m : ℝ}
    (hP : P 0<0) (hp : 0<pStar) (hC : C≠0) (hA : HasDerivAt A m 0) :
    Tendsto (fun eps => (A (C*embedding P pStar eps 0)-A 0)/eps)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hh := (scaled_secant_limit hP hp hC hA).mul
    ((embedding_peak_over_eps_tendsto_zero hP pStar).const_mul C)
  rw [mul_zero,mul_zero] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with eps (he : 0<eps)
  field_simp [hC,he.ne',(embedding_positive P hp eps 0).ne']

/-- The slope at a fixed multiple of the physical peak height,
expressed in the old coordinate, has the claimed finite scaled
limit. -/
theorem scaled_exponential_slope_limit {P A J : ℝ→ℝ} {pStar C m mA : ℝ}
    (hP : P 0<0) (hp : 0<pStar) (hC : C≠0)
    (hA0 : A 0= -P 0) (hJ0 : J 0=0)
    (hJ : HasDerivAt J m 0) (hA : HasDerivAt A mA 0) :
    Tendsto (fun eps => (Real.exp (A (C*embedding P pStar eps 0)/eps)/pStar)*
        J (C*embedding P pStar eps 0))
      (𝓝[>] (0:ℝ)) (𝓝 (C*m)) := by
  let x (eps : ℝ) := C*embedding P pStar eps 0
  have h₁ := Real.continuous_exp.continuousAt.tendsto.comp (scaled_increment_over_eps_tendsto_zero hP hp hC hA)
  have h₂ := (scaled_secant_limit hP hp hC hJ).const_mul C
  have h := h₁.mul h₂
  rw [Real.exp_zero,one_mul] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with eps (he : 0<eps)
  change Real.exp ((A (x eps)-A 0)/eps)*(C*((J (x eps)-J 0)/x eps)) =
    Real.exp (A (x eps)/eps)/pStar*J (x eps)
  rw [hA0,hJ0,sub_zero,sub_neg_eq_add,add_div,Real.exp_add]
  unfold x embedding
  field_simp [hp.ne',hC,(Real.exp_pos _).ne']

/-- Actual data for the derivative of the fitted shape, expressed
on the old coordinate. Writing it as a positive exponential
times a single smooth function simplifies the curvature estimate. -/
def exponentialShapeExponent (P F : ℝ→ℝ) (x : ℝ) : ℝ := P (F x)-P x

def exponentialShapeBaseSlope (P F : ℝ→ℝ) (x : ℝ) : ℝ :=
  deriv P (F x)/deriv P x*deriv F x

theorem exponentialShapeBaseSlope_derivAt_zero {P F : ℝ→ℝ}
    (hP : ContDiff ℝ shapeSmoothOrder P) (hF : ContDiff ℝ shapeSmoothOrder F)
    (hP' : ∀ x, 0<deriv P x) (hF0 : deriv F 0=0) :
    HasDerivAt (exponentialShapeBaseSlope P F)
      ((deriv P (F 0)/deriv P 0)*deriv (deriv F) 0) 0 := by
  have hPd : Differentiable ℝ (deriv P) := (contDiff_infty_iff_deriv.mp hP).2.differentiable (by simp)
  have hFd : Differentiable ℝ (deriv F) := (contDiff_infty_iff_deriv.mp hF).2.differentiable (by simp)
  have h : Differentiable ℝ (fun x => deriv P (F x)/deriv P x) :=
    (hPd.comp (hF.differentiable (by simp [shapeSmoothOrder]))).div hPd (fun x => (hP' x).ne')
  have hh := (h 0).hasDerivAt.mul (hFd 0).hasDerivAt
  simpa only [exponentialShapeBaseSlope,hF0,mul_zero,zero_add] using hh

/-- Choose a fixed multiple of the peak scale so both physical
slope fences are outside the small-slope set, for all sufficiently
small positive epsilons. -/
theorem exponentialShapeCore_eventually_slope_fences {P F : ℝ→ℝ} {pStar : ℝ}
    (hP : ContDiff ℝ shapeSmoothOrder P) (hF : ContDiff ℝ shapeSmoothOrder F)
    (hMono : StrictMono P) (hP' : ∀ x, 0<deriv P x) (hp : 0<pStar)
    (hP0 : P 0<0) (hP1 : P 1=0) (hFval : F 0=1)
    (hF0 : deriv F 0=0) (hF2 : deriv (deriv F) 0<0) :
    ∃ C>0, ∀ᶠ eps in 𝓝[>] (0:ℝ),
      let H := embedding P pStar eps
      let g := exponentialShapeCore P F pStar eps
      1<deriv g (H (-C*H 0)) ∧ deriv g (H (C*H 0))< -1 := by
  let A := exponentialShapeExponent P F
  let J := exponentialShapeBaseSlope P F
  let m := (deriv P (F 0)/deriv P 0)*deriv (deriv F) 0
  have hm : m<0 := mul_neg_of_pos_of_neg (div_pos (hP' _) (hP' _)) hF2
  let C := 2/(-m)
  have hC : 0<C := div_pos (by norm_num) (neg_pos.mpr hm)
  have hA0 : A 0= -P 0 := by simp [A,exponentialShapeExponent,hFval,hP1]
  have hJ0 : J 0=0 := by simp [J,exponentialShapeBaseSlope,hF0]
  have hJ : HasDerivAt J m 0 := exponentialShapeBaseSlope_derivAt_zero hP hF hP' hF0
  have hAA : Differentiable ℝ A :=
    ((hP.differentiable (by simp [shapeSmoothOrder])).comp (hF.differentiable (by simp [shapeSmoothOrder]))).sub
      (hP.differentiable (by simp [shapeSmoothOrder]))
  have hlim (a : ℝ) (ha : a≠0) : Tendsto
      (fun eps => Real.exp (A (a*embedding P pStar eps 0)/eps)/pStar*J (a*embedding P pStar eps 0))
      (𝓝[>] (0:ℝ)) (𝓝 (a*m)) :=
    scaled_exponential_slope_limit hP0 hp ha hA0 hJ0 hJ (hAA 0).hasDerivAt
  have hr : C*m= -2 := by dsimp [C]; field_simp [hm.ne]
  have hl : -C*m=2 := by linarith only [hr]
  have hlo := hlim (-C) (neg_ne_zero.mpr hC.ne')
  have hhi := hlim C hC.ne'
  rw [hl] at hlo
  rw [hr] at hhi
  refine ⟨C,hC,?_⟩
  filter_upwards [self_mem_nhdsWithin,
    hlo.eventually (isOpen_Ioi.mem_nhds (by norm_num : (2:ℝ)∈Ioi 1)),
    hhi.eventually (isOpen_Iio.mem_nhds (by norm_num : (-2:ℝ)∈Iio (-1)))]
    with eps (he : 0<eps) heL heR
  dsimp only
  constructor <;> rw [exponentialShapeCore_derivative hMono hP.contDiffAt hP.contDiffAt hF.contDiffAt
    hp he (hP' _)]
  · simpa only [A,J,exponentialShapeExponent,exponentialShapeBaseSlope,shapeAmplification,mul_assoc] using heL
  · simpa only [A,J,exponentialShapeExponent,exponentialShapeBaseSlope,shapeAmplification,mul_assoc] using heR

#print axioms embedding_peak_over_eps_tendsto_zero
#print axioms scaled_increment_over_eps_tendsto_zero
#print axioms scaled_exponential_slope_limit
#print axioms exponentialShapeCore_eventually_slope_fences

end
end FeigenbaumTangency
