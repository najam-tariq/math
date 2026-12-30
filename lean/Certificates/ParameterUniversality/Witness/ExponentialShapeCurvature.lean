import Witness.ExponentialShapeFences

namespace FeigenbaumTangency

open Set Filter Function
open scoped Topology
noncomputable section

/-- On each fixed multiple of the peak scale, the derivative of
the exponential slope has strictly negative sign. All bounds are
uniform over the shrinking interval, not only at its midpoint. -/
theorem scaled_exponential_slope_derivative_neg {P A J : ℝ→ℝ} {pStar C : ℝ}
    (hP : P 0 < 0) (hp : 0 < pStar) (_hC : 0 < C)
    (hA : ContDiff ℝ 1 A) (hJ : ContDiff ℝ 1 J)
    (hJ0 : J 0=0) (hJ' : deriv J 0 < 0) :
    ∀ᶠ eps in 𝓝[>] (0:ℝ), ∀ x, |x| ≤ C*embedding P pStar eps 0 →
      deriv (fun y => Real.exp (A y/eps)/pStar*J y) x < 0 := by
  let κ := -deriv J 0/2
  have hκ : 0 < κ := half_pos (neg_pos.mpr hJ')
  let M := 1+|deriv A 0|+|deriv J 0|
  have hM : 0 < M := by dsimp [M]; positivity
  have hA' := hA.continuous_deriv (by norm_num)
  have hJc := hJ.continuous_deriv (by norm_num)
  let U : Set ℝ := {x | deriv J x < -κ ∧ |deriv A x| < M ∧ |deriv J x| < M}
  have hOpen : IsOpen U := (isOpen_lt hJc continuous_const).inter
    ((isOpen_lt hA'.abs continuous_const).inter (isOpen_lt hJc.abs continuous_const))
  have h0U : (0:ℝ) ∈ U := by
    change deriv J 0 < -κ ∧ |deriv A 0| < M ∧ |deriv J 0| < M
    dsimp only [κ,M]
    exact ⟨by linarith only [hJ'],by linarith only [abs_nonneg (deriv J 0)],
      by linarith only [abs_nonneg (deriv A 0)]⟩
  obtain ⟨d,hd,hBall⟩ := Metric.isOpen_iff.mp hOpen 0 h0U
  let r := d/2
  have hr : 0 < r := half_pos hd
  have hrU (x : ℝ) (hx : |x| ≤ r) : x ∈ U := by
    apply hBall
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    exact hx.trans_lt (half_lt_self hd)
  have hBound (x : ℝ) (hx : |x| ≤ r) : |J x| ≤ M*|x| := by
    have hI : x ∈ Icc (-r) r := abs_le.mp hx
    have h0 : (0:ℝ) ∈ Icc (-r) r := ⟨neg_nonpos.mpr hr.le,hr.le⟩
    have h := (convex_Icc (-r) r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun x (_ : x ∈ Icc (-r) r) => ((hJ.differentiable (by norm_num) x).hasDerivAt).hasFDerivAt.hasFDerivWithinAt)
      (fun x hx => by
        rw [ContinuousLinearMap.norm_toSpanSingleton,Real.norm_eq_abs]
        exact ((hrU _ (abs_le.mpr hx)).2.2).le) h0 hI
    simpa only [Real.norm_eq_abs,hJ0,sub_zero] using h
  have ht : Tendsto (fun eps => C*embedding P pStar eps 0) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using (embedding_peak_tendsto_zero hP pStar).const_mul C
  have ht' : Tendsto (fun eps => (M^2*C)*(embedding P pStar eps 0/eps)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using (embedding_peak_over_eps_tendsto_zero hP pStar).const_mul (M^2*C)
  filter_upwards [self_mem_nhdsWithin,
    ht.eventually (isOpen_Iio.mem_nhds (show (0:ℝ) < r from hr)),
    ht'.eventually (isOpen_Iio.mem_nhds (show (0:ℝ) < κ from hκ))]
    with eps (he : 0 < eps) (hSize : C*embedding P pStar eps 0 < r)
      (hCost : (M^2*C)*(embedding P pStar eps 0/eps) < κ)
  intro x hx
  have hxr : |x| ≤ r := hx.trans hSize.le
  have hJb := hBound x hxr
  have hxU : deriv J x < -κ ∧ |deriv A x| < M ∧ |deriv J x| < M := hrU x hxr
  have hProd : |(deriv A x/eps)*J x| < κ := by
    rw [abs_mul,abs_div,abs_of_pos he]
    calc
      _ ≤ (M/eps)*(M*(C*embedding P pStar eps 0)) :=
        mul_le_mul (div_le_div_of_nonneg_right hxU.2.1.le he.le)
          (hJb.trans (mul_le_mul_of_nonneg_left hx hM.le)) (abs_nonneg _)
          (div_nonneg hM.le he.le)
      _ = M^2*C*(embedding P pStar eps 0/eps) := by ring
      _ < κ := hCost
  have hSum : deriv A x/eps*J x+deriv J x < 0 :=
    by linarith only [(le_abs_self _ : deriv A x/eps*J x ≤ _),hProd,hxU.1]
  have hAt := (((hA.differentiable (by norm_num) x).hasDerivAt.div_const eps).exp.div_const pStar).mul
    (hJ.differentiable (by norm_num) x).hasDerivAt
  have hh : deriv (fun y => Real.exp (A y/eps)/pStar*J y) x =
      (Real.exp (A x/eps)/pStar)*(deriv A x/eps*J x+deriv J x) := by
    exact hAt.deriv.trans (by ring)
  rw [hh]
  exact mul_neg_of_pos_of_neg (div_pos (Real.exp_pos _) hp) hSum

/-- The checked exponential core has both slope fences and strict
physical concavity between them for small epsilon. The interval
can be confined inside any prescribed old-coordinate collar
around the maximum. -/
theorem exponentialShapeCore_eventually_fences_and_curvature {P F : ℝ→ℝ}
    {pStar l r : ℝ} (hP : ContDiff ℝ shapeSmoothOrder P) (hF : ContDiff ℝ shapeSmoothOrder F)
    (hMono : StrictMono P) (hP' : ∀ x, 0 < deriv P x) (hp : 0 < pStar)
    (hP0 : P 0 < 0) (hP1 : P 1=0) (hFval : F 0=1) (hF0 : deriv F 0=0)
    (hF2 : deriv (deriv F) 0 < 0) (hl : l < 0) (hr : 0 < r) :
    ∃ C>0, ∀ᶠ eps in 𝓝[>] (0:ℝ),
      let H := embedding P pStar eps
      let g := exponentialShapeCore P F pStar eps
      l < -C*H 0 ∧ C*H 0 < r ∧
      1 < deriv g (H (-C*H 0)) ∧ deriv g (H (C*H 0)) < -1 ∧
      ∀ y ∈ Icc (H (-C*H 0)) (H (C*H 0)), deriv (deriv g) y < 0 := by
  obtain ⟨C,hC,hFences⟩ := exponentialShapeCore_eventually_slope_fences
    hP hF hMono hP' hp hP0 hP1 hFval hF0 hF2
  let A := exponentialShapeExponent P F
  let J := exponentialShapeBaseSlope P F
  have hP₁ : ContDiff ℝ 1 P := hP.of_le (by simp [shapeSmoothOrder])
  have hF₁ : ContDiff ℝ 1 F := hF.of_le (by simp [shapeSmoothOrder])
  have hA : ContDiff ℝ 1 A := (hP₁.comp hF₁).sub hP₁
  have hPd : ContDiff ℝ 1 (deriv P) := (contDiff_infty_iff_deriv.mp hP).2.of_le (by simp)
  have hFd : ContDiff ℝ 1 (deriv F) := (contDiff_infty_iff_deriv.mp hF).2.of_le (by simp)
  have hJ : ContDiff ℝ 1 J := ((hPd.comp hF₁).div hPd (fun x => (hP' x).ne')).mul hFd
  have hJ0 : J 0=0 := by simp [J,exponentialShapeBaseSlope,hF0]
  have hJ' : deriv J 0 < 0 := by
    rw [(exponentialShapeBaseSlope_derivAt_zero hP hF hP' hF0).deriv]
    exact mul_neg_of_pos_of_neg (div_pos (hP' _) (hP' _)) hF2
  have hNeg := scaled_exponential_slope_derivative_neg hP0 hp hC hA hJ hJ0 hJ'
  have ht : Tendsto (fun eps => C*embedding P pStar eps 0) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using (embedding_peak_tendsto_zero hP0 pStar).const_mul C
  have hr' : 0 < min (-l) r := lt_min (neg_pos.mpr hl) hr
  refine ⟨C,hC,?_⟩
  filter_upwards [self_mem_nhdsWithin,hFences,hNeg,ht.eventually (isOpen_Iio.mem_nhds hr')]
    with eps (he : 0 < eps) hf hneg (hc : C*embedding P pStar eps 0 < min (-l) r)
  dsimp only at hf ⊢
  let H := embedding P pStar eps
  let g := exponentialShapeCore P F pStar eps
  have hH₀ : 0 < H 0 := embedding_positive P hp _ _
  have hκ : -C*H 0 < C*H 0 := by nlinarith only [mul_pos hC hH₀]
  have hL : l < -C*H 0 := by
    have hh := hc.trans_le (min_le_left _ _)
    change C*H 0 < -l at hh
    linarith only [hh]
  refine ⟨hL,hc.trans_le (min_le_right _ _),hf.1,hf.2,fun y hy => ?_⟩
  have hHC : Continuous H := by
    unfold H embedding
    exact continuous_const.mul (Real.continuous_exp.comp (hP.continuous.div_const eps))
  obtain ⟨x,hx,hxy⟩ := (intermediate_value_Icc hκ.le hHC.continuousOn) hy
  have hx' : |x| ≤ C*H 0 := abs_le.mpr ⟨by simpa only [neg_mul] using hx.1,hx.2⟩
  rw [← hxy]
  have hSmooth := exponentialShapeCore_contDiffAt hMono hP.contDiffAt hP.contDiffAt hF.contDiffAt hp he (hP' x)
  have hg : DifferentiableAt ℝ (deriv g) (H x) :=
    (hSmooth.derivWithin (m:=1) (by
      change ((1:ℕ∞):WithTop ℕ∞)+(1:WithTop ℕ∞) ≤ ((⊤:ℕ∞):WithTop ℕ∞)
      exact_mod_cast (le_top : (1+1:ℕ∞) ≤ ⊤))).differentiableAt (by norm_num)
  have hHx : HasDerivAt H (H x*(deriv P x/eps)) x :=
    embedding_hasDerivAt (hP.differentiable (by simp [shapeSmoothOrder]) x)
  have hD := (hg.hasDerivAt.comp x hHx).deriv
  have heq : deriv g ∘ H = fun y => Real.exp (A y/eps)/pStar*J y := by
    funext z
    simpa only [Function.comp_apply,g,H,A,J,exponentialShapeExponent,exponentialShapeBaseSlope,
      shapeAmplification,mul_assoc] using exponentialShapeCore_derivative hMono hP.contDiffAt
      hP.contDiffAt hF.contDiffAt hp he (hP' z)
  rw [heq] at hD
  have hneg' := hneg x hx'
  rw [hD] at hneg'
  by_contra hh
  exact (not_lt_of_ge (mul_nonneg (le_of_not_gt hh)
    (mul_pos (embedding_positive P hp eps x) (div_pos (hP' x) he)).le)) hneg'

#print axioms scaled_exponential_slope_derivative_neg
#print axioms exponentialShapeCore_eventually_fences_and_curvature

end
end FeigenbaumTangency
