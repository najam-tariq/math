import NT.StatisticsAndLearning.LeastAngleRegression.SwitchLimit
import NT.StatisticsAndLearning.LeastAngleRegression.GaussianTailMoment
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration

namespace LastLasso

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology BigOperators InnerProductSpace

noncomputable section

local notation "E" => EuclideanSpace ℝ (Fin 5)
local notation "γ" => stdGaussian E
local notation "asEuclid" => (WithLp.toLp 2 : Five → E)
local notation "coords" => (WithLp.ofLp : E → Five)

/-- The experiment has five independent, variance-one standard coordinates. -/
def gaussianNoise : Measure Five := Measure.pi fun _ : Fin 5 => gaussianReal 0 1

instance : IsProbabilityMeasure gaussianNoise := by unfold gaussianNoise; infer_instance

private theorem noise_map : gaussianNoise.map asEuclid = γ :=
  map_pi_eq_stdGaussian

private theorem noise_map_back : (γ).map coords = gaussianNoise := by
  rw [← noise_map, Measure.map_map (PiLp.continuous_ofLp 2 _).measurable
      (PiLp.continuous_toLp 2 _).measurable]
  change gaussianNoise.map id = gaussianNoise
  exact Measure.map_id

private def project (v : Five) : E →L[ℝ] ℝ := innerSL ℝ (asEuclid v)

private theorem project_apply (v : Five) (z : E) : project v z = dot5 v (coords z) := by
  simp only [project, innerSL_apply_apply, PiLp.inner_apply, dot5]
  exact Finset.sum_congr rfl (fun i _ => show coords z i * v i=v i * coords z i from mul_comm _ _)

private theorem dot5_comm (x y : Five) : dot5 x y = dot5 y x := by
  simp [dot5, mul_comm]

private theorem inner_eq_dot (u v : Five) : ⟪asEuclid u, asEuclid v⟫_ℝ = dot5 u v :=
  project_apply u (asEuclid v)

private theorem project_integral (v : Five) : (∫ z, project v z ∂γ) = 0 :=
  integral_strongDual_stdGaussian (project v)

private theorem project_cov (u v : Five) :
    cov[project u, project v; γ] = dot5 u v := by
  change cov[fun z => ⟪asEuclid u,z⟫_ℝ, fun z => ⟪asEuclid v,z⟫_ℝ; γ] = _
  rw [← covarianceBilin_apply_eq_cov (IsGaussian.memLp_two_id (μ:=γ)) (asEuclid u) (asEuclid v),
      covarianceBilin_stdGaussian]
  exact inner_eq_dot u v

private theorem project_normal_law : (γ).map (project unitNormal) = gaussianReal 0 1 := by
  have hv : Var[project unitNormal; γ] = 1 := by
    rw [← covariance_self, project_cov]
    · simpa [dot5,sqNorm5,pow_two] using unitNormal_sq
    · exact (project unitNormal).continuous.measurable.aemeasurable
  rw [IsGaussian.map_eq_gaussianReal, project_integral, hv, Real.toNNReal_one]

theorem integrable_noise_sq : Integrable sqNorm5 gaussianNoise := by
  rw [← noise_map_back]
  have hm : MemLp (id : E→E) 2 γ := IsGaussian.memLp_two_id
  have hn : Integrable (fun z : E => ‖z‖ ^ (2:ℕ)) γ := hm.integrable_norm_pow (by norm_num)
  rw [integrable_map_measure ((show Continuous sqNorm5 by unfold sqNorm5; fun_prop).measurable.aestronglyMeasurable)
    (PiLp.continuous_ofLp 2 _).measurable.aemeasurable]
  change Integrable (fun z : E => sqNorm5 (coords z)) γ
  convert hn using 1
  funext z
  simp [sqNorm5, EuclideanSpace.norm_sq_eq]

theorem no_switch_ties : ∀ᵐ z ∂gaussianNoise, 1+dot5 unitNormal z≠0 := by
  have h₁ : ∀ᵐ x : ℝ ∂(gaussianReal 0 1), x ≠ -1 := by
    rw [ae_iff]
    have he : {x : ℝ | ¬x ≠ -1} = ({-1} : Set ℝ) := by ext; simp
    rw [he]
    exact (gaussianReal_absolutelyContinuous (μ:=0) (v:=1) (by norm_num)) (measure_singleton _)
  have hm : MeasurableSet {x : ℝ | x ≠ -1} := by
    have he : {x : ℝ | x ≠ -1} = ({-1} : Set ℝ)ᶜ := by ext; simp
    rw [he]
    exact (measurableSet_singleton _).compl
  rw [← project_normal_law] at h₁
  have h₂ : ∀ᵐ z ∂γ, project unitNormal z ≠ -1 :=
    (ae_map_iff (project unitNormal).continuous.measurable.aemeasurable hm).mp h₁
  rw [← noise_map_back, ae_map_iff (PiLp.continuous_ofLp 2 _).measurable.aemeasurable]
  · filter_upwards [h₂] with z hz
    rw [← project_apply]
    intro h
    apply hz
    linarith
  · unfold dot5
    exact (measurableSet_eq_fun (by fun_prop) measurable_const).compl

private theorem project_integrable (u : Five) : Integrable (project u) γ :=
  (project u).integrable_comp IsGaussian.integrable_id

private theorem dot_sub_right (w u v : Five) :
    dot5 w (u-v) = dot5 w u-dot5 w v := by simp [dot5,mul_sub,Finset.sum_sub_distrib]

private theorem dot_sub_left (u v w : Five) :
    dot5 (u-v) w = dot5 u w-dot5 v w := by
  simpa only [dot5_comm w] using dot_sub_right w u v

private theorem dot_smul_left (a : ℝ) (v w : Five) :
    dot5 (a•v) w = a*dot5 v w := by
  simp [dot5, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private theorem dot_normal_self : dot5 unitNormal unitNormal = 1 := by
  simpa [dot5,sqNorm5,pow_two] using unitNormal_sq

private theorem independent_orthogonal (u v : Five) (h : dot5 u v=0) :
    IndepFun (project u) (project v) γ := by
  have hG : HasGaussianLaw (fun z => (project u z, project v z)) γ :=
    IsGaussian.hasGaussianLaw_id.map_of_measurable ((project u).prod (project v))
      ((project u).prod (project v)).continuous.measurable
  apply hG.indepFun_of_covariance_eq_zero
  rw [project_cov, h]

private def halfspace : Set E := {z | (-1:ℝ) < project unitNormal z}

private theorem halfspace_meas : MeasurableSet halfspace :=
  measurableSet_lt measurable_const (project unitNormal).continuous.measurable

private theorem tail_along_normal :
    (∫ z in halfspace, project unitNormal z ∂γ) = gaussianPDFReal 0 1 (-1) := by
  rw [← standardGaussian_tail_first_moment, ← integral_indicator halfspace_meas,
    ← integral_indicator measurableSet_Ioi, ← project_normal_law,
    integral_map (project unitNormal).continuous.measurable.aemeasurable
      ((show Measurable ((Ioi (-1:ℝ)).indicator (fun x => x)) from measurable_id.indicator measurableSet_Ioi).aestronglyMeasurable)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro z
  by_cases h : z ∈ halfspace
  · have h' : project unitNormal z ∈ Ioi (-1:ℝ) := h
    simp [h,h']
  · have h' : project unitNormal z ∉ Ioi (-1:ℝ) := h
    simp [h,h']

private theorem tail_orthogonal (v : Five) (h : dot5 v unitNormal=0) :
    (∫ z in halfspace, project v z ∂γ) = 0 := by
  rw [← integral_indicator halfspace_meas]
  let c : ℝ→ℝ := (Ioi (-1:ℝ)).indicator (fun _ => 1)
  have hc : Measurable c := measurable_const.indicator measurableSet_Ioi
  have hmeas (v : Five) : AEMeasurable (project v) γ :=
    (project v).continuous.measurable.aemeasurable
  calc
    _ = ∫ z, project v z * c (project unitNormal z) ∂γ := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro z
      by_cases hz : z ∈ halfspace
      · have hz' : project unitNormal z ∈ Ioi (-1:ℝ) := hz
        simp [hz,hz',c]
      · have hz' : project unitNormal z ∉ Ioi (-1:ℝ) := hz
        simp [hz,hz',c]
    _ = _ := by
      have := (independent_orthogonal v unitNormal h).integral_comp_mul_comp
        (f:=id) (g:=c) (hmeas v) (hmeas unitNormal) aestronglyMeasurable_id
        hc.aestronglyMeasurable
      simpa [Function.comp_def, project_integral] using this

private theorem tail_projection (v : Five) :
    (∫ z in halfspace, project v z ∂γ) =
      dot5 v unitNormal*gaussianPDFReal 0 1 (-1) := by
  let a := dot5 v unitNormal
  let w := v-a•unitNormal
  have horth : dot5 w unitNormal=0 := by
    simp [w,a,dot_sub_left,dot_smul_left,dot_normal_self]
  have hsplit (z : E) : project v z=project w z+a*project unitNormal z := by
    simp only [project_apply,w,dot_sub_left,dot_smul_left]
    ring
  simp_rw [hsplit]
  rw [integral_add (project_integrable w).integrableOn
    ((project_integrable unitNormal).const_mul a).integrableOn,
    integral_const_mul,tail_orthogonal w horth,zero_add,tail_along_normal]

theorem exact_limit_expectation :
    (∫ z, dot5 (limitFit z) z ∂gaussianNoise) =
      (4/(5*Real.sqrt 10))*gaussianPDFReal 0 1 (-1) := by
  let p := upperSideFit mean0
  let m := lowerSideFit mean0
  rw [← noise_map_back, integral_map (PiLp.continuous_ofLp 2 _).measurable.aemeasurable]
  · have he (z : E) : dot5 (limitFit (coords z)) (coords z) =
        project m z + halfspace.indicator (project (p-m)) z := by
      have hiff : 0<1+dot5 unitNormal (coords z) ↔ z∈halfspace := by
        change 0<1+dot5 unitNormal (coords z) ↔ -1<project unitNormal z
        rw [project_apply]
        constructor <;> intro h <;> linarith
      by_cases h : z∈halfspace
      · simp [limitFit,if_pos (hiff.mpr h),h,project_apply,dot_sub_left,p,m]
      · simp [limitFit,if_neg (fun hp => h (hiff.mp hp)),h,project_apply,m]
    simp_rw [he]
    rw [integral_add (project_integrable m) ((project_integrable (p-m)).indicator halfspace_meas),
      project_integral,zero_add,integral_indicator halfspace_meas,
      tail_projection, dot5_comm (p-m), fit_jump_in_normal]
  · apply Measurable.aestronglyMeasurable
    have hset : MeasurableSet {z : Five | 0<1+dot5 unitNormal z} := by
      unfold dot5
      exact measurableSet_lt measurable_const (by fun_prop)
    have hm : Measurable limitFit := by
      unfold limitFit
      exact measurable_const.ite hset measurable_const
    unfold dot5
    exact Finset.measurable_sum _ (fun j _ =>
      ((measurable_pi_apply j).comp hm).mul (measurable_pi_apply j))

/-- The noise in the published covariance definition produces the exact
positive leading coefficient for any globally measurable fit with the
checked local paths and the Lasso objective growth bound. -/
theorem gaussian_switch_covariance_limit (f : Five→Five) (hf : LocalCompatible f) :
    Tendsto (fun σ : ℝ => ∫ z, dot5 (f (shifted σ z)) z ∂gaussianNoise)
      (𝓝[>] (0:ℝ)) (𝓝 ((4/(5*Real.sqrt 10))*gaussianPDFReal 0 1 (-1))) := by
  rw [← exact_limit_expectation]
  exact switch_covariance_limit gaussianNoise f hf integrable_noise_sq no_switch_ties

private theorem coord_sq_le (y : Five) (j : Fin 5) : y j ^ 2 ≤ sqNorm5 y :=
  Finset.single_le_sum (f:=fun k => y k ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

theorem noise_mean (j : Fin 5) : (∫ z, z j ∂gaussianNoise) = 0 := by
  let v : Five := fun k => if j=k then 1 else 0
  have hm : Measurable (fun z : Five => z j) := measurable_pi_apply j
  rw [← noise_map_back, integral_map (PiLp.continuous_ofLp 2 _).measurable.aemeasurable hm.aestronglyMeasurable]
  have hv (z : E) : coords z j = project v z := by
    rw [project_apply]
    simp [dot5,v,Finset.sum_ite_eq]
  simp_rw [hv]
  exact project_integral _

theorem noise_memLp (j : Fin 5) : MemLp (fun z : Five => z j) 2 gaussianNoise := by
  apply (memLp_two_iff_integrable_sq (measurable_pi_apply j).aestronglyMeasurable).mpr
  apply integrable_noise_sq.mono ((measurable_pi_apply j).pow_const 2).aestronglyMeasurable
  apply Eventually.of_forall
  intro z
  have hz : 0≤sqNorm5 z := Finset.sum_nonneg (fun k _ => sq_nonneg (z k))
  simpa only [Real.norm_eq_abs,abs_of_nonneg hz,abs_of_nonneg (sq_nonneg (z j))] using coord_sq_le z j

theorem selection_memLp (f : Five→Five) (hf : LocalCompatible f) (σ : ℝ)
    (j : Fin 5) : MemLp (fun z : Five => f (shifted σ z) j) 2 gaussianNoise := by
  have hmap : Measurable (shifted σ) := by unfold shifted; fun_prop
  have hm := (measurable_pi_apply j).comp (hf.measurable.comp hmap)
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  let C := 4*(2*sqNorm5 mean0+4*σ^2)
  let D := 16*σ^2
  have hT : Integrable (fun z : Five => C+D*sqNorm5 z) gaussianNoise :=
    (integrable_const _).add (integrable_noise_sq.const_mul _)
  apply hT.mono (hm.pow_const 2).aestronglyMeasurable
  apply Eventually.of_forall
  intro z
  have hb := (coord_sq_le (f (shifted σ z)) j).trans (hf.growth (shifted σ z))
  have hh := sqNorm_add_le mean0 (σ•(unitNormal+z))
  rw [sqNorm_smul] at hh
  have hk := sqNorm_add_le unitNormal z
  rw [unitNormal_sq] at hk
  have hσ := mul_le_mul_of_nonneg_left hk (sq_nonneg σ)
  have hl : f (shifted σ z) j ^ 2 ≤ C+D*sqNorm5 z := by
    change f (shifted σ z) j ^ 2 ≤ 4*(2*sqNorm5 mean0+4*σ^2)+16*σ^2*sqNorm5 z
    change f (shifted σ z) j ^ 2 ≤ 4*sqNorm5 (mean0 + σ • (unitNormal + z)) at hb
    linarith only [hb,hh,hσ]
  change ‖f (shifted σ z) j ^ 2‖ ≤ ‖C+D*sqNorm5 z‖
  simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (f (shifted σ z) j)),
    abs_of_nonneg ((sq_nonneg (f (shifted σ z) j)).trans hl)] using hl

/-- Equation (4.4) in the source, with independent Gaussian errors and
the variance `σ²` in the denominator. -/
def covarianceDegrees (f : Five→Five) (σ : ℝ) : ℝ :=
  (∑ j : Fin 5, cov[fun z => f (shifted σ z) j, fun z => shifted σ z j; gaussianNoise]) / σ^2

theorem covariance_eq_noise_moment (f : Five→Five) (hf : LocalCompatible f)
    {σ : ℝ} (hσ : 0<σ) :
    covarianceDegrees f σ = (∫ z, dot5 (f (shifted σ z)) z ∂gaussianNoise)/σ := by
  have hc (j : Fin 5) :
      cov[fun z => f (shifted σ z) j, fun z => shifted σ z j; gaussianNoise] =
        σ*(∫ z, f (shifted σ z) j * z j ∂gaussianNoise) := by
    have hsignal (z : Five) :
          shifted σ z j = (mean0 j+σ*unitNormal j) + σ*z j := by
      change mean0 j + σ*(unitNormal j+z j) = _
      ring
    simp_rw [hsignal]
    rw [covariance_const_add_right (((noise_memLp j).const_mul σ).integrable (by norm_num))
        (mean0 j+σ*unitNormal j),
      covariance_const_mul_right, covariance_eq_sub (selection_memLp f hf σ j) (noise_memLp j),
      noise_mean, mul_zero, sub_zero]
    rfl
  unfold covarianceDegrees dot5
  simp_rw [hc]
  rw [← Finset.mul_sum, integral_finset_sum]
  · field_simp [hσ.ne']
  · intro j _
    exact (selection_memLp f hf σ j).integrable_mul (noise_memLp j)

private theorem leading_coeff_pos :
    0 < (4/(5*Real.sqrt 10))*gaussianPDFReal 0 1 (-1) :=
  mul_pos (by positivity) (gaussianPDFReal_pos _ _ _ (by norm_num))

/-- The covariance degrees of freedom diverge for a measurable
selection satisfying the checked local formulas and growth condition. -/
theorem gaussian_switch_degrees_diverge (f : Five→Five) (hf : LocalCompatible f) :
    Tendsto (covarianceDegrees f) (𝓝[>] (0:ℝ)) atTop := by
  apply tendsto_atTop.mpr
  intro B
  let a := (4/(5*Real.sqrt 10))*gaussianPDFReal 0 1 (-1)/2
  have ha : 0<a := half_pos leading_coeff_pos
  have hhalf : ∀ᶠ σ : ℝ in 𝓝[>] (0:ℝ), a < ∫ z, dot5 (f (shifted σ z)) z ∂gaussianNoise :=
    (gaussian_switch_covariance_limit f hf).eventually_const_lt (by
      dsimp [a]
      linarith only [leading_coeff_pos])
  have hpos : ∀ᶠ σ : ℝ in 𝓝[>] (0:ℝ), 0<σ := self_mem_nhdsWithin
  have hb : 0 < |B|+1 := by positivity
  have hsmall : ∀ᶠ σ : ℝ in 𝓝[>] (0:ℝ), σ<a/(|B|+1) :=
    (eventually_lt_nhds (div_pos ha hb)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hhalf,hpos,hsmall] with σ hhalf hpos hsmall
  rw [covariance_eq_noise_moment f hf hpos]
  apply ((le_div_iff₀ hpos).2 _)
  have hs := (lt_div_iff₀ hb).1 hsmall
  have hB := mul_le_mul_of_nonneg_right (le_abs_self B) hpos.le
  linarith only [hs,hB,hhalf,hpos]

/-- Every proper linear hyperplane is null for the shifted positive-noise experiment. -/
theorem shifted_dot_ne_zero_ae {w : Five} (hw : w≠0) {σ : ℝ} (hσ : 0<σ) :
    ∀ᵐ z ∂gaussianNoise, dot5 w (shifted σ z) ≠ 0 := by
  have hpos : 0<sqNorm5 w := by
    have hn : ∃ j : Fin 5, w j ≠ 0 := by
      by_contra! hh
      exact hw (funext hh)
    obtain ⟨j,hj⟩ := hn
    exact (sq_pos_of_ne_zero hj).trans_le (coord_sq_le w j)
  have hv : Var[project w; γ] = sqNorm5 w := by
    rw [← covariance_self, project_cov]
    · simp [dot5,sqNorm5,pow_two]
    · exact (project w).continuous.measurable.aemeasurable
  have hm : (γ).map (project w) = gaussianReal 0 (sqNorm5 w).toNNReal := by
    rw [IsGaussian.map_eq_gaussianReal,project_integral,hv]
  let a := -(dot5 w (mean0+σ•unitNormal))/σ
  have ha : ∀ᵐ x : ℝ ∂gaussianReal 0 (sqNorm5 w).toNNReal, x ≠ a := by
    rw [ae_iff]
    have he : {x : ℝ | ¬x ≠ a} = ({a} : Set ℝ) := by ext; simp
    rw [he]
    have hnn : (sqNorm5 w).toNNReal ≠ 0 := ne_of_gt (Real.toNNReal_pos.mpr hpos)
    exact (gaussianReal_absolutelyContinuous (μ:=0) hnn) (measure_singleton _)
  have hs : MeasurableSet {x : ℝ | x≠a} := by
    have he : {x : ℝ | x≠a} = ({a} : Set ℝ)ᶜ := by ext; simp
    rw [he]
    exact (measurableSet_singleton _).compl
  rw [← hm] at ha
  have hz : ∀ᵐ z ∂γ, project w z ≠ a :=
    (ae_map_iff (project w).continuous.measurable.aemeasurable hs).mp ha
  have hadd (x y : Five) : dot5 w (x+y)=dot5 w x+dot5 w y := by
    simp [dot5,mul_add,Finset.sum_add_distrib]
  have hsplit (z : Five) : dot5 w (shifted σ z)=dot5 w (mean0+σ•unitNormal)+σ*dot5 w z := by
    rw [shifted,smul_add,← add_assoc,hadd,dot5_comm w (σ•z),dot_smul_left,dot5_comm z w]
  have hcontinuous : Continuous (fun z : Five => dot5 w (shifted σ z)) := by
    unfold dot5 shifted
    fun_prop
  have hd : MeasurableSet {z : Five | dot5 w (shifted σ z) ≠ 0} :=
    (measurableSet_eq_fun hcontinuous.measurable measurable_const).compl
  rw [← noise_map_back,ae_map_iff (PiLp.continuous_ofLp 2 _).measurable.aemeasurable hd]
  filter_upwards [hz] with z hn
  rw [hsplit]
  intro he
  apply hn
  apply (eq_div_iff hσ.ne').mpr
  rw [project_apply]
  linarith only [he]

#print axioms shifted_dot_ne_zero_ae

#print axioms covariance_eq_noise_moment
#print axioms gaussian_switch_degrees_diverge

#print axioms gaussian_switch_covariance_limit

#print axioms project_normal_law
#print axioms integrable_noise_sq
#print axioms no_switch_ties

end
end LastLasso
