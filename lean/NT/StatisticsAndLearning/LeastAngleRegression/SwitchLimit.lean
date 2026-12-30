import NT.StatisticsAndLearning.LeastAngleRegression.LocalWitness
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

namespace LastLasso

open MeasureTheory Filter Set Finset
open scoped Topology BigOperators

noncomputable section

private theorem sqNorm_nonneg (y : Five) : 0≤sqNorm5 y :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem sqNorm_add_le (y z : Five) :
    sqNorm5 (y+z)≤2*sqNorm5 y+2*sqNorm5 z := by
  unfold sqNorm5
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  simp only [Pi.add_apply]
  apply Finset.sum_le_sum
  intro j _
  nlinarith only [sq_nonneg (y j-z j)]

theorem sqNorm_smul (a : ℝ) (z : Five) :
    sqNorm5 (a•z)=a^2*sqNorm5 z := by
  simp only [sqNorm5,Pi.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum]

private theorem sqNorm_sub_diag (z : Five) : sqNorm5 (z-z)=0 := by
  simp [sqNorm5]

private theorem dot_add (x y z : Five) :
    dot5 x (y+z)=dot5 x y+dot5 x z := by
  simp [dot5,mul_add,Finset.sum_add_distrib]

private theorem dot_smul (x : Five) (a : ℝ) (z : Five) :
    dot5 x (a•z)=a*dot5 x z := by
  simp [dot5,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_left_comm]

private theorem dot_self (x : Five) : dot5 x x=sqNorm5 x := by simp [dot5,sqNorm5,pow_two]

theorem actual_fit_sq_growth {lam : ℝ} {y : Five} {b : Four} (hlam : 0≤lam)
    (h : IsLassoFit design y lam b) :
    sqNorm5 (fit design b)≤4*sqNorm5 y := by
  have hr : sqNorm5 (residual design y b)≤sqNorm5 y :=
    residual_squares_le design y lam b hlam h
  have hh : (fit design b)=y+(-1:ℝ)•(residual design y b) := by
    funext i
    change fit design b i=y i+(-1:ℝ)*(y i-fit design b i)
    ring
  rw [hh]
  have he := sqNorm_add_le y ((-1:ℝ)•(residual design y b))
  rw [sqNorm_smul] at he
  linarith only [he,hr]

private theorem dot_dominator {x z f : Five} (h : sqNorm5 f≤4*sqNorm5 x) :
    |dot5 f z|≤sqNorm5 x+sqNorm5 z := by
  have hc : (dot5 f z)^2≤sqNorm5 f*sqNorm5 z :=
    Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin 5)) f z
  have hu := mul_le_mul_of_nonneg_right h (sqNorm_nonneg z)
  apply abs_le_of_sq_le_sq _ (add_nonneg (sqNorm_nonneg x) (sqNorm_nonneg z))
  nlinarith only [hc,hu,sq_nonneg (sqNorm5 x-sqNorm5 z)]

def shifted (σ : ℝ) (z : Five) : Five := mean0+σ•(unitNormal+z)

private theorem shifted_zero (z : Five) : shifted 0 z=mean0 := by simp [shifted]

theorem shifted_signal (σ : ℝ) (z : Five) :
    dot5 unitNormal (shifted σ z)=σ*(1+dot5 unitNormal z) := by
  rw [shifted,dot_add,dot_smul,dot_add,dot_self,unitNormal_sq,switch_mean0,zero_add]

private theorem shifted_sq_bound {σ : ℝ} (hσ : 0≤σ) (hσ' : σ≤1) (z : Five) :
    sqNorm5 (shifted σ z)≤2*sqNorm5 mean0+4+4*sqNorm5 z := by
  rw [shifted]
  have h := sqNorm_add_le mean0 (σ•(unitNormal+z))
  rw [sqNorm_smul] at h
  have hk := sqNorm_add_le unitNormal z
  rw [unitNormal_sq] at hk
  have hsq : σ^2≤1 := by nlinarith only [hσ,hσ',mul_nonneg hσ (sub_nonneg.mpr hσ')]
  have hp := mul_le_mul_of_nonneg_right hsq (sqNorm_nonneg (unitNormal+z))
  linarith only [h,hk,hp]

private theorem continuous_shifted (z : Five) : Continuous (fun σ => shifted σ z) := by
  unfold shifted
  fun_prop

private theorem continuous_sqNorm5 : Continuous sqNorm5 := by unfold sqNorm5; fun_prop

private theorem lower_continuous : Continuous (lowerSideFit : Five→Five) := by
  have hc (i : Fin 4) : Continuous (fun y : Five => noReturnFit (scores y) i) := by
    fin_cases i <;> simp [noReturnFit, scores, correlation] <;> fun_prop
  apply continuous_pi
  intro j
  unfold lowerSideFit fit
  exact continuous_finset_sum _ (fun i _ => continuous_const.mul (hc i))

private theorem upper_continuous : Continuous (upperSideFit : Five→Five) := by
  have hc (i : Fin 4) : Continuous (fun y : Five => returnFit (scores y) i) := by
    fin_cases i <;> simp [returnFit, scores, correlation, knotE, b4_124, qp] <;> fun_prop
  apply continuous_pi
  intro j
  unfold upperSideFit fit
  exact continuous_finset_sum _ (fun i _ => continuous_const.mul (hc i))

private theorem dot_continuous_left (z : Five) : Continuous (fun y => dot5 y z) := by
  unfold dot5
  fun_prop

structure LocalCompatible (f : Five→Five) : Prop where
  measurable : Measurable f
  growth : ∀ y, sqNorm5 (f y)≤4*sqNorm5 y
  lower : ∀ y, sqNorm5 (y-mean0)<1/10000 → dot5 unitNormal y<0 → f y=lowerSideFit y
  upper : ∀ y, sqNorm5 (y-mean0)<1/10000 → 0<dot5 unitNormal y → f y=upperSideFit y

def limitFit (z : Five) : Five :=
  if 0<1+dot5 unitNormal z then upperSideFit mean0 else lowerSideFit mean0

/-- Dominated convergence for the local switch, conditional only on
measurability and growth of the global selected fit and a second moment
for the noise. This makes the tail argument independent of any path
continuation away from the two computed cones. -/
theorem switch_covariance_limit (ν : Measure Five) [IsFiniteMeasure ν] (f : Five→Five)
    (hf : LocalCompatible f) (hν : Integrable sqNorm5 ν)
    (hplane : ∀ᵐ z ∂ν, 1+dot5 unitNormal z≠0) :
    Tendsto (fun σ : ℝ => ∫ z, dot5 (f (shifted σ z)) z ∂ν)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ z, dot5 (limitFit z) z ∂ν)) := by
  have hpos : ∀ᶠ σ : ℝ in 𝓝[>] (0:ℝ), 0<σ := self_mem_nhdsWithin
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z => (2*sqNorm5 mean0+4)+5*sqNorm5 z) ?_ ?_ ?_ ?_
  · apply Eventually.of_forall
    intro σ
    have hmap : Measurable (shifted σ) := by unfold shifted; fun_prop
    have hsel := hf.measurable.comp hmap
    apply Measurable.aestronglyMeasurable
    unfold dot5
    exact Finset.measurable_sum _ (fun j _ =>
      ((measurable_pi_apply j).comp hsel).mul (measurable_pi_apply j))
  · have hlt : ∀ᶠ σ : ℝ in 𝓝[>] (0:ℝ), σ<1 :=
      (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds
    filter_upwards [hpos,hlt] with σ hσ hσ'
    apply Filter.Eventually.of_forall
    intro z
    rw [Real.norm_eq_abs]
    have hh := dot_dominator (f:=f (shifted σ z)) (z:=z) (hf.growth (shifted σ z))
    have he := shifted_sq_bound hσ.le hσ'.le z
    linarith only [hh,he]
  · exact (integrable_const _).add (hν.const_mul 5)
  · filter_upwards [hplane] with z hz
    have hshift : Tendsto (fun σ => shifted σ z) (𝓝[>] (0:ℝ)) (𝓝 mean0) := by
      have hc : Tendsto (fun σ => shifted σ z) (𝓝 (0:ℝ)) (𝓝 (shifted 0 z)) :=
        (continuous_shifted z).continuousAt
      rw [shifted_zero] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    have ht : Tendsto (fun σ => sqNorm5 (shifted σ z-mean0)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      have hc : Tendsto (fun σ => shifted σ z-mean0) (𝓝[>] (0:ℝ)) (𝓝 (mean0-mean0)) :=
        hshift.sub tendsto_const_nhds
      simpa only [sqNorm_sub_diag, Function.comp_apply] using
        continuous_sqNorm5.continuousAt.tendsto.comp hc
    have hnear := ht.eventually_lt_const (by norm_num : (0:ℝ)<1/10000)
    by_cases hp : 0<1+dot5 unitNormal z
    · have he : ∀ᶠ σ in 𝓝[>] (0:ℝ), f (shifted σ z)=upperSideFit (shifted σ z) := by
        filter_upwards [hpos,hnear] with σ hs hnear'
        apply hf.upper _ hnear'
        rw [shifted_signal]
        exact mul_pos hs hp
      have ht' := (dot_continuous_left z).continuousAt.tendsto.comp
        (upper_continuous.continuousAt.tendsto.comp hshift)
      simpa only [limitFit,if_pos hp,Function.comp_apply] using
        ht'.congr' (he.mono fun σ h => by simp [h])
    · have hn : 1+dot5 unitNormal z<0 := lt_of_le_of_ne (le_of_not_gt hp) hz
      have he : ∀ᶠ σ in 𝓝[>] (0:ℝ), f (shifted σ z)=lowerSideFit (shifted σ z) := by
        filter_upwards [hpos,hnear] with σ hs hnear'
        apply hf.lower _ hnear'
        rw [shifted_signal]
        exact mul_neg_of_pos_of_neg hs hn
      have ht' := (dot_continuous_left z).continuousAt.tendsto.comp
        (lower_continuous.continuousAt.tendsto.comp hshift)
      simpa only [limitFit,if_neg hp,Function.comp_apply] using
        ht'.congr' (he.mono fun σ h => by simp [h])

#print axioms actual_fit_sq_growth
#print axioms switch_covariance_limit

end
end LastLasso
