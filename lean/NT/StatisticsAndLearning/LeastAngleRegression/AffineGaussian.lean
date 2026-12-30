import NT.StatisticsAndLearning.LeastAngleRegression.GaussianSwitch

namespace LastLasso

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology BigOperators InnerProductSpace

noncomputable section

local notation "E" => EuclideanSpace ℝ (Fin 5)
local notation "γ" => stdGaussian E
local notation "coords" => (WithLp.ofLp : E→Five)

private theorem noise_as_euclid : gaussianNoise.map (WithLp.toLp 2 : Five→E)=γ :=
  map_pi_eq_stdGaussian

private theorem noise_from_euclid : (γ).map coords=gaussianNoise := by
  rw [← noise_as_euclid, Measure.map_map (PiLp.continuous_ofLp 2 _).measurable
    (PiLp.continuous_toLp 2 _).measurable]
  exact Measure.map_id

private def projection (w : Five) : E→L[ℝ] ℝ := innerSL ℝ (WithLp.toLp 2 w)

private theorem projection_dot (w : Five) (z : E) :
    projection w z=dot5 w (coords z) := by
  simp only [projection,innerSL_apply_apply,PiLp.inner_apply,dot5]
  exact Finset.sum_congr rfl (fun i _ => show coords z i*w i=w i*coords z i from mul_comm _ _)

private theorem projected_gaussian (w : Five) :
    (γ).map (projection w)=gaussianReal 0 (sqNorm5 w).toNNReal := by
  have hv : Var[projection w; γ]=sqNorm5 w := by
    rw [← covariance_self (projection w).continuous.measurable.aemeasurable]
    change cov[fun u => ⟪(WithLp.toLp 2 w : E),u⟫_ℝ,
      fun u => ⟪(WithLp.toLp 2 w : E),u⟫_ℝ; γ] = _
    rw [← covarianceBilin_apply_eq_cov (IsGaussian.memLp_two_id (μ:=γ)),
      covarianceBilin_stdGaussian]
    change projection w (WithLp.toLp 2 w)=_
    rw [projection_dot]
    simp [dot5,sqNorm5,pow_two]
  rw [IsGaussian.map_eq_gaussianReal,integral_strongDual_stdGaussian,hv]

/-- For every mean, each proper hyperplane has probability zero under
the independent equal-variance Gaussian response. -/
theorem affine_gaussian_dot_ae {w : Five} (hw : w≠0) (μ : Five)
    {σ : ℝ} (hσ : 0<σ) (c : ℝ) :
    ∀ᵐ z ∂gaussianNoise, dot5 w (μ+σ•z)≠c := by
  have hpos : 0<sqNorm5 w := by
    have hn : ∃ j : Fin 5, w j≠0 := by
      by_contra! hh
      exact hw (funext hh)
    obtain ⟨j,hj⟩ := hn
    exact (sq_pos_of_ne_zero hj).trans_le
      (Finset.single_le_sum (f:=fun k => w k^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
  let a := (c-dot5 w μ)/σ
  have ha : ∀ᵐ x : ℝ ∂gaussianReal 0 (sqNorm5 w).toNNReal, x≠a := by
    rw [ae_iff]
    have he : {x : ℝ | ¬x≠a} = ({a}:Set ℝ) := by ext; simp
    rw [he]
    exact (gaussianReal_absolutelyContinuous (μ:=0) (ne_of_gt (Real.toNNReal_pos.mpr hpos)))
      (measure_singleton _)
  have hm : MeasurableSet {x : ℝ | x≠a} := by
    have he : {x : ℝ | x≠a} = ({a}:Set ℝ)ᶜ := by ext; simp
    rw [he]
    exact (measurableSet_singleton _).compl
  rw [← projected_gaussian] at ha
  have hc : ∀ᵐ z ∂γ, projection w z≠a :=
    (ae_map_iff (projection w).continuous.measurable.aemeasurable hm).mp ha
  have hd : Continuous (fun z : Five => dot5 w (μ+σ•z)) := by unfold dot5; fun_prop
  have hd' : MeasurableSet {z : Five | dot5 w (μ+σ•z)≠c} :=
    (measurableSet_eq_fun hd.measurable measurable_const).compl
  rw [← noise_from_euclid,ae_map_iff (PiLp.continuous_ofLp 2 _).measurable.aemeasurable hd']
  filter_upwards [hc] with z hz
  have he : dot5 w (μ+σ•coords z)=dot5 w μ+σ*dot5 w (coords z) := by
    simp only [dot5,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [he]
  intro h
  apply hz
  apply (eq_div_iff hσ.ne').mpr
  rw [projection_dot]
  linarith only [h]

theorem affine_gaussian_linear_ae {L : Five→ₗ[ℝ] ℝ} (hL : L≠0) (μ : Five)
    {σ : ℝ} (hσ : 0<σ) (c : ℝ) :
    ∀ᵐ z ∂gaussianNoise, L (μ+σ•z)≠c := by
  let w : Five := fun j => L (Pi.single j 1)
  have hdot (y : Five) : L y=dot5 w y := by
    have he : (∑ j : Fin 5, y j • (Pi.single j 1 : Five))=y := by
      funext i
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [Pi.single_eq_of_ne hji.symm]
      · simp
    conv_lhs => rw [← he]
    simp only [map_sum,map_smul,smul_eq_mul,dot5,w]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  have hw : w≠0 := by
    intro hz
    apply hL
    apply LinearMap.ext
    intro y
    simp [hdot y,hz,dot5]
  simp_rw [hdot]
  exact affine_gaussian_dot_ae hw μ hσ c

#print axioms affine_gaussian_linear_ae

end
end LastLasso
