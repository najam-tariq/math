import NT.QuantumInformation.LocalRanks.SpecialUnitaryKernelPolynomial
import Mathlib.MeasureTheory.Measure.Real

open BoundedContinuousFunction Filter Finset Matrix MeasureTheory Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator ContDiff Topology

namespace SeparableVolume
noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
local notation "G" => MatSU J
local notation "BC" => G →ᵇ ℝ
local notation "nuSU" => specialUnitaryHaar J

private instance suUniformHaarOpenPos : Measure.IsOpenPosMeasure nuSU := by
  unfold specialUnitaryHaar
  infer_instance

private def kernelDistance (V : G) := hs (specialUnitaryMatrix V - 1)

private theorem kernelMass_lower {b : ℝ} (hb : 0 < b) (m : ℕ) :
    (nuSU).real {V : G | b < suKernelBase V} * b^m ≤ suKernelMass J m := by
  let O : Set G := {V | b < suKernelBase V}
  have hO : IsOpen O := isOpen_lt continuous_const suKernelBase_continuous
  have hi : Integrable (O.indicator (fun _ => b^m)) nuSU := (integrable_const _).indicator hO.measurableSet
  have hW : Integrable (suKernelWeight (J := J) m) nuSU :=
    (suKernelWeight_continuous m).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫ V : G, O.indicator (fun _ => b^m) V ∂nuSU := by
      rw [integral_indicator hO.measurableSet, setIntegral_const]
      rfl
    _ ≤ _ := integral_mono hi hW fun V => by
      by_cases hV : V ∈ O
      · rw [Set.indicator_of_mem hV]
        exact pow_le_pow_left₀ hb.le (le_of_lt hV) m
      · rw [Set.indicator_of_notMem hV]
        exact suKernelWeight_nonneg m V

private theorem kernelSuperlevel_mass_pos {b : ℝ} (hb : b < 1) :
    0 < (nuSU).real {V : G | b < suKernelBase V} := by
  let O : Set G := {V | b < suKernelBase V}
  have hO : IsOpen O := isOpen_lt continuous_const suKernelBase_continuous
  have hOne : (1 : G) ∈ O := by simpa [O] using hb
  have he := hO.measure_pos nuSU ⟨1,hOne⟩
  exact ENNReal.toReal_pos he.ne' (measure_ne_top _ _)

omit [Nonempty J] in
private theorem hs_symm_sub (U V : G) :
    hs (specialUnitaryMatrix U - specialUnitaryMatrix V) = hs (specialUnitaryMatrix V - specialUnitaryMatrix U) := by
  rw [show specialUnitaryMatrix U - specialUnitaryMatrix V =
    -(specialUnitaryMatrix V - specialUnitaryMatrix U) by abel]
  simp only [hs, Matrix.neg_apply, norm_neg]

omit [Nonempty J] in
private theorem kernelLogLip_error (p : BC) (hp : ∀ U, 0 < p U) {L : ℝ} (hL : 0 ≤ L)
    (hlog : ∀ U V : G, |Real.log (p U) - Real.log (p V)| ≤
      L * hs (specialUnitaryMatrix U - specialUnitaryMatrix V)) (U V : G) :
    |p (U*V) - p U| ≤ ‖p‖ * (Real.exp (L * kernelDistance V) - 1) := by
  have h₁ := suLogLip_le_exp_mul p hp hlog (U*V) U
  have h₂ := suLogLip_le_exp_mul p hp hlog U (U*V)
  have he : hs (specialUnitaryMatrix (U*V) - specialUnitaryMatrix U) = kernelDistance V := by
    have h := (specialUnitary_chordal_biinvariant U V 1).1
    change hs (specialUnitaryMatrix (U*V) - specialUnitaryMatrix (U*1)) =
      hs (specialUnitaryMatrix V - specialUnitaryMatrix (1 : G)) at h
    simpa only [mul_one,specialUnitaryMatrix_one,kernelDistance] using h
  rw [he] at h₁
  rw [hs_symm_sub,he] at h₂
  have hd : 0 ≤ Real.exp (L * kernelDistance V) - 1 := by
    rw [sub_nonneg, ← Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonneg hL (hs_nonneg _))
  have hA := mul_le_mul_of_nonneg_right (p.apply_le_norm U) hd
  have hB := mul_le_mul_of_nonneg_right (p.apply_le_norm (U*V)) hd
  rw [abs_le]
  constructor
  · nlinarith only [h₂,hB]
  · nlinarith only [h₁,hA]

private theorem kernelApprox_error_bound (p : BC) {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 ≤ ε)
    (hsmall : ∀ U V : G, a < suKernelBase V → |p (U*V) - p U| ≤ ε) (m : ℕ) (U : G) :
    |suKernelApprox p m U - p U| ≤ ε + 2*‖p‖*a^m / suKernelMass J m := by
  let w := suKernelWeight (J := J) m
  let f (V : G) := p (U*V) - p U
  let Z := suKernelMass J m
  have hZ : 0 < Z := suKernelMass_pos m
  have hc : Continuous f := (p.continuous.comp (continuous_const.mul continuous_id)).sub continuous_const
  have hw : Continuous w := suKernelWeight_continuous m
  have hIa : Integrable (fun V => |f V| * w V) nuSU :=
    (hc.abs.mul hw).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hIb : Integrable (fun V => ε * w V + 2*‖p‖*a^m) nuSU :=
    ((continuous_const.mul hw).add continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsub : suKernelApprox p m U - p U = (∫ V, f V * w V ∂nuSU) / Z := by
    have hi : Integrable (fun V => p (U*V) * w V) nuSU :=
      ((p.continuous.comp (continuous_const.mul continuous_id)).mul hw).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hj : Integrable (fun V => p U * w V) nuSU :=
      (continuous_const.mul hw).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simp only [f, sub_mul, integral_sub hi hj, integral_const_mul]
    change (∫ V, p (U*V) * w V ∂nuSU) / Z - p U =
      ((∫ V, p (U*V) * w V ∂nuSU) - p U * Z) / Z
    field_simp
  have hs (V : G) : |f V| * w V ≤ ε * w V + 2*‖p‖*a^m := by
    have hn : 0 ≤ w V := suKernelWeight_nonneg m V
    by_cases hV : a < suKernelBase V
    · exact (mul_le_mul_of_nonneg_right (hsmall U V hV) hn).trans (le_add_of_nonneg_right (by positivity))
    · have haV : w V ≤ a^m := pow_le_pow_left₀ (suKernelBase_nonneg V) (le_of_not_gt hV) m
      have hb : |f V| ≤ 2*‖p‖ := by
        have hA := p.norm_coe_le_norm (U*V)
        have hB := p.norm_coe_le_norm U
        change |p (U*V) - p U| ≤ _
        simp only [Real.norm_eq_abs] at hA hB
        have he := abs_sub (p (U*V)) (p U)
        linarith only [hA,hB,he]
      exact (mul_le_mul hb haV hn (by positivity)).trans (le_add_of_nonneg_left (mul_nonneg hε hn))
  have h0 : (∫ V, |f V| * w V ∂nuSU) ≤ ε*Z + 2*‖p‖*a^m := by
    have h := integral_mono hIa hIb hs
    have hW : Integrable (fun V => ε*w V) nuSU :=
      (continuous_const.mul hw).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_add hW (integrable_const _), integral_const_mul] at h
    simpa only [integral_const, probReal_univ, one_smul] using h
  rw [hsub, abs_div, abs_of_pos hZ]
  apply (div_le_iff₀ hZ).mpr
  have hi := abs_integral_le_integral_abs (f := fun V => f V * w V) (μ := nuSU)
  have haeq (V : G) : |f V * w V| = |f V| * w V := by
    rw [abs_mul, abs_of_nonneg (suKernelWeight_nonneg m V)]
  simp_rw [haeq] at hi
  calc
    _ ≤ ε*Z + 2*‖p‖*a^m := hi.trans h0
    _ = _ := by
      change ε*Z + 2*‖p‖*a^m = (ε + 2*‖p‖*a^m / Z) * Z
      rw [add_mul, div_mul_cancel₀ _ hZ.ne']

/-- The normalized powers approach the identity strongly enough to give
uniform convergence of the exact polynomial convolutions. -/
theorem suKernelApprox_uniform (p : BC) (hp : ∀ U, 0 < p U) {L : ℝ} (hL : 0 ≤ L)
    (hlog : ∀ U V : G, |Real.log (p U) - Real.log (p V)| ≤
      L * hs (specialUnitaryMatrix U - specialUnitaryMatrix V)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ U : G, |suKernelApprox p m U - p U| < ε := by
  let r : ℝ := Fintype.card J
  have hr : 0 < r := by
    change 0 < (Fintype.card J : ℝ)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card J)
  let φ (d : ℝ) := ‖p‖ * (Real.exp (L*d) - 1)
  have hφ : Continuous φ := continuous_const.mul
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub continuous_const)
  have hφ₀ : φ 0 = 0 := by simp [φ]
  have hnear : ∀ᶠ x : ℝ in 𝓝 0, φ x < ε/2 := hφ.continuousAt.eventually
    (Iio_mem_nhds (by rw [hφ₀]; positivity))
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhds_iff.mp hnear
  let θ := min (1/2 : ℝ) (δ^2/(4*r))
  have hθ : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ' : θ ≤ 1/2 := min_le_left _ _
  let a : ℝ := 1-θ
  let b : ℝ := (1+a)/2
  have ha : 0 ≤ a := by dsimp [a]; linarith only [hθ']
  have ha' : a < 1 := by dsimp [a]; linarith only [hθ]
  have hb : 0 < b := by dsimp [b]; positivity
  have hb' : b < 1 := by dsimp [b]; linarith only [ha']
  have hab : a < b := by dsimp [b]; linarith only [ha']
  have hsmall (U V : G) (hV : a < suKernelBase V) : |p (U*V) - p U| ≤ ε/2 := by
    rw [suKernelBase_eq_distance] at hV
    change 1-θ < 1-(kernelDistance V)^2/(4*r) at hV
    have hh : (kernelDistance V)^2/(4*r) < δ^2/(4*r) :=
      (show (kernelDistance V)^2/(4*r) < θ by linarith only [hV]).trans_le (min_le_right _ _)
    have hd := (sq_lt_sq₀ (hs_nonneg _) hδ.le).mp ((div_lt_div_iff_of_pos_right (by positivity : 0 < 4*r)).mp hh)
    have hd' : kernelDistance V ∈ Metric.ball (0 : ℝ) δ := by
      rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (show 0 ≤ kernelDistance V from hs_nonneg _)]
    exact (kernelLogLip_error p hp hL hlog U V).trans ((hδ' hd').le)
  let w := (nuSU).real {V : G | b < suKernelBase V}
  have hw : 0 < w := kernelSuperlevel_mass_pos hb'
  have hZ (m : ℕ) : w*b^m ≤ suKernelMass J m := kernelMass_lower hb m
  let D := 2*‖p‖/w
  have hdec := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg ha hb.le) ((div_lt_one hb).mpr hab)).const_mul D
  have hlim : Tendsto (fun m : ℕ => D * (a/b)^m) atTop (𝓝 0) := by simpa only [mul_zero] using hdec
  have hn : ∀ᶠ m : ℕ in atTop, D * (a/b)^m < ε/2 :=
    hlim.eventually (Iio_mem_nhds (by positivity))
  filter_upwards [hn] with m hm U
  have he := kernelApprox_error_bound p ha (by positivity : 0 ≤ ε/2) hsmall m U
  have htail : 2*‖p‖*a^m / suKernelMass J m ≤ D*(a/b)^m := by
    calc
      _ ≤ 2*‖p‖*a^m / (w*b^m) := div_le_div_of_nonneg_left (by positivity) (by positivity) (hZ m)
      _ = (2*‖p‖/w)*(a^m/b^m) := (div_mul_div_comm (2*‖p‖) w (a^m) (b^m)).symm
      _ = _ := congrArg (fun x : ℝ => D*x) (div_pow a b m).symm
  linarith only [he,htail,hm]

/-- Positive polynomial convolution solves the precise remaining
approximation problem on the original Hilbert–Schmidt group. -/
theorem suPositivePolynomialApprox (J : Type*) [Fintype J] [DecidableEq J] [Nonempty J] :
    SUPositivePolynomialApprox J := by
  intro p L hL hp hlog
  refine ⟨id, suKernelCoeffs p, ?_, ?_, ?_⟩
  · apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [suKernelApprox_uniform p hp hL hlog (by linarith : 0 < ε/2)] with m hm
    have hd : dist (suPolynomialRestriction m (suKernelCoeffs p m)) p ≤ ε/2 :=
      (BoundedContinuousFunction.dist_le (by linarith : 0 ≤ ε/2)).mpr fun U => by
        rw [Real.dist_eq,suKernelCoeffs_eval]
        exact (hm U).le
    exact hd.trans_lt (by linarith)
  · intro m U
    change 0 < suPolynomialRestriction m (suKernelCoeffs p m) U
    rw [suKernelCoeffs_eval]
    exact suKernelApprox_pos p hp m U
  · intro m U V
    change |Real.log (suPolynomialRestriction m (suKernelCoeffs p m) U) -
      Real.log (suPolynomialRestriction m (suKernelCoeffs p m) V)| ≤ _
    rw [suKernelCoeffs_eval,suKernelCoeffs_eval]
    exact suKernelApprox_logLip p hp hlog m U V

#print axioms suKernelApprox_uniform
#print axioms suPositivePolynomialApprox

end
end SeparableVolume
