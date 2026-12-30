import NT.QuantumInformation.LocalRanks.SpecialUnitaryPolynomialGap

open BoundedContinuousFunction Filter Finset Matrix MeasureTheory Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator ContDiff Topology

namespace SeparableVolume
noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι]
local notation "S" => specialUnitaryAlgebra J
local notation "M" => Matrix J J ℂ
local notation "G" => MatSU J
local notation "B" => G →ᵇ ℝ
local notation "C" => SUPolynomialCoeffs J
local notation "V" => suCenteredSpace J
local notation "nuSU" => specialUnitaryHaar J

private theorem suDerive_neg (X : S) (f : M → ℝ) : suDerive X (-f) = -suDerive X f := by
  funext A
  simp only [suDerive, fderiv_neg, ContinuousLinearMap.neg_apply, Pi.neg_apply]

private theorem suLaplace_neg (E : ι → S) (f : M → ℝ) : suLaplace E (-f) = -suLaplace E f := by
  funext A
  simp only [suLaplace, suDerive_neg, Pi.neg_apply, sum_neg_distrib]

private theorem suPolynomialHeat_eval_eq (E : ι → S) {n : ℕ} (c : C n) (t : ℝ) :
    suPolynomialEval (suPolynomialHeatCoeffs E c t) = suPolynomialHeat E c t := rfl

attribute [local irreducible] suPolynomialHeat

set_option maxHeartbeats 450000 in
/-- The initial upper bound is preserved by the same maximum principle. -/
theorem suPolynomialHeat_preserves_upperBound (E : ι → S) {n : ℕ} (c : C n) {P : ℝ}
    (hinit : ∀ U : G, suPolynomialEval (J := J) (n := n) c (specialUnitaryMatrix (J := J) U) ≤ P) :
    ∀ t : ℝ, 0 ≤ t → ∀ U : G,
      suPolynomialHeat (J := J) (ι := ι) (n := n) E c t (specialUnitaryMatrix (J := J) U) ≤ P := by
  let u := suPolynomialHeat (J := J) (ι := ι) (n := n) E c
  have hc : Continuous (fun p : ℝ × M => (-u p.1) p.2) :=
    (suPolynomialHeat_continuous_joint (J := J) (ι := ι) (n := n) E c).neg
  have hs (s : ℝ) : ContDiff ℝ ∞ (-u s) :=
    (suPolynomialHeat_contDiff (J := J) (ι := ι) (n := n) E c s).neg
  have hd (s : ℝ) (U : G) : HasDerivAt (fun r => (-u r) (specialUnitaryMatrix U))
      (suLaplace E (-u s) (specialUnitaryMatrix U)) s := by
    rw [suLaplace_neg]
    exact (suPolynomialHeat_hasDerivAt (J := J) (ι := ι) (n := n) E c s (specialUnitaryMatrix U)).neg
  have h0 (U : G) : -P ≤ (-u 0) (specialUnitaryMatrix U) := by
    simpa only [Pi.neg_apply, u, suPolynomialHeat_zero] using neg_le_neg (hinit U)
  intro s hs' U
  exact le_of_neg_le_neg (suHeat_preserves_lowerBound (J := J) (ι := ι) E
    (u := fun s => -u s) hc hs hd h0 s hs' U)

/-- Center the actual polynomial heat solution as a bounded continuous observable. -/
def suHeatCentered (E : ι → S) {n : ℕ} (c : C n) (t : ℝ) : V n :=
  (suPolynomialCentered (J := J) n).rangeRestrict (suPolynomialHeatCoeffs (J := J) (ι := ι) E c t)

set_option maxHeartbeats 450000 in
theorem suHeatCentered_apply (E : ι → S) {n : ℕ} (c : C n) (t : ℝ) (U : G) :
    ((suHeatCentered (J := J) (ι := ι) E c t : V n) : B) U =
      suPolynomialHeat (J := J) (ι := ι) (n := n) E c t (specialUnitaryMatrix (J := J) U) -
        suMean (suPolynomialRestriction (J := J) n c) := by
  change suPolynomialCentered (J := J) n (suPolynomialHeatCoeffs (J := J) (ι := ι) E c t) U = _
  rw [suPolynomialCentered_apply]
  simp only [suPolynomialHeat_eval_eq, suMean_apply, suPolynomialRestriction_apply]
  change suPolynomialHeat (J := J) (ι := ι) (n := n) E c t (specialUnitaryMatrix (J := J) U) -
    (∫ W : G, suPolynomialHeat (J := J) (ι := ι) (n := n) E c t (specialUnitaryMatrix (J := J) W) ∂nuSU) = _
  rw [suPolynomialHeat_mass]

set_option maxHeartbeats 400000 in
private theorem suHeatCentered_energy_le_fisher (E : ι → S) {n : ℕ} (c : C n) {t P : ℝ}
    (hp : ∀ U : G, 0 < suPolynomialHeat (J := J) (ι := ι) (n := n) E c t (specialUnitaryMatrix (J := J) U))
    (hP : ∀ U : G, suPolynomialHeat (J := J) (ι := ι) (n := n) E c t (specialUnitaryMatrix (J := J) U) ≤ P) :
    suCenteredEnergy (J := J) (ι := ι) E n (suHeatCentered (J := J) (ι := ι) E c t) ≤
      P * suFisher (J := J) (ι := ι) E (suPolynomialHeat (J := J) (ι := ι) (n := n) E c t) := by
  let u := suPolynomialHeat (J := J) (ι := ι) (n := n) E c t
  let F (U : G) := u (specialUnitaryMatrix U)
  let A (U : G) := suEnergy E u u (specialUnitaryMatrix U)
  have hf := suPolynomialHeat_contDiff (J := J) (ι := ι) (n := n) E c t
  have hF : Continuous F := hf.continuous.comp specialUnitaryMatrix_continuous
  have hA : Continuous A := continuous_finset_sum _ fun i _ => by
    have h := (suDerive_contDiff (E i) hf).continuous.comp (specialUnitaryMatrix_continuous (J := J))
    exact h.mul h
  have hB : Continuous (fun U => A U / F U) := hA.div hF (fun U => (hp U).ne')
  have hEq := suCenteredEnergy_eq_integral (J := J) (ι := ι) E (suHeatCentered (J := J) (ι := ι) E c t)
    (suPolynomialHeatCoeffs (J := J) (ι := ι) E c t) rfl
  rw [suPolynomialHeat_eval_eq] at hEq
  change _ = ∫ U : G, A U ∂nuSU at hEq
  change _ ≤ P * ∫ U : G, A U / F U ∂nuSU
  rw [hEq, ← integral_const_mul]
  have hi₁ : Integrable A nuSU := hA.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi₂ : Integrable (fun U => P * (A U / F U)) nuSU :=
    (continuous_const.mul hB).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply integral_mono hi₁ hi₂
  intro U
  have hFpos : 0 < F U := hp U
  have hAn : 0 ≤ A U := by
    change 0 ≤ ∑ i, suDerive (E i) u (specialUnitaryMatrix U) * suDerive (E i) u (specialUnitaryMatrix U)
    exact sum_nonneg fun _ _ => mul_self_nonneg _
  calc
    A U = F U * (A U / F U) := by field_simp [hFpos.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right (hP U) (div_nonneg hAn hFpos.le)

omit [DecidableEq J] in
private theorem suRank_exp_tendsto_zero [Nonempty J] :
    Tendsto (fun t : ℝ => Real.exp (-(Fintype.card J : ℝ)*t)) atTop (𝓝 0) := by
  have hr : 0 < (Fintype.card J : ℝ) := by exact_mod_cast Fintype.card_pos
  exact Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hr)).mpr tendsto_id)

set_option maxHeartbeats 650000 in
/-- Convergence to the Haar mean in supremum norm, measured on the original
special-unitary group, for the actual positive polynomial heat solution. -/
theorem suPolynomialHeat_centered_tendsto_zero [Nonempty J] (b : Module.Basis ι ℝ S) (hb : SUFrameIsOrthonormal b)
    {n : ℕ} (c : C n)
    (hp : ∀ U : G, 0 < suPolynomialEval (J := J) (n := n) c (specialUnitaryMatrix (J := J) U)) :
    Tendsto (fun t : ℝ => suHeatCentered (J := J) (ι := ι) b c t) atTop (𝓝 0) := by
  let z (t : ℝ) := suHeatCentered (J := J) (ι := ι) b c t
  let P := ‖suPolynomialRestriction (J := J) n c‖
  let I := suFisher (J := J) (ι := ι) b (suPolynomialEval (J := J) (n := n) c)
  have hP0 : 0 ≤ P := norm_nonneg _
  have hP (t : ℝ) (ht : 0 ≤ t) : ∀ U : G,
      suPolynomialHeat (J := J) (ι := ι) (n := n) b c t (specialUnitaryMatrix U) ≤ P := by
    apply suPolynomialHeat_preserves_upperBound (J := J) (ι := ι) (n := n) b c _ t ht
    exact fun U => (suPolynomialRestriction (J := J) n c).apply_le_norm U
  obtain ⟨m,hm,hm'⟩ := suPolynomialHeat_pos (J := J) (ι := ι) (n := n) b c hp
  obtain ⟨K,hK,hK'⟩ := suCentered_sup_sq_le_energy (J := J) (ι := ι) b n
  have hn (t : ℝ) (ht : 0 ≤ t) : ‖z t‖^2 ≤ (K*P*I) * Real.exp (-(Fintype.card J : ℝ)*t) := by
    have hq := suHeatCentered_energy_le_fisher (J := J) (ι := ι) (n := n) b c (t := t)
      (fun U => hm.trans_le (hm' t ht U)) (hP t ht)
    have hi := suPolynomialHeat_fisher_decay (J := J) (ι := ι) (n := n) b hb c ht hp
    calc
      _ ≤ K * suCenteredEnergy b n (z t) := hK' _
      _ ≤ K * (P * suFisher b (suPolynomialHeat (J := J) (ι := ι) (n := n) b c t)) :=
        mul_le_mul_of_nonneg_left hq hK
      _ ≤ K * (P * (Real.exp (-(Fintype.card J : ℝ)*t) * I)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi hP0) hK
      _ = _ := by ring
  have hlim := (suRank_exp_tendsto_zero (J := J)).const_mul (K*P*I)
  have hs : Tendsto (fun t => ‖z t‖^2) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) ((eventually_ge_atTop (0 : ℝ)).mono hn)
      (by simpa only [mul_zero] using hlim)
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hε₂ : 0 < ε^2 := pow_pos hε _
  filter_upwards [hs.eventually (Iio_mem_nhds hε₂)] with t ht
  change dist ((z t : V n) : B) (0 : B) < ε
  rw [dist_zero_right]
  by_contra! hbad
  exact (not_lt_of_ge (pow_le_pow_left₀ hε.le hbad 2)) ht

set_option maxHeartbeats 850000 in
/-- The entropy of the positive polynomial heat flow tends to zero.  This
uses uniform convergence and continuity of `x log x` at the positive Haar mean. -/
theorem suPolynomialHeat_entropy_tendsto_zero [Nonempty J]
    (b : Module.Basis ι ℝ S) (hb : SUFrameIsOrthonormal b) {n : ℕ} (c : C n)
    (hp : ∀ U : G, 0 < suPolynomialEval (J := J) (n := n) c (specialUnitaryMatrix (J := J) U)) :
    Tendsto (fun t : ℝ => testEntropy nuSU
      (suPolynomialHeat (J := J) (ι := ι) (n := n) b c t ∘ specialUnitaryMatrix (J := J))) atTop (𝓝 0) := by
  let g := suPolynomialRestriction (J := J) n c
  let m := suMean g
  let u (t : ℝ) (U : G) := suPolynomialHeat (J := J) (ι := ι) (n := n) b c t (specialUnitaryMatrix (J := J) U)
  let z (t : ℝ) := suHeatCentered (J := J) (ι := ι) b c t
  have hm : 0 < m := by
    change 0 < ∫ U, g U ∂nuSU
    have hpos (U : G) : 0 < g U := hp U
    have hs : Function.support (g : G → ℝ) = univ := Set.eq_univ_of_forall fun U => (hpos U).ne'
    rw [integral_pos_iff_support_of_nonneg (fun U => (hpos U).le) (g.integrable nuSU), hs, measure_univ]
    exact zero_lt_one
  have hz : Tendsto (fun t : ℝ => ‖z t‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp (suPolynomialHeat_centered_tendsto_zero (J := J) (ι := ι) b hb c hp)
  obtain ⟨m₀,hm₀,hpos⟩ := suPolynomialHeat_pos (J := J) (ι := ι) (n := n) b c hp
  let φ (x : ℝ) := x * Real.log x
  have hφ : ContinuousAt φ m := continuousAt_id.mul (Real.continuousAt_log hm.ne')
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨δ,hδ,hδ'⟩ := Metric.continuousAt_iff.mp hφ (ε/2) (by positivity)
  have hsmall : ∀ᶠ t : ℝ in atTop, ‖z t‖ < δ := hz.eventually (Iio_mem_nhds hδ)
  filter_upwards [eventually_ge_atTop (0 : ℝ), hsmall] with t ht hnear
  have ht_bound (U : G) : dist (u t U) m < δ := by
    have he := suHeatCentered_apply (J := J) (ι := ι) b c t U
    rw [Real.dist_eq]
    change |u t U - m| < δ
    rw [← show ((z t : V n) : B) U = u t U - m from he]
    exact ((BoundedContinuousFunction.norm_coe_le_norm ((z t : V n) : B) U)).trans_lt hnear
  have hA : Continuous (u t) :=
    (suPolynomialHeat_contDiff (J := J) (ι := ι) (n := n) b c t).continuous.comp specialUnitaryMatrix_continuous
  have hφu : Continuous (fun U => φ (u t U)) := hA.mul (hA.log (fun U => (hm₀.trans_le (hpos t ht U)).ne'))
  have hI : Integrable (fun U => φ (u t U)) nuSU :=
    hφu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hMass : (∫ U, u t U ∂nuSU) = m := suPolynomialHeat_mass (J := J) (ι := ι) (n := n) b c t
  have hConst : (∫ _ : G, φ m ∂nuSU) = φ m := by simp
  have hEnt : testEntropy nuSU (u t) = ∫ U, (φ (u t U) - φ m) ∂nuSU := by
    unfold testEntropy
    rw [hMass, integral_sub hI (integrable_const _), hConst, show Real.log m * m = φ m from mul_comm _ _]
  change dist (testEntropy nuSU (u t)) 0 < ε
  rw [Real.dist_eq, sub_zero, hEnt]
  calc
    _ ≤ ∫ U, |φ (u t U) - φ m| ∂nuSU := abs_integral_le_integral_abs
    _ ≤ ∫ _ : G, ε/2 ∂nuSU := by
      have hi := (hI.sub (integrable_const (φ m))).abs
      apply integral_mono hi (integrable_const _)
      intro U
      have h := hδ' (ht_bound U)
      rw [Real.dist_eq] at h
      exact h.le
    _ < ε := by simp; linarith

set_option maxHeartbeats 850000 in
/-- The log-Sobolev inequality of the actual Haar law for every positive
polynomial density, with the exact `1/card J` Fisher coefficient. -/
theorem suPolynomial_logSobolev [Nonempty J]
    (b : Module.Basis ι ℝ S) (hb : SUFrameIsOrthonormal b) {n : ℕ} (c : C n)
    (hp : ∀ U : G, 0 < suPolynomialEval (J := J) (n := n) c (specialUnitaryMatrix (J := J) U)) :
    testEntropy nuSU (suPolynomialEval (J := J) (n := n) c ∘ specialUnitaryMatrix (J := J)) ≤
      suFisher (J := J) (ι := ι) b (suPolynomialEval (J := J) (n := n) c) / (Fintype.card J : ℝ) := by
  let H₀ := testEntropy nuSU (suPolynomialEval (J := J) (n := n) c ∘ specialUnitaryMatrix (J := J))
  let H (t : ℝ) := testEntropy nuSU
    (suPolynomialHeat (J := J) (ι := ι) (n := n) b c t ∘ specialUnitaryMatrix (J := J))
  let I := suFisher (J := J) (ι := ι) b (suPolynomialEval (J := J) (n := n) c) / (Fintype.card J : ℝ)
  have hH := suPolynomialHeat_entropy_tendsto_zero (J := J) (ι := ι) b hb c hp
  have hl : Tendsto (fun t : ℝ => H₀ - H t) atTop (𝓝 H₀) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := H₀)).sub hH
  have hr : Tendsto (fun t : ℝ => I * (1 - Real.exp (-(Fintype.card J : ℝ)*t))) atTop (𝓝 I) := by
    simpa only [sub_zero, mul_one] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (suRank_exp_tendsto_zero (J := J))).const_mul I
  exact le_of_tendsto_of_tendsto hl hr ((eventually_ge_atTop (0 : ℝ)).mono fun t ht =>
    suPolynomialHeat_entropy_drop_le (J := J) (ι := ι) (n := n) b hb c ht hp)

#print axioms suPolynomialHeat_preserves_upperBound
#print axioms suPolynomialHeat_centered_tendsto_zero
#print axioms suPolynomialHeat_entropy_tendsto_zero
#print axioms suPolynomial_logSobolev

end
end SeparableVolume
