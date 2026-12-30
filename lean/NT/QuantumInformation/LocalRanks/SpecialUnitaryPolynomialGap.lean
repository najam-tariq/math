import NT.QuantumInformation.LocalRanks.SpecialUnitaryPolynomialRange
import NT.QuantumInformation.LocalRanks.SpecialUnitaryExponentialOnto

open BoundedContinuousFunction Filter Finset Matrix MeasureTheory Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator ContDiff Topology

namespace SeparableVolume
noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι]
local notation "S" => specialUnitaryAlgebra J
local notation "G" => MatSU J
local notation "B" => G →ᵇ ℝ
local notation "V" => suCenteredSpace J
local notation "nuSU" => specialUnitaryHaar J

private instance suHaar_openPos : Measure.IsOpenPosMeasure nuSU := by
  unfold specialUnitaryHaar
  infer_instance

/-- No nonconstant centered polynomial lies in the zero-energy kernel.
Full support gives zero derivative everywhere, and the actual exponential
curves from identity reach every point of the measured group. -/
theorem suCenteredEnergy_eq_zero_iff [Nonempty J] (b : Module.Basis ι ℝ S) {n : ℕ} (z : V n) :
    suCenteredEnergy b n z = 0 ↔ z = 0 := by
  constructor
  · intro hz
    let q : B := ∑ i, (suCenteredDirection (b i) n z)^2
    have hqeval (U : G) : q U = ∑ i, (suCenteredDirection (b i) n z U)^2 := by
      simp only [q, BoundedContinuousFunction.sum_apply, BoundedContinuousFunction.pow_apply]
    have hqn (U : G) : 0 ≤ q U := by rw [hqeval]; exact sum_nonneg fun _ _ => sq_nonneg _
    have hqint : (∫ U : G, q U ∂nuSU) = 0 := hz
    have hqzero (U : G) : q U = 0 := by
      by_contra hne
      have hp := integral_pos_of_integrable_nonneg_nonzero q.continuous (q.integrable nuSU) hqn hne
      rw [hqint] at hp
      exact (lt_irrefl 0) hp
    have hD (i : ι) (U : G) : suCenteredDirection (b i) n z U = 0 := by
      have he := hqzero U
      rw [hqeval] at he
      exact eq_zero_of_pow_eq_zero
        ((sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (suCenteredDirection (b j) n z U))).mp he i (mem_univ i))
    let c := suCenteredLift n z
    have hc : (z : B) = suPolynomialCentered n c := (suCentered_lift_restrict z).symm
    have hall (X : S) (U : G) : suCenteredDirection X n z U = 0 := by
      rw [suCenteredDirection_eq_of_restrict X z c hc U, suDerive_basis b X]
      have he (i : ι) : suDerive (b i) (suPolynomialEval c) (specialUnitaryMatrix U) = 0 :=
        (suCenteredDirection_eq_of_restrict (b i) z c hc U).symm.trans (hD i U)
      simp [he]
    have hconst (U : G) : (z : B) U = (z : B) 1 := by
      obtain ⟨X,hX⟩ := specialUnitaryExp_surjective U
      let f (s : ℝ) := (z : B) (1 * specialUnitaryExp X s)
      have hf (s : ℝ) : HasDerivAt f 0 s := by
        have h := (suCenteredDirection_hasSUDeriv X z).at_time 1 s
        rw [hall] at h
        exact h
      simpa only [f, one_mul, hX, specialUnitaryExp_zero] using
        is_const_of_deriv_eq_zero (fun s => (hf s).differentiableAt) (fun s => (hf s).deriv) 1 0
    have heq : (z : B) = BoundedContinuousFunction.const G ((z : B) 1) := by
      ext U
      exact hconst U
    have h0 : (z : B) 1 = 0 := by
      have h := suCentered_mean_zero z
      conv_lhs at h => rw [heq]
      simpa [suMean_apply] using h
    apply Subtype.ext
    ext U
    exact (hconst U).trans h0
  · rintro rfl
    simp [suCenteredEnergy]

private theorem suCenteredEnergy_smul (E : ι → S) {n : ℕ} (a : ℝ) (z : V n) :
    suCenteredEnergy E n (a • z) = a^2 * suCenteredEnergy E n z := by
  simp only [suCenteredEnergy, suMean_apply]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with U
  simp only [map_smul, BoundedContinuousFunction.sum_apply, BoundedContinuousFunction.pow_apply,
    BoundedContinuousFunction.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

/-- A Poincaré bound in supremum norm on the actual centered restrictions of
any fixed polynomial degree. No norm is put on the redundant coefficients. -/
theorem suCentered_sup_sq_le_energy [Nonempty J] (b : Module.Basis ι ℝ S) (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : V n, ‖z‖^2 ≤ K * suCenteredEnergy b n z := by
  let T : Set (V n) := Metric.sphere 0 1
  have hnz (z : V n) (hz : z ≠ 0) : ‖z‖⁻¹ • z ∈ T := by
    have h : 0 < ‖(z : B)‖ := norm_pos_iff.mpr (fun he => hz (Subtype.ext he))
    change dist (‖(z : B)‖⁻¹ • (z : B)) (0 : B) = 1
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h), inv_mul_cancel₀ h.ne']
  by_cases hT : T.Nonempty
  · have hc : IsCompact T := isCompact_sphere _ _
    obtain ⟨w,hw,hw_min⟩ := hc.exists_isMinOn hT (suCenteredEnergy_continuous b n).continuousOn
    let d := suCenteredEnergy b n w
    have hw0 : w ≠ 0 := by
      have hn : ‖w‖ = 1 := by simpa only [T, Metric.mem_sphere, dist_zero_right] using hw
      intro hwz
      simp [hwz] at hn
    have hd : 0 < d := lt_of_le_of_ne (suCenteredEnergy_nonneg b w)
      (fun he => hw0 ((suCenteredEnergy_eq_zero_iff b w).mp he.symm))
    refine ⟨d⁻¹, inv_nonneg.mpr hd.le, ?_⟩
    intro z
    by_cases hz : z = 0
    · simp [hz, suCenteredEnergy]
    have hz0 : 0 < ‖z‖ := by
      change 0 < ‖(z : B)‖
      exact norm_pos_iff.mpr (fun he => hz (Subtype.ext he))
    have he : d ≤ suCenteredEnergy b n (‖z‖⁻¹ • z) := hw_min (hnz z hz)
    rw [suCenteredEnergy_smul] at he
    have hp := mul_le_mul_of_nonneg_right he (sq_nonneg ‖z‖)
    have ha : (‖z‖⁻¹)^2 * suCenteredEnergy b n z * ‖z‖^2 = suCenteredEnergy b n z := by
      field_simp [hz0.ne']
    rw [ha] at hp
    rw [inv_mul_eq_div]
    exact (le_div_iff₀ hd).mpr (by simpa only [mul_comm] using hp)
  · refine ⟨0,le_rfl,?_⟩
    intro z
    have hz : z = 0 := by
      by_contra hne
      exact hT ⟨‖z‖⁻¹ • z,hnz z hne⟩
    simp [hz]

#print axioms suCenteredEnergy_eq_zero_iff
#print axioms suCentered_sup_sq_le_energy

end
end SeparableVolume
