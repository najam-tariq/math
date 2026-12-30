import NT.QuantumInformation.LocalRanks.SpecialUnitaryBochner
import Mathlib.Analysis.Calculus.Deriv.Slope

open Filter Finset Matrix MeasureTheory Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator ContDiff Topology

namespace SeparableVolume
noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι]
local notation "S" => specialUnitaryAlgebra J
local notation "G" => MatSU J
local notation "M" => Matrix J J ℂ

omit [DecidableEq J] in
private theorem hs_continuous : Continuous (fun A : M => hs A) := by
  unfold hs
  apply Continuous.sqrt
  apply continuous_finset_sum
  intro i _
  apply continuous_finset_sum
  intro j _
  have h : Continuous (fun A : M => A i j) := (continuous_apply j).comp (continuous_apply i)
  exact h.norm.pow 2

private theorem hs_smul_real (a : ℝ) (A : M) : hs (a • A) = |a| * hs A := by
  apply (sq_eq_sq₀ (hs_nonneg _) (mul_nonneg (abs_nonneg _) (hs_nonneg _))).mp
  have h (i j : J) : ‖(a • A) i j‖^2 = |a|^2 * ‖A i j‖^2 := by
    change ‖(a : ℂ) * A i j‖^2 = _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
  rw [mul_pow, hs_sq, hs_sq]
  simp_rw [h, ← Finset.mul_sum]

/-- For a smooth positive observable on the actual group, the global
Hilbert–Schmidt Lipschitz bound on its logarithm controls each directional derivative. -/
theorem suLogLip_direction (X : S) {f : M → ℝ} (hf : ContDiff ℝ ∞ f) (L : ℝ)
    (hp : ∀ U : G, 0 < f (specialUnitaryMatrix U))
    (hlog : ∀ U V : G,
      |Real.log (f (specialUnitaryMatrix U)) - Real.log (f (specialUnitaryMatrix V))| ≤
        L * hs (specialUnitaryMatrix U - specialUnitaryMatrix V)) (U : G) :
    |suDerive X f (specialUnitaryMatrix U) / f (specialUnitaryMatrix U)| ≤ L * hs (X : M) := by
  let p (t : ℝ) := Real.log (f (specialUnitaryMatrix (U * specialUnitaryExp X t)))
  let A (t : ℝ) : M := NormedSpace.exp (t • (X : M))
  have hd := ((suDerive_hasSUDeriv X (contDiff_infty_iff_fderiv.mp hf).1).log hp) U
  have h₁ : Tendsto (fun t : ℝ => |t⁻¹ * (p t - p 0)|) (𝓝[>] 0)
      (𝓝 |suDerive X f (specialUnitaryMatrix U) / f (specialUnitaryMatrix U)|) := by
    have h := (continuous_abs.continuousAt (x := suDerive X f (specialUnitaryMatrix U) / f (specialUnitaryMatrix U))).tendsto.comp
      hd.tendsto_slope_zero_right
    simpa only [p, Function.comp_apply, zero_add, smul_eq_mul] using h
  have hA₀ : A 0 = 1 := (congrArg NormedSpace.exp (zero_smul ℝ (X : M))).trans NormedSpace.exp_zero
  have hAd : HasDerivAt A (X : M) 0 := by
    have h := hasDerivAt_exp_smul_const (X : M) (0 : ℝ)
    change HasDerivAt A (A 0 * (X : M)) 0 at h
    rwa [hA₀, one_mul] at h
  have h₂ : Tendsto (fun t : ℝ => L * hs (t⁻¹ • (A t - 1))) (𝓝[>] 0) (𝓝 (L * hs (X : M))) := by
    have h := (hs_continuous.continuousAt (x := (X : M))).tendsto.comp hAd.tendsto_slope_zero_right
    simpa only [Function.comp_apply,zero_add,hA₀] using h.const_mul L
  refine le_of_tendsto_of_tendsto h₁ h₂ ?_
  filter_upwards [eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
  have hi : 0 < t⁻¹ := inv_pos.mpr ht
  have hdist : hs (specialUnitaryMatrix (U * specialUnitaryExp X t) - specialUnitaryMatrix U) = hs (A t - 1) := by
    rw [specialUnitaryMatrix_mul, specialUnitaryMatrix_exp]
    change hs (specialUnitaryMatrix U * A t - specialUnitaryMatrix U) = _
    rw [show specialUnitaryMatrix U * A t - specialUnitaryMatrix U = specialUnitaryMatrix U * (A t - 1) by
      rw [Matrix.mul_sub, Matrix.mul_one]]
    exact hs_unitary_mul_left (U : MatU J) _
  have hzero : p 0 = Real.log (f (specialUnitaryMatrix U)) := by simp only [p, specialUnitaryExp_zero, mul_one]
  calc
    _ = t⁻¹ * |p t - p 0| := by rw [abs_mul, abs_of_pos hi]
    _ ≤ t⁻¹ * (L * hs (A t - 1)) := by
      apply mul_le_mul_of_nonneg_left _ hi.le
      rw [hzero, ← hdist]
      exact hlog (U * specialUnitaryExp X t) U
    _ = _ := by rw [hs_smul_real, abs_of_pos hi]; ring

/-- The same bound controls the entire squared frame energy with no
factor depending on the number of tangent directions. -/
theorem suLogLip_energy (b : Module.Basis ι ℝ S) (hb : SUFrameIsOrthonormal b)
    {f : M → ℝ} (hf : ContDiff ℝ ∞ f) {L : ℝ}
    (hp : ∀ U : G, 0 < f (specialUnitaryMatrix U))
    (hlog : ∀ U V : G,
      |Real.log (f (specialUnitaryMatrix U)) - Real.log (f (specialUnitaryMatrix V))| ≤
        L * hs (specialUnitaryMatrix U - specialUnitaryMatrix V)) (U : G) :
    suEnergy b f f (specialUnitaryMatrix U) / f (specialUnitaryMatrix U) ≤ L^2 * f (specialUnitaryMatrix U) := by
  let A := specialUnitaryMatrix U
  let a (i : ι) := suDerive (b i) f A
  let X := b.equivFun.symm a
  have hx (i : ι) : b.repr X i = a i := by
    rw [← Module.Basis.equivFun_apply, show X = b.equivFun.symm a from rfl, LinearEquiv.apply_symm_apply]
  have hm : hs (X : M)^2 = suEnergy b f f A := by
    rw [← specialUnitaryPair_self, suPair_sum_repr b hb]
    simp only [hx, suEnergy, a]
  have hd : suDerive X f A = hs (X : M)^2 := by
    rw [suDerive_basis b X, hm]
    simp only [hx, suEnergy, a]
  have hpA : 0 < f A := hp U
  have hi := suLogLip_direction X hf L hp hlog U
  change |suDerive X f A / f A| ≤ L * hs (X : M) at hi
  rw [hd, abs_of_nonneg (div_nonneg (sq_nonneg _) hpA.le)] at hi
  change suEnergy b f f A / f A ≤ L^2 * f A
  rw [← hm]
  by_cases hz : hs (X : M) = 0
  · simp only [hz, zero_pow (by decide : 2 ≠ 0), zero_div]
    exact mul_nonneg (sq_nonneg _) hpA.le
  have hxpos : 0 < hs (X : M) := lt_of_le_of_ne (hs_nonneg _) (Ne.symm hz)
  have hsq := (div_le_iff₀ hpA).mp hi
  have hxle : hs (X : M) ≤ L * f A := by
    apply (mul_le_mul_iff_of_pos_right hxpos).mp
    calc
      _ = hs (X : M)^2 := (pow_two _).symm
      _ ≤ (L*hs (X : M))*f A := hsq
      _ = _ := by ring
  apply (div_le_iff₀ hpA).mpr
  calc
    _ ≤ (L * f A)^2 := pow_le_pow_left₀ (hs_nonneg (X : M)) hxle 2
    _ = _ := by ring

#print axioms suLogLip_direction
#print axioms suLogLip_energy

end
end SeparableVolume
