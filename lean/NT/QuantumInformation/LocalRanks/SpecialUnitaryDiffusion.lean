import NT.QuantumInformation.LocalRanks.SpecialUnitaryDerivations

open Finset Matrix MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.L2Operator ContDiff

namespace SeparableVolume
noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι]
local notation "G" => MatSU J
local notation "S" => specialUnitaryAlgebra J
local notation "M" => Matrix J J ℂ
local notation "nuSU" => specialUnitaryHaar J

/-- The sum of squares of the actual left-invariant derivatives. For an
orthonormal frame this is the generator in the bi-invariant metric. -/
def suLaplace (E : ι → S) (f : M → ℝ) (A : M) : ℝ :=
  ∑ i, suDerive (E i) (suDerive (E i) f) A

/-- The energy pairing of the same first derivatives. -/
def suEnergy (E : ι → S) (f g : M → ℝ) (A : M) : ℝ :=
  ∑ i, suDerive (E i) f A * suDerive (E i) g A

private theorem continuous_integrable {f : G → ℝ} (hf : Continuous f) : Integrable f nuSU :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem contDiff_infty_differentiable {f : M → ℝ} (hf : ContDiff ℝ ∞ f) :
    Differentiable ℝ f := (contDiff_infty_iff_fderiv.mp hf).1

/-- The weak form of the sum of squares on normalized Haar, allowing an
intrinsic multiplier such as the logarithm of a positive group observable. -/
theorem suLaplace_weak (E : ι → S) {f : M → ℝ} (hf : ContDiff ℝ ∞ f)
    {g : G → ℝ} (hg : Continuous g) {dg : ι → G → ℝ}
    (hgc : ∀ i, Continuous (dg i)) (hgd : ∀ i, HasSUDeriv (E i) g (dg i)) :
    (∫ u, g u * suLaplace E f (specialUnitaryMatrix u) ∂nuSU) =
      -(∫ u, ∑ i, dg i u * suDerive (E i) f (specialUnitaryMatrix u) ∂nuSU) := by
  let F := fun i u => suDerive (E i) f (specialUnitaryMatrix u)
  let F' := fun i u => suDerive (E i) (suDerive (E i) f) (specialUnitaryMatrix u)
  have hc (i) : Continuous (F i) := (suDerive_contDiff (E i) hf).continuous.comp specialUnitaryMatrix_continuous
  have hc' (i) : Continuous (F' i) :=
    (suDerive_contDiff (E i) (suDerive_contDiff (E i) hf)).continuous.comp specialUnitaryMatrix_continuous
  have hder (i) : HasSUDeriv (E i) (F i) (F' i) :=
    suDerive_hasSUDeriv (E i) (contDiff_infty_differentiable (suDerive_contDiff (E i) hf))
  have he (i) : (∫ u, g u * F' i u ∂nuSU) = -(∫ u, dg i u * F i u ∂nuSU) :=
    (hgd i).integration_by_parts (hder i) hg (hgc i) (hc i) (hc' i)
  change (∫ u, g u * ∑ i, F' i u ∂nuSU) = -(∫ u, ∑ i, dg i u * F i u ∂nuSU)
  simp_rw [Finset.mul_sum]
  have h₁ (i : ι) : Integrable (fun u => g u * F' i u) nuSU := continuous_integrable (hg.mul (hc' i))
  have h₂ (i : ι) : Integrable (fun u => dg i u * F i u) nuSU := continuous_integrable ((hgc i).mul (hc i))
  rw [integral_finset_sum univ (fun i _ => h₁ i), integral_finset_sum univ (fun i _ => h₂ i),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => he i

/-- Green's identity for the actual left-invariant sum of squares and its
energy pairing in the Haar experiment. -/
theorem suLaplace_integral_parts (E : ι → S) {f g : M → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    (∫ u, g (specialUnitaryMatrix u) * suLaplace E f (specialUnitaryMatrix u) ∂nuSU) =
      -(∫ u, suEnergy E g f (specialUnitaryMatrix u) ∂nuSU) :=
  suLaplace_weak E hf (hg.continuous.comp specialUnitaryMatrix_continuous)
    (fun i => (suDerive_contDiff (E i) hg).continuous.comp specialUnitaryMatrix_continuous)
    (fun i => suDerive_hasSUDeriv (E i) (contDiff_infty_differentiable hg))

/-- The generator preserves mass on normalized Haar. -/
theorem suLaplace_integral_zero (E : ι → S) {f : M → ℝ} (hf : ContDiff ℝ ∞ f) :
    (∫ u, suLaplace E f (specialUnitaryMatrix u) ∂nuSU) = 0 := by
  have hd (i : ι) : HasSUDeriv (E i) (fun _ => 1) (fun _ => 0) :=
    fun _ => hasDerivAt_const _ _
  have he := suLaplace_weak E hf (g := fun _ => 1) (dg := fun _ _ => 0)
    continuous_const (fun _ => continuous_const) hd
  simpa using he

/-- Entropy production for the actual generator. Positivity is only required
on the measured group; the ambient extension need not be positive elsewhere. -/
theorem suLaplace_integral_log (E : ι → S) {f : M → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : ∀ u : G, 0 < f (specialUnitaryMatrix u)) :
    (∫ u, Real.log (f (specialUnitaryMatrix u)) * suLaplace E f (specialUnitaryMatrix u) ∂nuSU) =
      -(∫ u, suEnergy E f f (specialUnitaryMatrix u) / f (specialUnitaryMatrix u) ∂nuSU) := by
  let F := f ∘ specialUnitaryMatrix
  let F' := fun i u => suDerive (E i) f (specialUnitaryMatrix u)
  have hc : Continuous F := hf.continuous.comp specialUnitaryMatrix_continuous
  have hcp (i) : Continuous (F' i) :=
    (suDerive_contDiff (E i) hf).continuous.comp specialUnitaryMatrix_continuous
  have hder (i) : HasSUDeriv (E i) F (F' i) :=
    suDerive_hasSUDeriv (E i) (contDiff_infty_differentiable hf)
  have hl := suLaplace_weak E hf (g := fun u => Real.log (F u))
    (dg := fun i u => F' i u / F u) (hc.log (fun u => (hp u).ne'))
    (fun i => (hcp i).div hc (fun u => (hp u).ne')) (fun i => (hder i).log hp)
  convert hl using 2
  apply integral_congr_ae
  filter_upwards [] with u
  change (∑ i, F' i u * F' i u) / F u = ∑ i, F' i u / F u * F' i u
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The diffusion chain rule, including the second derivative term expressed
in the actual energy pairing of the chosen frame. -/
theorem suLaplace_chain (E : ι → S) {f : M → ℝ} {φ : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hφ : ContDiff ℝ ∞ φ) (A : M) :
    suLaplace E (φ ∘ f) A = deriv φ (f A) * suLaplace E f A +
      deriv (deriv φ) (f A) * suEnergy E f f A := by
  have hφ' : ContDiff ℝ ∞ (deriv φ) := ContDiff.deriv' (by simpa only [ENat.coe_top_add_one] using hφ)
  have hs (i : ι) : suDerive (E i) (φ ∘ f) =
      fun B => deriv φ (f B) * suDerive (E i) f B := by
    funext B
    exact suDerive_comp (E i) (contDiff_infty_differentiable hf)
      ((contDiff_infty_iff_fderiv.mp hφ).1) B
  unfold suLaplace suEnergy
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have hmul := suDerive_mul (E i) (f := (deriv φ) ∘ f)
    ((contDiff_infty_iff_fderiv.mp hφ').1.comp (contDiff_infty_differentiable hf))
    (contDiff_infty_differentiable (suDerive_contDiff (E i) hf)) A
  simp only [Function.comp_apply] at hmul
  rw [hs i, hmul, suDerive_comp (E i) (contDiff_infty_differentiable hf) ((contDiff_infty_iff_fderiv.mp hφ').1)]
  ring

#print axioms suLaplace_integral_parts
#print axioms suLaplace_integral_zero
#print axioms suLaplace_integral_log
#print axioms suLaplace_chain

end
end SeparableVolume
