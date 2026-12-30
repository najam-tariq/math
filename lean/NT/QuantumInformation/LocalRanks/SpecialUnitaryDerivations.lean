import NT.QuantumInformation.LocalRanks.SpecialUnitaryFlows
import Mathlib.Analysis.Calculus.VectorField

open Finset Matrix NormedSpace
open scoped BigOperators Matrix Matrix.Norms.L2Operator ContDiff

namespace SeparableVolume
noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J]
local notation "G" => MatSU J
local notation "S" => specialUnitaryAlgebra J
local notation "M" => Matrix J J ℂ

/-- The ambient extension of the left-invariant tangent field with value `X` at identity. -/
def suLeftVector (X : S) : M →L[ℝ] M := (ContinuousLinearMap.mul ℝ M).flip (X : M)

@[simp] theorem suLeftVector_apply (X : S) (A : M) : suLeftVector X A = A * (X : M) := rfl

/-- Directional differentiation in the real ambient matrix space. Restricted to
`SU(J)`, this depends only on the restricted test, by the exponential flow formula. -/
def suDerive (X : S) (f : M → ℝ) (A : M) : ℝ := fderiv ℝ f A (suLeftVector X A)

/-- A smooth ambient test yields another smooth test after left-invariant differentiation. -/
theorem suDerive_contDiff (X : S) {f : M → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (suDerive X f) :=
  (contDiff_infty_iff_fderiv.mp hf).2.clm_apply (suLeftVector X).contDiff

/-- The intrinsic directional derivative on the measured group is exactly the
ambient derivative paired with the tangent vector `U*X`. -/
theorem suDerive_hasSUDeriv (X : S) {f : M → ℝ} (hf : Differentiable ℝ f) :
    HasSUDeriv X (f ∘ specialUnitaryMatrix) (suDerive X f ∘ specialUnitaryMatrix) := by
  intro U
  have h := hasDerivAt_exp_smul_const (X : M) (0 : ℝ)
  have h0 : HasDerivAt (fun t : ℝ => exp (t • (X : M))) (X : M) 0 := by simpa using h
  let L := ContinuousLinearMap.mul ℝ M (specialUnitaryMatrix U)
  have hcurve := L.hasFDerivAt.comp_hasDerivAt 0 h0
  have hmat : HasDerivAt (fun t : ℝ => specialUnitaryMatrix (U * specialUnitaryExp X t))
      (specialUnitaryMatrix U * (X : M)) 0 := hcurve
  have he : specialUnitaryMatrix (U * specialUnitaryExp X 0) = specialUnitaryMatrix U := by simp
  have htest := (hf (specialUnitaryMatrix (U * specialUnitaryExp X 0))).hasFDerivAt.comp_hasDerivAt 0 hmat
  simpa only [he] using htest

/-- The Lie bracket of the actual smooth matrix fields is pointwise the
left translate of the real matrix commutator on the tangent algebra. -/
theorem suLeftVector_lieBracket (X Y : S) (A : M) :
    VectorField.lieBracket ℝ (suLeftVector X) (suLeftVector Y) A = suLeftVector (specialUnitaryAd X Y) A := by
  rw [VectorField.lieBracket, (suLeftVector X).fderiv, (suLeftVector Y).fderiv]
  simp only [suLeftVector_apply, specialUnitaryAd_apply, Matrix.mul_sub, Matrix.mul_assoc]

/-- The commutator of the left-invariant differentiations agrees with the
matrix bracket. This uses the symmetric second derivative of a smooth test. -/
theorem suDerive_commutator (X Y : S) {f : M → ℝ} (hf : ContDiff ℝ ∞ f) (A : M) :
    suDerive X (suDerive Y f) A - suDerive Y (suDerive X f) A = suDerive (specialUnitaryAd X Y) f A := by
  have he := VectorField.fderiv_apply_lieBracket (f := f) (V := (suLeftVector X : M → M))
    (W := (suLeftVector Y : M → M)) hf.contDiffAt (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
    (suLeftVector Y).differentiableAt (suLeftVector X).differentiableAt (x := A)
  rw [suLeftVector_lieBracket] at he
  exact he.symm

/-- Pointwise Leibniz rule for the actual left-invariant derivative. -/
theorem suDerive_mul (X : S) {f g : M → ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (A : M) :
    suDerive X (fun B => f B * g B) A = f A * suDerive X g A + g A * suDerive X f A := by
  unfold suDerive
  rw [fderiv_fun_mul (hf A) (hg A)]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]

/-- Scalar chain rule along the actual field. -/
theorem suDerive_comp (X : S) {f : M → ℝ} {φ : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hφ : Differentiable ℝ φ) (A : M) :
    suDerive X (φ ∘ f) A = deriv φ (f A) * suDerive X f A := by
  unfold suDerive
  rw [((hφ (f A)).hasDerivAt.comp_hasFDerivAt A (hf A).hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]

/-- Linearity in a finite sum of smooth test functions. -/
theorem suDerive_finsetSum (X : S) {ι : Type*} (s : Finset ι) {f : ι → M → ℝ}
    (hf : ∀ i ∈ s, Differentiable ℝ (f i)) (A : M) :
    suDerive X (fun B => ∑ i ∈ s, f i B) A = ∑ i ∈ s, suDerive X (f i) A := by
  unfold suDerive
  rw [fderiv_fun_sum (fun i hi => hf i hi A), ContinuousLinearMap.sum_apply]

#print axioms suDerive_hasSUDeriv
#print axioms suDerive_commutator

end
end SeparableVolume
