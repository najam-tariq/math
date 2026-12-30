import NT.QuantumInformation.LocalRanks.SpecialUnitaryKernel
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open BoundedContinuousFunction Finset Matrix MeasureTheory Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator ContDiff Topology ComplexConjugate

namespace SeparableVolume
noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
local notation "G" => MatSU J
local notation "M" => Matrix J J ℂ
local notation "BC" => G →ᵇ ℝ
local notation "nuSU" => specialUnitaryHaar J
local notation "CF" k => ContinuousMultilinearMap ℝ (fun _ : Fin k => M) ℝ

private def adjointRealCLM : M →L[ℝ] M := LinearMap.toContinuousLinearMap
  { toFun := fun A => Aᴴ
    map_add' _ _ := Matrix.conjTranspose_add _ _
    map_smul' r A := by
      change (r • A)ᴴ = r • Aᴴ
      rw [Matrix.conjTranspose_smul, star_trivial] }

private def kernelLinear (W : G) : M →L[ℝ] ℝ :=
  (1/(2 * (Fintype.card J : ℝ))) • ((suTraceReCLM J).comp
    ((((ContinuousLinearMap.mul ℝ M).flip) (specialUnitaryMatrix W)).comp adjointRealCLM))

omit [Nonempty J] in
private theorem kernelLinear_apply (W : G) (A : M) :
    kernelLinear W A = (1/(2*(Fintype.card J : ℝ))) * (Aᴴ * specialUnitaryMatrix W).trace.re := rfl

omit [Nonempty J] in
private theorem kernelLinear_continuous : Continuous (kernelLinear (J := J)) := by
  have h := (((ContinuousLinearMap.mul ℝ M).flip).continuous.comp
    (specialUnitaryMatrix_continuous (J := J)))
  exact continuous_const.smul (continuous_const.clm_comp (h.clm_comp continuous_const))

omit [Nonempty J] in
private theorem suKernelBase_affine (U W : G) :
    suKernelBase (U⁻¹ * W) = kernelLinear W (specialUnitaryMatrix U) + 1/2 := by
  rw [suKernelBase,specialUnitaryMatrix_mul,kernelLinear_apply]
  have hU : specialUnitaryMatrix U⁻¹ = (specialUnitaryMatrix U)ᴴ := rfl
  rw [hU]
  ring

private def kernelPowerForm (k : ℕ) (W : G) : CF k :=
  (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin k) ℝ).compContinuousLinearMap (fun _ => kernelLinear W)

omit [Nonempty J] in
private theorem kernelPowerForm_continuous (k : ℕ) : Continuous (kernelPowerForm (J := J) k) := by
  let D := (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin k) ℝ).compContinuousLinearMapLRight
    (E := fun _ : Fin k => M)
  have hD : Continuous (fun f : Fin k → (M →L[ℝ] ℝ) => D f) := D.cont
  exact hD.comp (continuous_pi fun _ => kernelLinear_continuous)

omit [Nonempty J] in
private theorem kernelPowerForm_eval (k : ℕ) (W : G) (A : M) :
    kernelPowerForm k W (fun _ => A) = kernelLinear W A ^ k := by
  simp [kernelPowerForm, ContinuousMultilinearMap.compContinuousLinearMap_apply]

private def kernelBinom (m k : ℕ) : ℝ := (m.choose k : ℝ) * (1/2 : ℝ)^(m-k)

private def kernelCoeffIntegrand (p : BC) (m k : ℕ) (W : G) : CF k :=
  (kernelBinom m k * p W) • kernelPowerForm k W

omit [Nonempty J] in
private theorem kernelCoeffIntegrand_continuous (p : BC) (m k : ℕ) :
    Continuous (kernelCoeffIntegrand p m k) :=
  (continuous_const.mul p.continuous).smul (kernelPowerForm_continuous k)

private instance finiteKernelForm (k : ℕ) : Module.Finite ℝ (CF k) :=
  Module.Finite.of_injective ContinuousMultilinearMap.toMultilinearMapLinear
    ContinuousMultilinearMap.toMultilinearMap_injective

private def kernelBasis (k : ℕ) : Module.Basis (Fin (Module.finrank ℝ (CF k))) ℝ (CF k) :=
  Module.finBasis ℝ (CF k)

private def kernelCoord (k : ℕ) (i : Fin (Module.finrank ℝ (CF k))) : (CF k) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ((kernelBasis k).coord i)

omit [DecidableEq J] [Nonempty J] in
private theorem kernelCoord_apply (k : ℕ) (i : Fin (Module.finrank ℝ (CF k))) (f : CF k) :
    kernelCoord k i f = (kernelBasis k).repr f i := rfl

private def kernelCoeffRaw (p : BC) (m k : ℕ) : CF k :=
  ∑ i : Fin (Module.finrank ℝ (CF k)),
    (∫ W : G, kernelCoord k i (kernelCoeffIntegrand p m k W) ∂nuSU) • kernelBasis k i

/-- Coefficients of the normalized polynomial convolution. Integrate each
coordinate of the finite multilinear coefficient space separately. -/
def suKernelCoeffs (p : BC) (m : ℕ) : SUPolynomialCoeffs J m := fun k =>
  (suKernelMass J m)⁻¹ • kernelCoeffRaw p m k.val

omit [Nonempty J] in
private theorem kernelCoeff_eval (p : BC) (m k : ℕ) (A : M) :
    kernelCoeffRaw p m k (fun _ => A) =
      ∫ W : G, kernelBinom m k * p W * (kernelLinear W A)^k ∂nuSU := by
  let t (i : Fin (Module.finrank ℝ (CF k))) (W : G) :=
    kernelCoord k i (kernelCoeffIntegrand p m k W) * (kernelBasis k i) (fun _ => A)
  have hi (i : Fin (Module.finrank ℝ (CF k))) : Integrable (t i) nuSU := by
    have hc : Continuous (t i) := ((kernelCoord k i).continuous.comp
      (kernelCoeffIntegrand_continuous p m k)).mul continuous_const
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsum (W : G) : (∑ i, t i W) = kernelCoeffIntegrand p m k W (fun _ => A) := by
    have he := congrArg (fun F : CF k => F (fun _ => A)) ((kernelBasis k).sum_repr (kernelCoeffIntegrand p m k W))
    simpa only [t,kernelCoord_apply,ContinuousMultilinearMap.sum_apply,ContinuousMultilinearMap.smul_apply,smul_eq_mul] using he
  calc
    kernelCoeffRaw p m k (fun _ => A) = ∑ i, ∫ W, t i W ∂nuSU := by
      simp only [kernelCoeffRaw, ContinuousMultilinearMap.sum_apply, ContinuousMultilinearMap.smul_apply, smul_eq_mul]
      exact sum_congr rfl fun i _ => (integral_mul_const _ _).symm
    _ = ∫ W, ∑ i, t i W ∂nuSU := (integral_finset_sum univ (fun i _ => hi i)).symm
    _ = _ := by
      simp_rw [hsum]
      apply integral_congr_ae
      filter_upwards [] with W
      change (kernelBinom m k * p W) * (kernelPowerForm k W (fun _ => A)) = _
      rw [kernelPowerForm_eval]

omit [Nonempty J] in
private theorem kernelBinomial_sum (p : BC) (m : ℕ) (U W : G) :
    (∑ k : Fin (m+1), kernelBinom m k.val * p W * (kernelLinear W (specialUnitaryMatrix U))^k.val) =
      p W * suKernelWeight m (U⁻¹ * W) := by
  rw [Fin.sum_univ_eq_sum_range (fun k => kernelBinom m k * p W *
    (kernelLinear W (specialUnitaryMatrix U))^k) (m+1), suKernelWeight, suKernelBase_affine, add_pow, Finset.mul_sum]
  unfold kernelBinom
  exact sum_congr rfl fun k _ => by ring

/-- Exact evaluation on the original group, with no approximation or projection
in the coefficient construction. -/
theorem suKernelCoeffs_eval (p : BC) (m : ℕ) (U : G) :
    suPolynomialRestriction m (suKernelCoeffs p m) U = suKernelApprox p m U := by
  rw [suPolynomialRestriction_apply, suKernelApprox_change_variables]
  unfold suPolynomialEval suKernelCoeffs
  simp only [ContinuousMultilinearMap.smul_apply, smul_eq_mul, kernelCoeff_eval]
  rw [← Finset.mul_sum]
  have hc (k : Fin (m+1)) : Continuous (fun W : G =>
      kernelBinom m k.val * p W * (kernelLinear W (specialUnitaryMatrix U))^k.val) := by
    exact (continuous_const.mul p.continuous).mul ((kernelLinear_continuous.eval_const (specialUnitaryMatrix U)).pow _)
  have hi (k : Fin (m+1)) : Integrable (fun W : G =>
      kernelBinom m k.val * p W * (kernelLinear W (specialUnitaryMatrix U))^k.val) nuSU :=
    (hc k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← integral_finset_sum univ (fun k _ => hi k)]
  simp_rw [kernelBinomial_sum]
  rw [div_eq_mul_inv, mul_comm]

#print axioms suKernelCoeffs_eval

end
end SeparableVolume
