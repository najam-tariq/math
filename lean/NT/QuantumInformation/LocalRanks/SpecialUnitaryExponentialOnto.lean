import NT.QuantumInformation.LocalRanks.SpecialUnitaryFlows
import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
import Mathlib.Analysis.CStarAlgebra.CStarMatrix

open Complex Finset Matrix NormedSpace Set
open scoped BigOperators Matrix ComplexConjugate ComplexOrder Matrix.Norms.L2Operator

namespace SeparableVolume
noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J]
local notation "M" => Matrix J J ℂ
local notation "S" => specialUnitaryAlgebra J
local notation "G" => MatSU J

local notation "K" => CStarMatrix J J ℂ

private def matrixCStarCopy : M ≃ₐ[ℂ] K where
  toEquiv := CStarMatrix.ofMatrix
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

private theorem matrixCStarCopy_continuous_symm : Continuous (matrixCStarCopy (J := J)).symm :=
  continuous_id

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- On finite matrices the argument is continuous on the spectrum, even at
`−1` when it is present. Thus every matrix unitary has a self-adjoint logarithm. -/
private theorem exists_unitary_log (U : MatU J) :
    ∃ H : M, H.IsHermitian ∧ NormedSpace.exp (Complex.I • H) = (U : M) := by
  let e := matrixCStarCopy (J := J)
  let u : unitary K := ⟨e (U : M), by exact U.2⟩
  let h := Unitary.argSelfAdjoint (A := K) u
  have hfin : (spectrum ℂ (u : K)).Finite := by
    change (spectrum ℂ (e (U : M))).Finite
    rw [AlgEquiv.spectrum_eq e]
    exact Matrix.finite_spectrum (U : M)
  have hcont : ContinuousOn Complex.arg (spectrum ℂ (u : K)) := hfin.continuousOn _
  have hu : (selfAdjoint.expUnitary h : K) = (u : K) := by
    dsimp only [h]
    rw [selfAdjoint.expUnitary_coe, Unitary.argSelfAdjoint_coe, ← CFC.exp_eq_normedSpace_exp (𝕜 := ℂ),
      ← cfc_comp_smul .., ← cfc_comp' ..]
    conv_rhs => rw [← cfc_id' ℂ (u : K)]
    refine cfc_congr fun z hz => ?_
    have hnorm : ‖z‖ = 1 := spectrum.norm_eq_one_of_unitary u.2 hz
    have hlog : Complex.I * z.arg = Complex.log z :=
      Complex.ext (by simp [Complex.log_re, hnorm]) (by simp [Complex.log_im])
    simpa [← Complex.exp_eq_exp_ℂ, hlog] using Complex.exp_log (by aesop : z ≠ 0)
  refine ⟨e.symm (h : K), ?_, ?_⟩
  · exact congrArg e.symm h.2.star_eq
  · letI : NormedAlgebra ℚ K := NormedAlgebra.restrictScalars ℚ ℂ K
    have he := congrArg e.symm hu
    rw [selfAdjoint.expUnitary_coe, NormedSpace.map_exp e.symm matrixCStarCopy_continuous_symm, map_smul] at he
    exact he

set_option maxHeartbeats 1200000 in
/-- Every determinant-one matrix is the actual exponential at time one of a
traceless skew-Hermitian direction. One diagonal phase absorbs the trace
of the preliminary logarithm without changing its exponential. -/
theorem specialUnitaryExp_surjective [Nonempty J] (U : G) :
    ∃ X : S, specialUnitaryExp X 1 = U := by
  let U₀ : MatU J := U
  obtain ⟨H,hH,hA_exp⟩ := exists_unitary_log U₀
  let A : M := Complex.I • H
  have hA_skew : Aᴴ = -A := by
    change (Complex.I • H)ᴴ = - (Complex.I • H)
    rw [Matrix.conjTranspose_smul, hH.eq, Complex.star_def, Complex.conj_I, neg_smul]
  change NormedSpace.exp A = (U₀ : M) at hA_exp
  have hperiod : Complex.exp A.trace = 1 := by
    rw [← det_exp_of_skew A hA_skew, hA_exp]
    exact U.2
  let V := hH.eigenvectorUnitary
  let v := Unitary.toUnits V
  let c (T : M) := (v : M) * T * ((v⁻¹ : Mˣ) : M)
  let d (i : J) := Complex.I * (hH.eigenvalues i : ℂ)
  have hcA : A = c (Matrix.diagonal d) := by
    calc
      A = Complex.I • ((V : M) * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * star (V : M)) :=
        congrArg (fun T : M => Complex.I • T) hH.spectral_theorem
      _ = _ := by
        rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
        change (V : M) * Matrix.diagonal (Complex.I • (RCLike.ofReal ∘ hH.eigenvalues)) * star (V : M) =
          (V : M) * Matrix.diagonal d * star (V : M)
        congr 2
  have htr (T : M) : (c T).trace = T.trace := by
    change ((v : M) * T * ((v⁻¹ : Mˣ) : M)).trace = T.trace
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, show ((v⁻¹ : Mˣ) : M) * (v : M) = 1 from Units.inv_mul v, one_mul]
  have hsum : ∑ i, d i = A.trace := by rw [hcA,htr,Matrix.trace_diagonal]
  have hstarD (i : J) : star (d i) = -d i := by
    simp [d]
  have hstarTr : star A.trace = -A.trace := by
    rw [← Matrix.trace_conjTranspose, hA_skew, Matrix.trace_neg]
  let k : J := Classical.choice inferInstance
  let d₀ (i : J) := d i - if i = k then A.trace else 0
  have htr₀ : (c (Matrix.diagonal d₀)).trace = 0 := by
    rw [htr,Matrix.trace_diagonal]
    simp only [d₀, sum_sub_distrib, hsum]
    simp
  have hskew₀ : (c (Matrix.diagonal d₀))ᴴ = -c (Matrix.diagonal d₀) := by
    have hd₀ (i : J) : star (d₀ i) = -d₀ i := by
      by_cases hi : i = k
      · simp [d₀, hi, hstarD, hstarTr, neg_sub]
        ring
      · simp [d₀, hi, hstarD]
    have hh : (Matrix.diagonal d₀)ᴴ = -Matrix.diagonal d₀ := by
      rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_neg]
      exact congrArg Matrix.diagonal (funext hd₀)
    change (((V : M) * Matrix.diagonal d₀) * (V : M)ᴴ)ᴴ =
      -((V : M) * Matrix.diagonal d₀ * (V : M)ᴴ)
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hh,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  have hexpDiag : NormedSpace.exp (Matrix.diagonal d₀) = NormedSpace.exp (Matrix.diagonal d) := by
    rw [Matrix.exp_diagonal, Matrix.exp_diagonal]
    congr 1
    funext i
    simp only [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
    by_cases hi : i = k <;> simp [d₀,hi,Complex.exp_sub,hperiod]
  have hexpC (T : M) : NormedSpace.exp (c T) = c (NormedSpace.exp T) := Matrix.exp_units_conj v T
  let X : S := ⟨c (Matrix.diagonal d₀), (mem_specialUnitaryAlgebra _).mpr ⟨hskew₀,htr₀⟩⟩
  refine ⟨X,?_⟩
  apply Subtype.ext
  apply Subtype.ext
  change NormedSpace.exp ((1 : ℝ) • (X : M)) = (U₀ : M)
  have he1 : (1 : ℝ) • (X : M) = (X : M) := one_smul ℝ _
  rw [he1, ← hA_exp, hcA]
  change NormedSpace.exp (c (Matrix.diagonal d₀)) = NormedSpace.exp (c (Matrix.diagonal d))
  rw [hexpC, hexpC, hexpDiag]

#print axioms specialUnitaryExp_surjective

end
end SeparableVolume
