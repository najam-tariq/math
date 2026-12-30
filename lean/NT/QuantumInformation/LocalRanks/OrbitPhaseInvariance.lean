import NT.QuantumInformation.LocalRanks.SpecialUnitaryHaar
import NT.QuantumInformation.LocalRanks.HaarOrbitTests

open Matrix
open scoped Matrix ComplexConjugate

namespace SeparableVolume
noncomputable section

variable {I X A D : Type*} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]

theorem PhaseInvariant.comp {R S : Type*} {f : MatU I→R}
    (hf : PhaseInvariant I f) (g : R→S) : PhaseInvariant I (fun U => g (f U)) :=
  fun c hc U => congrArg g (hf c hc U)

omit [DecidableEq I] [Fintype X] [DecidableEq X] in
theorem scalar_sandwich (B : Matrix X I ℂ) (M : Matrix I I ℂ) (c : ℂ)
    (hc : Complex.normSq c=1) : (c • B)*M*(c • B)ᴴ=B*M*Bᴴ := by
  rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  have h : c*star c=1 := by rw [Complex.star_def,Complex.mul_conj,hc,Complex.ofReal_one]
  rw [h,one_smul]

omit [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D] in
theorem orbitWitness_phaseInvariant (E : Matrix (A×D) I ℂ) (a : I→ℝ) :
    PhaseInvariant I (orbitWitness E a) := by
  intro c hc U
  unfold orbitWitness tailObservable
  rw [scalarUnitary_mul_coe,Matrix.mul_smul,scalar_sandwich _ _ _ hc]

omit [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D] in
theorem orbitState_phaseInvariant (E : Matrix (A×D) I ℂ) (Q : DensityMatrix A D) (a : I→ℝ) :
    PhaseInvariant I (orbitState E Q a) := by
  intro c hc U
  unfold orbitState tailSpectrum
  rw [scalarUnitary_mul_coe,Matrix.mul_smul,scalar_sandwich _ _ _ hc]

#print axioms orbitWitness_phaseInvariant
#print axioms orbitState_phaseInvariant

end
end SeparableVolume
