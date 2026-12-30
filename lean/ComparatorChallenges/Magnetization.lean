/- Frozen reference for family 050. Keep separate from the candidate import graph. -/
import NT.QuantumInformation.Magnetization.PulseBlocks
import Mathlib.LinearAlgebra.Matrix.PosDef

open Matrix
open scoped ComplexOrder

namespace MagnetizationPulse
noncomputable section

abbrev Qubit := Matrix Bool Bool ℂ

def diagonalSignal (b : Bool) : Qubit := fun i j => if i=b ∧ j=b then 1 else 0

def phaseVector (b : Bool) : Bool→ℂ := fun i =>
  if i then (bitSign b:ℂ)*(Real.sqrt 2:ℂ)⁻¹ else (Real.sqrt 2:ℂ)⁻¹

def phaseSignal (b : Bool) : Qubit := Matrix.vecMulVec (phaseVector b) (star (phaseVector b))

/-- An exact channel with two equally weighted unitary branches. -/
def qubitChannel (M : Qubit) : Qubit := ((2:ℂ)⁻¹) • (M+X*M*X)

def channelKraus (b : Bool) : Qubit :=
  (Real.sqrt 2:ℂ)⁻¹ • (if b then X else 1)

lemma pauli_x_star : Xᴴ=X := by
  ext i j
  cases i <;> cases j <;> simp [X,Matrix.conjTranspose_apply]

lemma pauli_x_sq : X*X=(1 : Qubit) := by
  ext i j
  cases i <;> cases j <;> simp [X,Matrix.mul_apply]

lemma normalization_sq : ((Real.sqrt 2:ℂ)⁻¹)^2=(2:ℂ)⁻¹ := by
  rw [inv_pow,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num),Complex.ofReal_ofNat]

lemma normalization_mul : (Real.sqrt 2:ℂ)⁻¹*(Real.sqrt 2:ℂ)⁻¹=(2:ℂ)⁻¹ := by
  rw [← pow_two,normalization_sq]

lemma normalization_star : star ((Real.sqrt 2:ℂ)⁻¹)=(Real.sqrt 2:ℂ)⁻¹ := by simp

theorem channel_kraus_completeness :
    (∑ b : Bool,(channelKraus b)ᴴ*channelKraus b)=(1:Qubit) := by
  rw [Fintype.sum_bool]
  simp only [channelKraus,Bool.false_eq_true,if_false,if_true,Matrix.conjTranspose_smul,
    normalization_star,Matrix.conjTranspose_one,pauli_x_star,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.one_mul,pauli_x_sq,smul_smul,normalization_mul,← add_smul]
  norm_num

theorem channel_kraus_formula (M : Qubit) :
    (∑ b : Bool,channelKraus b*M*(channelKraus b)ᴴ)=qubitChannel M := by
  rw [Fintype.sum_bool]
  simp only [qubitChannel,channelKraus,Bool.false_eq_true,if_false,if_true,Matrix.conjTranspose_smul,
    normalization_star,Matrix.conjTranspose_one,pauli_x_star,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.one_mul,Matrix.mul_one,smul_smul,normalization_mul,smul_add]
  exact add_comm _ _

theorem matched_diagonal_outputs (b : Bool) : qubitChannel (diagonalSignal b)=(2:ℂ)⁻¹ • 1 := by
  ext i j
  cases b <;> cases i <;> cases j <;> norm_num [qubitChannel,diagonalSignal,X,Matrix.mul_apply,
    Matrix.one_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Fintype.sum_bool]

lemma phaseSignal_apply (b i j : Bool) :
    phaseSignal b i j=
      if i=j then 1/2 else (bitSign b:ℂ)/2 := by
  cases b <;> cases i <;> cases j <;>
    simp [phaseSignal,phaseVector,bitSign,Matrix.vecMulVec_apply,
      normalization_mul,div_eq_mul_inv]

theorem preserved_phase_outputs (b : Bool) : qubitChannel (phaseSignal b)=phaseSignal b := by
  ext i j
  cases b <;> cases i <;> cases j <;> norm_num [qubitChannel,phaseSignal_apply,bitSign,X,
    Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Fintype.sum_bool]

theorem phaseSignal_normalized (b : Bool) :
    (phaseSignal b).PosSemidef ∧ (phaseSignal b).trace=1 := by
  refine ⟨Matrix.posSemidef_vecMulVec_self_star _,?_⟩
  norm_num [Matrix.trace,Matrix.diag_apply,Fintype.sum_bool,phaseSignal_apply]

/-- Passing the same-output test for two input labels does not imply
loss of information for arbitrary quantum inputs. The phase signals
are both pure densities, and the exact channel preserves their separation. -/
theorem two_label_test_does_not_certify_quantum_input :
    qubitChannel (diagonalSignal false)=qubitChannel (diagonalSignal true) ∧
      qubitChannel (phaseSignal false)≠qubitChannel (phaseSignal true) := by
  refine ⟨(matched_diagonal_outputs false).trans (matched_diagonal_outputs true).symm,?_⟩
  rw [preserved_phase_outputs,preserved_phase_outputs]
  intro h
  have he := congrArg (fun M : Qubit => M false true) h
  norm_num [phaseSignal_apply,bitSign] at he

#print axioms channel_kraus_completeness
#print axioms channel_kraus_formula
#print axioms phaseSignal_normalized
#print axioms two_label_test_does_not_certify_quantum_input

end
end MagnetizationPulse
