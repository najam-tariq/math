import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic

open Finset Matrix
open scoped BigOperators Matrix Kronecker
namespace SeparableVolume
noncomputable section
set_option linter.unusedSectionVars false

/-- Hermitian unitary Pauli coordinates, with the entrywise completeness
identity used to reconstruct blocks in the other tensor factor. -/
structure PauliFrame (A J : Type*) [Fintype A] [DecidableEq A] [Fintype J] where
  basis : J→Matrix A A ℂ
  hermitian : ∀ j,(basis j)ᴴ=basis j
  gram : ∀ j,(basis j)ᴴ*basis j=1
  count : Fintype.card J=(Fintype.card A)^2
  completeness : ∀ i j k l : A, (∑ u,basis u i j*basis u k l)=
    if i=l ∧ j=k then (Fintype.card A:ℂ) else 0

/-- Identity, X, Y and Z on one qubit. -/
def pauliOne (u : Fin 4) : Matrix Bool Bool ℂ := fun i j =>
  if u=0 then (if i=j then 1 else 0)
  else if u=1 then (if i=j then 0 else 1)
  else if u=2 then (if i=j then 0 else if i then Complex.I else -Complex.I)
  else if i=j then (if i then -1 else 1) else 0

def oneQubitFrame : PauliFrame Bool (Fin 4) where
  basis := pauliOne
  hermitian := by
    intro u
    ext i j
    fin_cases u <;> cases i <;> cases j <;> simp [pauliOne,Matrix.conjTranspose_apply]
  gram := by
    intro u
    ext i j
    fin_cases u <;> cases i <;> cases j <;>
      simp [pauliOne,Matrix.conjTranspose_apply,Matrix.mul_apply,Matrix.one_apply,
        Complex.I_mul_I]
  count := by simp
  completeness := by
    intro i j k l
    rw [Fin.sum_univ_four]
    cases i <;> cases j <;> cases k <;> cases l <;>
      norm_num [pauliOne,Complex.I_mul_I,show (2:Fin 4)≠0 by decide,
        show (2:Fin 4)≠1 by decide,show (3:Fin 4)≠0 by decide,
        show (3:Fin 4)≠1 by decide,show (3:Fin 4)≠2 by decide]

def baseFrame : PauliFrame PUnit PUnit where
  basis _ := 1
  hermitian _ := Matrix.conjTranspose_one
  gram _ := by simp
  count := by simp
  completeness := by
    intro i j k l
    cases i; cases j; cases k; cases l
    simp

variable {A B J K : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype J] [Fintype K]

/-- Tensor the two real self-adjoint bases and preserve their exact
matrix-entry resolution, not only the number of labels. -/
def PauliFrame.tensor (P : PauliFrame A J) (Q : PauliFrame B K) :
    PauliFrame (A×B) (J×K) where
  basis u := P.basis u.1 ⊗ₖ Q.basis u.2
  hermitian _ := by rw [Matrix.conjTranspose_kronecker,P.hermitian,Q.hermitian]
  gram u := by
    rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,P.gram,Q.gram,Matrix.one_kronecker_one]
  count := by simp only [Fintype.card_prod,P.count,Q.count,mul_pow]
  completeness := by
    intro i j k l
    rw [Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply]
    have hf :
        (∑ u : J,∑ v : K, (P.basis u i.1 j.1*Q.basis v i.2 j.2)*
          (P.basis u k.1 l.1*Q.basis v k.2 l.2)) =
          (∑ u : J,P.basis u i.1 j.1*P.basis u k.1 l.1) *
            (∑ v : K,Q.basis v i.2 j.2*Q.basis v k.2 l.2) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun v _ => by ring)
    rw [hf,P.completeness,Q.completeness]
    simp only [Fintype.card_prod,Nat.cast_mul,Prod.mk.injEq]
    have hp : (i=l ∧ j=k) ↔ (i.1=l.1 ∧ j.1=k.1) ∧ (i.2=l.2 ∧ j.2=k.2) := by
      simp only [Prod.ext_iff]
      tauto
    rw [if_congr hp (by rfl) (by rfl)]
    split <;> split <;> simp_all

def Qubits : ℕ→Type
  | 0 => PUnit
  | k+1 => Bool×Qubits k

def Paulis : ℕ→Type
  | 0 => PUnit
  | k+1 => Fin 4×Paulis k

instance qubitsFintype : (k : ℕ) → Fintype (Qubits k)
  | 0 => inferInstanceAs (Fintype PUnit)
  | k+1 => by
    letI := qubitsFintype k
    exact inferInstanceAs (Fintype (Bool×Qubits k))

instance qubitsDecidableEq : (k : ℕ) → DecidableEq (Qubits k)
  | 0 => inferInstanceAs (DecidableEq PUnit)
  | k+1 => by
    letI := qubitsDecidableEq k
    exact inferInstanceAs (DecidableEq (Bool×Qubits k))

instance paulisFintype : (k : ℕ) → Fintype (Paulis k)
  | 0 => inferInstanceAs (Fintype PUnit)
  | k+1 => by
    letI := paulisFintype k
    exact inferInstanceAs (Fintype (Fin 4×Paulis k))

theorem card_qubits (k : ℕ) : Fintype.card (Qubits k)=2^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change Fintype.card (Bool×Qubits k)=2^(k+1)
    rw [Fintype.card_prod,Fintype.card_bool,ih,pow_succ,mul_comm]

/-- The tensor Pauli basis for local dimension 2^k. -/
def qubitsFrame : (k : ℕ) → PauliFrame (Qubits k) (Paulis k)
  | 0 => baseFrame
  | k+1 => oneQubitFrame.tensor (qubitsFrame k)

#print axioms oneQubitFrame
#print axioms PauliFrame.tensor
#print axioms qubitsFrame

end
end SeparableVolume
