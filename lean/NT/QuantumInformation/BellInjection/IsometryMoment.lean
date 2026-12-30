import NT.QuantumInformation.BellInjection.PurityContraction
import Mathlib.LinearAlgebra.Matrix.Kronecker

open Finset Matrix
open scoped Classical BigOperators Matrix Kronecker
namespace FastScramblers
noncomputable section

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

def copySwap (X : Type*) [DecidableEq X] : Matrix (X×X) (X×X) ℂ :=
  fun x y => if y=x.swap then 1 else 0

lemma mul_copySwap_apply (W : Matrix Y (X×X) ℂ) (x : Y) (y : X×X) :
    (W*copySwap X) x y=W x y.swap := by
  rw [Matrix.mul_apply]
  have h (z : X×X) : y=z.swap ↔ z=y.swap := by
    constructor <;> intro h <;> rw [h,Prod.swap_swap]
  simp only [copySwap,h,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]

lemma copySwap_mul_apply (W : Matrix (X×X) Y ℂ) (x : X×X) (y : Y) :
    (copySwap X*W) x y=W x.swap y := by
  rw [Matrix.mul_apply]
  simp only [copySwap,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]

lemma copySwap_comm_tensor (W : Matrix Y X ℂ) :
    copySwap Y*(W ⊗ₖ W)=(W ⊗ₖ W)*copySwap X := by
  ext x y
  rw [copySwap_mul_apply,mul_copySwap_apply]
  change W x.2 y.1*W x.1 y.2=W x.1 y.2*W x.2 y.1
  exact mul_comm _ _

/-- The source two-copy Haar moment, stated as a matrix on the input
sphere's ambient tensor square. Its equality with a Haar expectation
is a separate probabilistic theorem. -/
def inputTwoCopyMoment (X : Type*) [Fintype X] [DecidableEq X] : Matrix (X×X) (X×X) ℂ :=
  (((Fintype.card X:ℂ)*(Fintype.card X+1:ℕ))⁻¹) • (1 + copySwap X)

def liftTwoCopy (W : Matrix Y X ℂ) (E : Matrix (X×X) (X×X) ℂ) : Matrix (Y×Y) (Y×Y) ℂ :=
  (W ⊗ₖ W)*E*(W ⊗ₖ W)ᴴ

def averageIsometryOutput (W : Matrix Y X ℂ) : Matrix Y Y ℂ :=
  (Fintype.card X:ℂ)⁻¹ • (W*Wᴴ)

lemma averageIsometryOutput_trace [Nonempty X] (W : Matrix Y X ℂ)
    (hW : Wᴴ*W=1) : Matrix.trace (averageIsometryOutput W)=1 := by
  unfold averageIsometryOutput
  rw [Matrix.trace_smul,Matrix.trace_mul_comm,hW,Matrix.trace_one,smul_eq_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- The exact input moment transports through the two copies of the
reservoir isometry. The full swap term remains present. -/
theorem liftTwoCopy_input_moment [Nonempty X] (W : Matrix (A×B) X ℂ) :
    liftTwoCopy W (inputTwoCopyMoment X)=
      ((Fintype.card X:ℂ)/(Fintype.card X+1:ℕ)) •
        (densityTwoCopies (averageIsometryOutput W)+swapCopyColumns (densityTwoCopies (averageIsometryOutput W))) := by
  let D := (Fintype.card X:ℂ)
  let K := W ⊗ₖ W
  let P := W*Wᴴ
  have hc : copySwap X * Kᴴ = Kᴴ * copySwap (A×B) := by
    dsimp [K]
    rw [Matrix.conjTranspose_kronecker]
    exact copySwap_comm_tensor Wᴴ
  have hk : K*Kᴴ=densityTwoCopies P := by
    dsimp [K,P]
    rw [Matrix.conjTranspose_kronecker,←Matrix.mul_kronecker_mul]
    rfl
  have hsw (Z : Matrix (TwoCopies A B) (TwoCopies A B) ℂ) :
      Z*copySwap (A×B)=swapCopyColumns Z := by
    ext x y
    exact mul_copySwap_apply Z x y
  have hρ : densityTwoCopies (averageIsometryOutput W)=(D⁻¹*D⁻¹) • densityTwoCopies P := by
    ext x y
    change (D⁻¹*(P x.1 y.1))*(D⁻¹*(P x.2 y.2)) =
      (D⁻¹*D⁻¹)*(P x.1 y.1*P x.2 y.2)
    ring
  have hsmul (z : ℂ) (Z : Matrix (TwoCopies A B) (TwoCopies A B) ℂ) :
      swapCopyColumns (z • Z)=z • swapCopyColumns Z := rfl
  have hd : D≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hDplus : ((Fintype.card X+1:ℕ):ℂ)≠0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  unfold liftTwoCopy inputTwoCopyMoment
  change K*(((D*((Fintype.card X+1:ℕ):ℂ))⁻¹) • (1+copySwap X))*Kᴴ=_
  rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.mul_one,Matrix.add_mul,Matrix.mul_assoc K (copySwap X),hc,
    ← Matrix.mul_assoc K Kᴴ,hk,hsw,hρ,hsmul,←smul_add,smul_smul]
  congr 1
  field_simp [hd,hDplus]
  rfl

/-- The manuscript's output-purity identity follows from the input
Haar two-copy formula by finite matrix transport and contraction. -/
theorem isometry_purity_from_input_moment [Nonempty X] (W : Matrix (A×B) X ℂ) :
    leftSwapTrace (liftTwoCopy W (inputTwoCopyMoment X)) =
      ((Fintype.card X:ℂ)/(Fintype.card X+1:ℕ))*
        (squareTrace (traceOutRight (averageIsometryOutput W))+
          squareTrace (traceOutLeft (averageIsometryOutput W))) :=
  complement_purity_from_two_copy _ _ _ (liftTwoCopy_input_moment W)

#print axioms averageIsometryOutput_trace
#print axioms liftTwoCopy_input_moment
#print axioms isometry_purity_from_input_moment

end
end FastScramblers
