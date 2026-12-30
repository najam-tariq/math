module

public import Witness.ProjectiveBinaryRank

set_option backward.privateInPublic true

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators

namespace HS.AlmostSimple.BinaryFiveBits

abbrev K := ZMod 2
abbrev Mat := Matrix (Fin 5) (Fin 5) K
abbrev Row := Fin 32
abbrev Code := Fin 5 → Row

def bit (b : Row) (i : Fin 5) : Bool := (BitVec.ofFin b : BitVec 5).getLsbD i.val

def F (b : Bool) : K := if b then 1 else 0

theorem F_injective : Function.Injective F := by decide +kernel

theorem F_xor (a b : Bool) : F (a ^^ b) = F a + F b := by cases a <;> cases b <;> decide

theorem F_and (a b : Bool) : F (a && b) = F a * F b := by cases a <;> cases b <;> decide

def xrow (a b : Row) : Row := ((BitVec.ofFin a : BitVec 5) ^^^ BitVec.ofFin b).toFin

theorem bit_xrow (a b : Row) (i : Fin 5) : bit (xrow a b) i = (bit a i ^^ bit b i) := by
  simp only [bit,xrow,BitVec.ofFin_toFin,BitVec.getLsbD_xor]

private def select (b : Bool) (r : Row) : Row := if b then r else 0

private theorem bit_select (b : Bool) (r : Row) (i : Fin 5) :
    bit (select b r) i = (b && bit r i) := by
  cases b
  · have h : (BitVec.ofFin (0:Row) : BitVec 5) = 0 := rfl
    simp [select,bit,h]
  · simp [select]

def mulRow (r : Row) (D : Code) : Row :=
  xrow (xrow (xrow (xrow (select (bit r 0) (D 0)) (select (bit r 1) (D 1)))
    (select (bit r 2) (D 2))) (select (bit r 3) (D 3))) (select (bit r 4) (D 4))

def mul (C D : Code) : Code := fun i => mulRow (C i) D

def one : Code := ![1,2,4,8,16]

def vector (r : Row) : Fin 5 → K := fun i => F (bit r i)

def decode (C : Code) : Mat := Matrix.of fun i j => vector (C i) j

theorem decode_mul (A B : Code) : decode (mul A B) = decode A * decode B := by
  ext i j
  simp only [decode,Matrix.of_apply,vector,mul,mulRow,bit_xrow,bit_select,F_xor,F_and,
    Matrix.mul_apply,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  abel

theorem decode_one : decode one = (1 : Mat) := by decide +kernel

theorem decode_injective : Function.Injective decode := by
  intro A B h
  funext i
  have hh : (BitVec.ofFin (A i) : BitVec 5) = BitVec.ofFin (B i) := by
    apply BitVec.eq_of_getLsbD_eq
    intro n hn
    exact F_injective (congrFun (congrFun h i) (⟨n,hn⟩ : Fin 5))
  exact congrArg BitVec.toFin hh

theorem vector_surj : Function.Surjective vector := by decide +kernel

def pairing (u v : Row) : Bool :=
  (((bit u 0 && bit v 0) ^^ (bit u 1 && bit v 1)) ^^
    ((bit u 2 && bit v 2) ^^ (bit u 3 && bit v 3))) ^^ (bit u 4 && bit v 4)

theorem pairing_field (u v : Row) : F (pairing u v) = vector v ⬝ᵥ vector u := by
  simp only [pairing,F_xor,F_and,vector,dotProduct,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change _ = F (bit v 0)*F (bit u 0) +
    (F (bit v 1)*F (bit u 1) + (F (bit v 2)*F (bit u 2) +
      (F (bit v 3)*F (bit u 3) + F (bit v 4)*F (bit u 4))))
  ring

def transvection (u v : Row) : Code := fun i => xrow (one i) (select (bit u i) v)

theorem decode_transvection (u v : Row) :
    decode (transvection u v) = 1 + vecMulVec (vector u) (vector v) := by
  have h (i j : Fin 5) : vector (one i) j = (1 : Mat) i j := congrFun (congrFun decode_one i) j
  ext i j
  simp only [decode,Matrix.of_apply,vector,transvection,bit_xrow,bit_select,F_xor,F_and,
    Matrix.add_apply,vecMulVec_apply]
  change vector (one i) j + _ = _
  rw [h]

theorem vector_zero : vector 0 = 0 := by decide +kernel

def sq (C : Code) := mul C C
def cube (C : Code) := mul (sq C) C
def fifth (C : Code) := mul (sq (sq C)) C
def sixth (C : Code) := sq (cube C)
def fifteenth (C : Code) := mul (sq (sixth C)) (cube C)

theorem decode_sq (C : Code) : decode (sq C) = (decode C)^2 := by rw [sq,decode_mul,pow_two]
theorem decode_cube (C : Code) : decode (cube C) = (decode C)^3 := by
  rw [cube,decode_mul,decode_sq]
  exact (pow_succ (decode C) 2).symm
theorem decode_fifth (C : Code) : decode (fifth C) = (decode C)^5 := by
  rw [fifth,decode_mul,decode_sq,decode_sq,← pow_mul]
  exact (pow_succ (decode C) 4).symm
theorem decode_sixth (C : Code) : decode (sixth C) = (decode C)^6 := by
  rw [sixth,decode_sq,decode_cube,← pow_mul]
theorem decode_fifteenth (C : Code) : decode (fifteenth C) = (decode C)^15 := by
  rw [fifteenth,decode_mul,decode_sq,decode_sixth,decode_cube,← pow_mul,← pow_add]

#print axioms decode_mul
#print axioms decode_injective
#print axioms vector_surj
#print axioms decode_transvection
#print axioms decode_fifteenth

end HS.AlmostSimple.BinaryFiveBits
