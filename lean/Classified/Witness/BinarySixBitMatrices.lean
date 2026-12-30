module

public import Witness.ProjectiveBinaryRank

set_option backward.privateInPublic true

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators

namespace HS.AlmostSimple.BinarySixBits

abbrev K := ZMod 2
abbrev Mat := Matrix (Fin 6) (Fin 6) K
abbrev Row := Fin 64
abbrev Code := Fin 6 → Row

def bit (b : Row) (i : Fin 6) : Bool := (BitVec.ofFin b : BitVec 6).getLsbD i.val

def F (b : Bool) : K := if b then 1 else 0

theorem F_injective : Function.Injective F := by decide +kernel

theorem F_xor (a b : Bool) : F (a ^^ b) = F a + F b := by cases a <;> cases b <;> decide

theorem F_and (a b : Bool) : F (a && b) = F a * F b := by cases a <;> cases b <;> decide

def xrow (a b : Row) : Row := ((BitVec.ofFin a : BitVec 6) ^^^ BitVec.ofFin b).toFin

theorem bit_xrow (a b : Row) (i : Fin 6) : bit (xrow a b) i = (bit a i ^^ bit b i) := by
  simp only [bit,xrow,BitVec.ofFin_toFin,BitVec.getLsbD_xor]

private def select (b : Bool) (r : Row) : Row := if b then r else 0

private theorem bit_select (b : Bool) (r : Row) (i : Fin 6) :
    bit (select b r) i = (b && bit r i) := by
  cases b
  · have h : (BitVec.ofFin (0:Row) : BitVec 6) = 0 := rfl
    simp [select,bit,h]
  · simp [select]

def mulRow (r : Row) (D : Code) : Row :=
  xrow (xrow (xrow (xrow (xrow (select (bit r 0) (D 0)) (select (bit r 1) (D 1)))
    (select (bit r 2) (D 2))) (select (bit r 3) (D 3))) (select (bit r 4) (D 4))) (select (bit r 5) (D 5))

def mul (C D : Code) : Code := fun i => mulRow (C i) D

def one : Code := ![1,2,4,8,16,32]

def vector (r : Row) : Fin 6 → K := fun i => F (bit r i)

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
  have hh : (BitVec.ofFin (A i) : BitVec 6) = BitVec.ofFin (B i) := by
    apply BitVec.eq_of_getLsbD_eq
    intro n hn
    exact F_injective (congrFun (congrFun h i) (⟨n,hn⟩ : Fin 6))
  exact congrArg BitVec.toFin hh

theorem vector_surj : Function.Surjective vector := by decide +kernel

def pairing (u v : Row) : Bool :=
  (((bit u 0 && bit v 0) ^^ (bit u 1 && bit v 1)) ^^
    ((bit u 2 && bit v 2) ^^ (bit u 3 && bit v 3))) ^^
    ((bit u 4 && bit v 4) ^^ (bit u 5 && bit v 5))

theorem pairing_field (u v : Row) : F (pairing u v) = vector v ⬝ᵥ vector u := by
  simp only [pairing,F_xor,F_and,vector,dotProduct,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change _ = F (bit v 0)*F (bit u 0) +
    (F (bit v 1)*F (bit u 1) + (F (bit v 2)*F (bit u 2) +
      (F (bit v 3)*F (bit u 3) + (F (bit v 4)*F (bit u 4) + F (bit v 5)*F (bit u 5)))))
  ring

def transvection (u v : Row) : Code := fun i => xrow (one i) (select (bit u i) v)

theorem decode_transvection (u v : Row) :
    decode (transvection u v) = 1 + vecMulVec (vector u) (vector v) := by
  have h (i j : Fin 6) : vector (one i) j = (1 : Mat) i j := congrFun (congrFun decode_one i) j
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

def seventh (C : Code) := mul (sixth C) C
def twentyFirst (C : Code) := mul (sq (seventh C)) (seventh C)
def thirtyFirst (C : Code) := mul (sq (fifteenth C)) C

theorem decode_seventh (C : Code) : decode (seventh C) = (decode C)^7 := by
  rw [seventh,decode_mul,decode_sixth]
  exact (pow_succ (decode C) 6).symm

theorem decode_twentyFirst (C : Code) : decode (twentyFirst C) = (decode C)^21 := by
  rw [twentyFirst,decode_mul,decode_sq,decode_seventh,← pow_mul,← pow_add]

theorem decode_thirtyFirst (C : Code) : decode (thirtyFirst C) = (decode C)^31 := by
  rw [thirtyFirst,decode_mul,decode_sq,decode_fifteenth,← pow_mul]
  exact (pow_succ (decode C) 30).symm

#print axioms decode_mul
#print axioms decode_injective
#print axioms vector_surj
#print axioms decode_transvection
#print axioms decode_fifteenth
#print axioms decode_twentyFirst
#print axioms decode_thirtyFirst

end HS.AlmostSimple.BinarySixBits
