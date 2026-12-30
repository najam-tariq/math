module

public import Witness.BinarySixSingerShape
public import Witness.ProjectiveBinaryFiveCompanion
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Determinant

@[expose] public section

open Matrix
open scoped MatrixGroups

namespace HS.AlmostSimple.BinarySixSinger

open BinarySinger

abbrev Mat := Matrix (Fin 6) (Fin 6) K
def e (i : Fin 6) : V := Pi.single i 1

def columns (a : Fin 5 → K) : Fin 6 → V :=
  Fin.snoc (α:=fun _ => V)
    (Fin.snoc (α:=fun _ => V) (fun i : Fin 4 => e i.succ.castSucc)
      (Fin.snoc (α:=fun _ => K) a 0))
    (e 5)

def blockMat (a : Fin 5 → K) : Mat := Matrix.of fun i j => columns a j i

private def split : Fin 5 ⊕ Fin 1 ≃ Fin 6 := finSumFinEquiv

private theorem block_eq (a : Fin 5 → K) :
    blockMat a = Matrix.reindex split split
      (Matrix.fromBlocks (binaryFiveCompanionMat a) 0 0 (1 : Matrix (Fin 1) (Fin 1) K)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem block_det (a : Fin 5 → K) : (blockMat a).det=a 0 := by
  rw [block_eq,Matrix.det_reindex_self,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,mul_one]
  exact binaryFive_companion_det a

def blockCompanion (a : Fin 4 → K) : BinarySL 6 :=
  ⟨blockMat (Fin.cons 1 a),block_det _⟩


end HS.AlmostSimple.BinarySixSinger
