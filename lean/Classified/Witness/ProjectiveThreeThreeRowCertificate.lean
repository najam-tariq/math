module

public import Witness.ProjectiveThreeThreeCompanion
public import Witness.ProjectiveThreeThreePairTrace

@[expose] public section

open Matrix
open scoped MatrixGroups

namespace HS.AlmostSimple.ThreeThreePairRows

open ThreeThreePairTrace

private local instance : DecidableEq SLThreeThree :=
  inferInstanceAs (DecidableEq {m : Mat // m.det = 1})

def companionRow (i : Fin 4) : SLThreeThree :=
  ![slThreeThreeCompanion 0 1, slThreeThreeCompanion 1 1,
    slThreeThreeCompanion 2 0, slThreeThreeCompanion 2 2] i

def first (i : Fin 2) : SLThreeThree := ![companionRow 0, companionRow 2] i

def second : SLThreeThree := ⟨!![0,0,1;1,1,2;2,0,2], by decide +kernel⟩

theorem companionRows : ∀ a b : K, (slThreeThreeCompanion a b)^13=1 →
    ∃ i : Fin 4, slThreeThreeCompanion a b = companionRow i := by decide +kernel

def seventh (i : Fin 4) : Mat :=
  ![!![1,2,2;2,0,1;2,2,0], !![1,1,0;2,2,1;1,0,2],
    !![2,2,1;0,2,2;2,1,1], !![0,1,1;2,2,0;1,1,1]] i

def eighth (i : Fin 4) : Mat :=
  ![!![2,2,0;0,1,2;2,0,1], !![1,0,2;2,1,2;0,2,0],
    !![2,1,1;2,2,1;1,1,1], !![1,1,1;2,0,0;1,1,2]] i

theorem seventh_eq : ∀ i : Fin 4, (companionRow i).val^7 = seventh i := by decide +kernel

theorem eighth_eq : ∀ i : Fin 4, (companionRow i).val^8 = eighth i := by decide +kernel

theorem pivot_ne : ∀ i : Fin 4, seventh i 0 1 ≠ 0 := by decide +kernel

def candidateOK (i : Fin 4) (B : Mat) : Prop :=
  B.det=1 ∧ traceSquare B=0 ∧ traceSquare (seventh i * B)=0 ∧
    let T := (eighth i * B)^2
    T ≠ 1 ∧ T^2 = 1

instance (i : Fin 4) (B : Mat) : Decidable (candidateOK i B) := by
  unfold candidateOK
  infer_instance

def firstPower (j : Fin 2) (n : Fin 13) : SLThreeThree :=
  (first j)^n.val * second * (first j)^(13-n.val)

def inRows (i : Fin 4) (B : Mat) : Prop :=
  ∃ (j : Fin 2) (n : Fin 13), companionRow i = first j ∧ B = (firstPower j n).val

instance (i : Fin 4) (B : Mat) : Decidable (inRows i B) := by
  unfold inRows
  infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem checkedRows (i : Fin 4) (a : K) : ∀ x : Fin 6 → K,
    let B := complete (seventh i) (Fin.cons a x)
    candidateOK i B → inRows i B := by
  have h : ∀ z : K, z=0 ∨ z=1 ∨ z=2 := by decide +kernel
  rcases h a with rfl | rfl | rfl <;> fin_cases i <;> decide +kernel

#print axioms checkedRows

end HS.AlmostSimple.ThreeThreePairRows
