module

public import Witness.ProjectiveFourThreeGeneration

@[expose] public section

open Matrix
open scoped MatrixGroups

namespace HS.AlmostSimple.TernaryRankOne.PSL43Pair

def aRaw : Mat 4 := !![0,0,1,0; 1,0,1,0; 0,1,0,0; 0,0,0,1]
def aInvRaw : Mat 4 := !![2,1,0,0; 0,0,1,0; 1,0,0,0; 0,0,0,1]
def bRaw : Mat 4 := !![1,0,0,0; 0,1,0,0; 0,0,2,2; 0,0,1,0]
def bInvRaw : Mat 4 := !![1,0,0,0; 0,1,0,0; 0,0,0,1; 0,0,2,2]

def A : Four := ⟨aRaw,by decide +kernel⟩
def Ainv : Four := ⟨aInvRaw,by decide +kernel⟩
def B : Four := ⟨bRaw,by decide +kernel⟩
def Binv : Four := ⟨bInvRaw,by decide +kernel⟩

def letter : Fin 4 → Four := ![A,Ainv,B,Binv]
def opposite : Fin 4 → Fin 4 := ![1,0,3,2]

set_option maxHeartbeats 2500000 in
private theorem opposite_mul (i : Fin 4) : (letter i).val * (letter (opposite i)).val = 1 := by
  fin_cases i <;> decide +kernel

theorem opposite_inv (i : Fin 4) : letter (opposite i) = (letter i)⁻¹ := by
  have h : letter i * letter (opposite i) = 1 := Subtype.ext (opposite_mul i)
  calc
    letter (opposite i) = (letter i)⁻¹ * (letter i * letter (opposite i)) := by
      rw [←mul_assoc,inv_mul_cancel,one_mul]
    _ = _ := by rw [h,mul_one]

abbrev Row := Fin 42

def state : Row → Mat 4 := ![
    !![1,0,0,0; 0,1,0,0; 0,0,2,2; 0,0,1,0],
    !![2,0,0,2; 1,1,0,2; 0,0,1,0; 1,0,0,0],
    !![1,0,0,0; 2,2,0,2; 2,1,1,2; 2,1,0,0],
    !![2,2,1,2; 1,0,1,2; 1,2,2,2; 1,2,1,0],
    !![1,1,2,2; 0,0,1,1; 0,1,0,2; 0,1,2,0],
    !![1,1,0,1; 0,0,0,2; 0,1,1,1; 0,1,0,2],
    !![1,0,1,1; 0,1,2,2; 0,0,0,2; 0,0,1,2],
    !![0,0,0,2; 0,1,0,0; 2,0,1,2; 1,0,0,2],
    !![0,0,2,0; 0,1,0,0; 1,0,2,0; 0,0,0,1],
    !![1,1,0,0; 0,1,0,0; 0,0,1,0; 0,0,0,1],
    !![1,0,0,0; 0,2,0,2; 0,0,1,0; 0,1,0,0],
    !![1,0,0,0; 0,2,1,1; 0,2,0,2; 0,0,0,1],
    !![0,0,2,2; 2,1,2,2; 1,0,2,1; 0,0,0,1],
    !![1,1,0,1; 0,1,0,0; 0,2,1,2; 0,0,0,1],
    !![1,0,2,2; 0,1,0,0; 0,0,1,0; 0,0,0,1],
    !![1,0,1,0; 0,1,0,0; 0,0,1,0; 0,0,0,1],
    !![1,0,0,1; 0,1,0,0; 0,0,1,0; 0,0,0,1],
    !![2,0,2,0; 1,1,2,0; 1,0,0,0; 2,0,1,1],
    !![1,0,0,0; 0,0,1,0; 0,2,2,0; 0,1,2,1],
    !![0,1,2,0; 2,2,2,0; 0,0,1,0; 1,2,1,1],
    !![1,0,0,0; 0,1,0,0; 1,2,1,0; 2,1,0,1],
    !![1,0,0,0; 0,1,0,0; 2,1,1,0; 0,0,0,1],
    !![1,0,0,0; 1,1,0,0; 0,0,1,0; 0,0,0,1],
    !![1,0,0,0; 0,1,0,1; 0,0,1,0; 0,0,0,1],
    !![1,0,0,0; 0,1,1,0; 0,0,1,0; 0,0,0,1],
    !![1,0,0,0; 0,1,0,0; 0,0,1,0; 1,2,0,1],
    !![1,0,0,0; 0,1,0,0; 0,0,1,0; 2,0,0,1],
    !![1,0,0,0; 0,1,0,0; 1,0,1,0; 0,0,0,1],
    !![2,0,1,1; 1,1,1,1; 2,0,0,2; 0,0,0,1],
    !![1,2,0,2; 0,1,0,0; 0,1,1,1; 0,0,0,1],
    !![1,0,1,1; 0,1,0,0; 0,0,1,0; 0,0,0,1],
    !![1,0,0,0; 1,1,0,1; 0,0,1,0; 0,0,0,1],
    !![1,0,0,0; 1,1,1,0; 0,0,1,0; 0,0,0,1],
    !![1,0,0,0; 0,1,0,0; 0,1,1,0; 0,0,0,1],
    !![1,0,0,0; 0,1,0,0; 0,0,1,1; 0,0,0,1],
    !![1,0,0,0; 0,2,2,0; 0,1,0,0; 0,2,1,1],
    !![2,2,1,0; 1,0,1,0; 0,0,1,0; 2,1,2,1],
    !![1,0,0,0; 0,1,0,0; 2,1,1,0; 1,2,0,1],
    !![1,0,0,0; 0,1,0,0; 0,0,1,0; 2,1,0,1],
    !![1,0,0,0; 0,1,0,0; 0,0,1,0; 1,0,0,1],
    !![1,0,0,0; 0,1,0,0; 0,0,1,0; 0,0,1,1],
    !![1,0,0,0; 0,1,0,0; 0,0,1,0; 0,1,0,1]]

def parent : Row → Row := ![
    0,
    0,
    1,
    2,
    3,
    4,
    5,
    6,
    7,
    8,
    0,
    10,
    11,
    12,
    13,
    14,
    14,
    1,
    17,
    18,
    19,
    20,
    21,
    16,
    23,
    20,
    25,
    26,
    1,
    28,
    29,
    30,
    31,
    32,
    23,
    10,
    35,
    36,
    37,
    38,
    39,
    40]
def tag : Row → Fin 4 := ![
    0,
    0,
    0,
    0,
    0,
    3,
    0,
    0,
    3,
    0,
    1,
    2,
    0,
    0,
    0,
    2,
    3,
    3,
    1,
    1,
    1,
    3,
    1,
    0,
    3,
    2,
    1,
    2,
    2,
    0,
    0,
    0,
    3,
    0,
    0,
    3,
    1,
    1,
    2,
    1,
    1,
    1]

def target (i j : Fin 4) : Row :=
  (![
    ![
      0,
      9,
      15,
      16],
    ![
      22,
      0,
      24,
      23],
    ![
      27,
      33,
      0,
      34],
    ![
      39,
      41,
      40,
      0]] : Fin 4 → Fin 4 → Row) i j

theorem state_zero : state 0 = B.val := rfl

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem state_step (r : Row) (hr : r≠0) :
    (parent r).val < r.val ∧
    (letter (tag r)).val * state (parent r) * (letter (opposite (tag r))).val = state r := by
  revert hr
  revert r
  decide +kernel

set_option maxRecDepth 10000 in
theorem state_target (i j : Fin 4) (h : i≠j) :
    state (target i j) = (elementary i j h 1).val := by
  rw [show (elementary i j h 1).val=Matrix.transvection i j 1 from element_basis i j h 1]
  revert h j i
  decide +kernel

#print axioms state_step
#print axioms state_target
end HS.AlmostSimple.TernaryRankOne.PSL43Pair
