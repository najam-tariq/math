module

public import Witness.ProjectiveBinaryFiveBitMatrices
public import Witness.ProjectiveBinaryFiveCompanion

set_option backward.privateInPublic true

@[expose] public section

open Matrix
open scoped MatrixGroups

namespace HS.AlmostSimple.BinaryFiveOrbitRows

open BinaryFiveBits

def codes : Fin 6 → Code := ![![16,1,2,20,8],![16,1,18,4,8],![16,1,18,20,24],![16,17,2,20,24],![16,17,18,4,24],![16,17,18,20,8]]

def code4 : Fin 6 → Code := ![![10,20,8,26,21],![18,4,26,20,9],![6,12,30,26,19],![22,26,20,30,11],![14,18,10,20,7],![26,14,6,22,13]]

def groupRows : Fin 6 → BinarySL 5 := ![binaryFiveCompanion ![0,0,1,0],binaryFiveCompanion ![0,1,0,0],binaryFiveCompanion ![0,1,1,1],binaryFiveCompanion ![1,0,1,1],binaryFiveCompanion ![1,1,0,1],binaryFiveCompanion ![1,1,1,0]]

def allCodes : Fin 16 → Code := ![![16,1,2,4,8],![16,1,2,4,24],![16,1,2,20,8],![16,1,2,20,24],![16,1,18,4,8],![16,1,18,4,24],![16,1,18,20,8],![16,1,18,20,24],![16,17,2,4,8],![16,17,2,4,24],![16,17,2,20,8],![16,17,2,20,24],![16,17,18,4,8],![16,17,18,4,24],![16,17,18,20,8],![16,17,18,20,24]]

def chosen : Fin 2 → Fin 6 := ![2,5]

def first (i : Fin 2) : BinarySL 5 := groupRows (chosen i)

private def second0 : BinarySL 5 := ⟨!![1,0,0,0,0;0,1,0,0,0;0,0,1,0,0;0,0,0,1,0;1,1,0,1,1],by decide +kernel⟩
private def second1 : BinarySL 5 := ⟨!![1,0,0,0,0;0,1,0,0,0;0,0,1,0,0;0,0,0,1,0;1,0,0,0,1],by decide +kernel⟩
def second : Fin 2 → BinarySL 5 := ![second0,second1]

def orbit : Fin 2 → Fin 31 → Code := ![![![1,2,4,8,27],![23,2,18,30,6],![12,15,9,8,16],![1,24,30,18,16],![1,2,17,29,5],![11,2,14,8,16],![1,22,4,28,16],![1,2,12,8,24],![16,2,21,8,1],![2,1,7,8,19],![6,5,4,8,23],![15,12,4,6,30],![28,31,4,21,16],![1,25,31,8,11],![22,2,4,8,7],![14,13,11,7,31],![30,29,4,8,16],![1,28,26,8,16],![1,2,24,20,16],![1,2,4,17,9],![19,2,22,26,16],![1,6,4,12,20],![8,2,4,1,16],![1,17,4,8,3],![7,2,4,14,22],![13,14,8,4,16],![1,26,28,16,8],![17,2,4,8,16],![1,3,4,8,16],![1,2,6,8,16],![1,2,4,13,16]],![![1,2,4,8,17],![2,1,7,11,16],![1,4,2,14,22],![13,14,4,8,28],![24,2,4,17,16],![1,16,4,8,2],![5,6,4,12,16],![1,11,13,8,25],![18,17,4,8,16],![1,5,3,8,16],![1,2,11,7,16],![1,2,4,23,15],![31,28,26,22,14],![28,2,4,8,13],![26,2,31,19,16],![1,21,4,31,7],![15,12,4,6,30],![29,2,4,20,12],![25,2,28,16,8],![16,2,21,8,1],![3,2,6,8,16],![1,7,4,13,16],![1,2,14,8,26],![20,23,17,8,16],![1,9,15,3,16],![1,2,18,30,6],![12,15,9,8,29],![27,2,4,8,16],![1,22,4,8,16],![1,2,12,8,16],![1,2,4,24,16]]]

set_option maxRecDepth 25000 in
theorem code_decode : ∀ i : Fin 6, decode (codes i) = (groupRows i).val := by decide +kernel

set_option maxRecDepth 25000 in
theorem code4_eq : ∀ i : Fin 6, code4 i = BinaryFiveBits.sq (BinaryFiveBits.sq (codes i)) := by decide +kernel

theorem code_orbit_zero : ∀ j : Fin 2, decode (orbit j 0) = (second j).val := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem code_orbit_step : ∀ (j : Fin 2) (n : Fin 30),
    mul (codes (chosen j)) (orbit j n.castSucc) = mul (orbit j n.succ) (codes (chosen j)) := by
  decide +kernel

set_option maxRecDepth 25000 in
theorem companion_code : ∀ a : Fin 4 → ZMod 2, ∃ i : Fin 16,
    decode (allCodes i) = (binaryFiveCompanion a).val := by decide +kernel

def thirtyFirst (M : Code) : Code := mul (BinaryFiveBits.sq (fifteenth M)) M

theorem decode_thirtyFirst (M : Code) : decode (thirtyFirst M) = (decode M)^31 := by
  rw [thirtyFirst,decode_mul,decode_sq,decode_fifteenth,← pow_mul]
  exact (pow_succ (decode M) 30).symm

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem code_order_thirtyOne : ∀ i : Fin 16, thirtyFirst (allCodes i) = BinaryFiveBits.one →
    ∃ j : Fin 6, allCodes i = codes j := by decide +kernel

#print axioms code_orbit_step
#print axioms code_order_thirtyOne

end HS.AlmostSimple.BinaryFiveOrbitRows
