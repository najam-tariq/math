module

public import Witness.ProjectiveFourThreeSinger

@[expose] public section

open Matrix
open scoped MatrixGroups

namespace HS.AlmostSimple.TernaryRankOne.PSL43Pair

def baseExponent : Fin 4 → ℕ := ![1,2,4,7]

def baseRaw : Fin 4 → Mat 4 := ![
    !![0,0,1,0; 1,0,1,0; 0,1,0,0; 0,0,0,1],
    !![0,1,0,0; 0,1,1,0; 1,0,1,0; 0,0,0,1],
    !![0,1,1,0; 1,1,2,0; 1,1,1,0; 0,0,0,1],
    !![1,2,2,0; 2,0,1,0; 2,2,0,0; 0,0,0,1]]

def squaredRaw : Fin 4 → Mat 4 := ![
    !![0,1,0,0; 0,1,1,0; 1,0,1,0; 0,0,0,1],
    !![0,1,1,0; 1,1,2,0; 1,1,1,0; 0,0,0,1],
    !![2,2,0,0; 0,1,2,0; 2,0,1,0; 0,0,0,1],
    !![0,0,1,0; 1,0,1,0; 0,1,0,0; 0,0,0,1]]

def representativeRow : Fin 4 → Fin 4 := ![0,0,2,2]
def representativeRaw : Fin 4 → Mat 4 := ![
    !![0,0,1,1; 1,1,2,2; 1,0,0,2; 1,0,2,0],
    !![0,0,1,2; 1,1,2,1; 1,0,0,1; 2,0,1,0],
    !![0,0,0,1; 1,1,0,2; 2,0,1,1; 2,0,0,2],
    !![0,0,0,2; 1,1,0,1; 2,0,1,2; 1,0,0,2]]

abbrev CandidateRow := Fin 52

def rowBase : CandidateRow → Fin 4 := ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    2,
    2,
    2,
    2,
    2,
    2,
    2,
    2,
    2,
    2,
    2,
    2,
    2,
    2,
    2,
    2,
    2,
    2,
    2,
    2,
    2,
    2,
    2,
    2,
    2,
    2]
def rowRep : CandidateRow → Fin 4 := ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    1,
    1,
    1,
    1,
    1,
    1,
    1,
    1,
    1,
    1,
    1,
    1,
    1,
    2,
    2,
    2,
    2,
    2,
    2,
    2,
    2,
    2,
    2,
    2,
    2,
    2,
    3,
    3,
    3,
    3,
    3,
    3,
    3,
    3,
    3,
    3,
    3,
    3,
    3]
def rowPower : CandidateRow → ℕ := ![
    0,
    1,
    2,
    3,
    4,
    5,
    6,
    7,
    8,
    9,
    10,
    11,
    12,
    0,
    1,
    2,
    3,
    4,
    5,
    6,
    7,
    8,
    9,
    10,
    11,
    12,
    0,
    1,
    2,
    3,
    4,
    5,
    6,
    7,
    8,
    9,
    10,
    11,
    12,
    0,
    1,
    2,
    3,
    4,
    5,
    6,
    7,
    8,
    9,
    10,
    11,
    12]
def rowRaw : CandidateRow → Mat 4 := ![
    !![0,0,1,1; 1,1,2,2; 1,0,0,2; 1,0,2,0],
    !![2,1,0,2; 0,1,0,0; 1,1,1,2; 1,1,0,0],
    !![0,1,1,2; 1,0,2,1; 0,0,1,0; 2,1,1,0],
    !![1,0,0,0; 2,0,1,2; 1,1,0,1; 2,2,1,0],
    !![2,1,1,1; 1,2,1,1; 2,2,0,2; 2,2,2,0],
    !![1,2,2,2; 0,1,0,0; 0,1,2,1; 0,2,2,0],
    !![2,0,1,1; 0,1,0,0; 0,0,1,0; 2,0,2,0],
    !![1,0,0,0; 0,2,0,1; 0,0,1,0; 0,2,0,0],
    !![1,0,0,0; 0,1,0,0; 0,0,2,1; 0,0,2,0],
    !![2,0,0,1; 1,1,0,1; 0,0,1,0; 2,0,0,0],
    !![1,0,0,0; 2,2,0,1; 2,1,1,1; 1,2,0,0],
    !![2,2,1,1; 1,0,1,1; 1,2,2,1; 2,1,2,0],
    !![1,1,2,1; 0,0,1,2; 0,1,0,1; 0,2,1,0],
    !![0,0,1,2; 1,1,2,1; 1,0,0,1; 2,0,1,0],
    !![2,1,0,1; 0,1,0,0; 1,1,1,1; 2,2,0,0],
    !![0,1,1,1; 1,0,2,2; 0,0,1,0; 1,2,2,0],
    !![1,0,0,0; 2,0,1,1; 1,1,0,2; 1,1,2,0],
    !![2,1,1,2; 1,2,1,2; 2,2,0,1; 1,1,1,0],
    !![1,2,2,1; 0,1,0,0; 0,1,2,2; 0,1,1,0],
    !![2,0,1,2; 0,1,0,0; 0,0,1,0; 1,0,1,0],
    !![1,0,0,0; 0,2,0,2; 0,0,1,0; 0,1,0,0],
    !![1,0,0,0; 0,1,0,0; 0,0,2,2; 0,0,1,0],
    !![2,0,0,2; 1,1,0,2; 0,0,1,0; 1,0,0,0],
    !![1,0,0,0; 2,2,0,2; 2,1,1,2; 2,1,0,0],
    !![2,2,1,2; 1,0,1,2; 1,2,2,2; 1,2,1,0],
    !![1,1,2,2; 0,0,1,1; 0,1,0,2; 0,1,2,0],
    !![0,0,0,1; 1,1,0,2; 2,0,1,1; 2,0,0,2],
    !![1,0,0,0; 2,1,1,2; 1,0,0,1; 1,0,2,2],
    !![1,0,0,0; 2,0,2,1; 0,0,1,0; 2,2,2,2],
    !![1,0,2,1; 0,1,2,1; 0,0,0,1; 0,0,2,2],
    !![1,1,2,2; 0,0,1,1; 0,0,1,0; 0,2,1,2],
    !![0,2,1,1; 0,1,0,0; 0,0,1,0; 2,2,1,2],
    !![1,0,0,0; 0,0,0,1; 0,2,1,1; 0,2,0,2],
    !![2,2,1,2; 0,1,0,0; 1,2,2,2; 2,1,2,2],
    !![2,2,2,2; 0,1,0,0; 2,1,2,1; 2,1,1,2],
    !![0,0,2,1; 2,1,2,1; 0,0,1,0; 2,0,2,2],
    !![2,2,0,1; 2,2,0,2; 2,1,1,2; 1,2,0,2],
    !![2,1,0,1; 1,2,0,1; 2,2,1,2; 1,1,0,2],
    !![1,0,0,0; 0,1,0,0; 0,2,0,1; 0,2,2,2],
    !![0,0,0,2; 1,1,0,1; 2,0,1,2; 1,0,0,2],
    !![1,0,0,0; 2,1,1,1; 1,0,0,2; 2,0,1,2],
    !![1,0,0,0; 2,0,2,2; 0,0,1,0; 1,1,1,2],
    !![1,0,2,2; 0,1,2,2; 0,0,0,2; 0,0,1,2],
    !![1,1,2,1; 0,0,1,2; 0,0,1,0; 0,1,2,2],
    !![0,2,1,2; 0,1,0,0; 0,0,1,0; 1,1,2,2],
    !![1,0,0,0; 0,0,0,2; 0,2,1,2; 0,1,0,2],
    !![2,2,1,1; 0,1,0,0; 1,2,2,1; 1,2,1,2],
    !![2,2,2,1; 0,1,0,0; 2,1,2,2; 1,2,2,2],
    !![0,0,2,2; 2,1,2,2; 0,0,1,0; 1,0,1,2],
    !![2,2,0,2; 2,2,0,1; 2,1,1,1; 2,1,0,2],
    !![2,1,0,2; 1,2,0,2; 2,2,1,1; 2,2,0,2],
    !![1,0,0,0; 0,1,0,0; 0,2,0,2; 0,1,1,2]]

def scalarCheck (X : Mat 4) : Prop := X=1 ∨ X=Matrix.scalar (Fin 4) (2:K)

instance (X : Mat 4) : Decidable (scalarCheck X) := by unfold scalarCheck; infer_instance

-- Short straight-line squaring circuits: avoid repeated reduction of matrix entries.
private def testFour (X : Mat 4) := let Y := X*X; Y*Y
private def testTwenty (X : Mat 4) :=
  let Y := testFour X
  let Z := Y*Y
  let W := Z*Z
  W*Y

def normalizedU (u : V 4) : Prop :=
  u 0 = 1 ∨ (u 0=0 ∧ u 1=1) ∨ (u 0=0 ∧ u 1=0 ∧ u 2=1) ∨
    (u 0=0 ∧ u 1=0 ∧ u 2=0 ∧ u 3=1)

instance (u : V 4) : Decidable (normalizedU u) := by unfold normalizedU; infer_instance

theorem sign_normalization (u : V 4) : u=0 ∨ normalizedU u ∨ normalizedU (-u) := by
  revert u
  decide +kernel

theorem base_squared_correct (k : Fin 4) : baseRaw k * baseRaw k = squaredRaw k := by
  fin_cases k <;> decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
theorem base_power_correct (k : Fin 4) : aRaw ^ baseExponent k = baseRaw k := by
  fin_cases k <;> decide +kernel

private theorem testFour_correct (X : Mat 4) : testFour X = X^4 := by
  unfold testFour
  simp only [show (4:ℕ)=2+2 by decide,pow_add,pow_two]

private theorem testTwenty_correct (X : Mat 4) : testTwenty X = X^20 := by
  unfold testTwenty
  dsimp only
  simp only [testFour_correct,←pow_add]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 25000000 in
private theorem finite_filter (k : Fin 4) (u v : V 4) :
    normalizedU u → v ⬝ᵥ u=0 →
      scalarCheck (testFour (squaredRaw k * T u v)) →
      scalarCheck (testTwenty (baseRaw k * T u v)) →
      ∃ r : CandidateRow, rowBase r=k ∧ rowRaw r=T u v := by
  revert v u
  fin_cases k <;> decide +kernel

theorem outer_table_filter (k : Fin 4) (u v : V 4) (hv : v ⬝ᵥ u=0)
    (h4 : scalarCheck ((squaredRaw k * T u v)^4))
    (h20 : scalarCheck ((baseRaw k * T u v)^20)) :
      ∃ r : CandidateRow, rowBase r=k ∧ rowRaw r=T u v := by
  have h (w z : V 4) (hn : normalizedU w) (hp : z ⬝ᵥ w=0)
      (he : T w z=T u v) : ∃ r : CandidateRow, rowBase r=k ∧ rowRaw r=T u v := by
    simpa only [he] using finite_filter k w z hn hp
      (by simpa only [testFour_correct,he] using h4)
      (by simpa only [testTwenty_correct,he] using h20)
  rcases sign_normalization u with hu | hu | hu
  · subst u
    have hzero : T (0:V 4) v=1 := by simp [T]
    rw [hzero,mul_one] at h4
    have hn (k : Fin 4) : ¬scalarCheck ((squaredRaw k)^4) := by
      fin_cases k <;> decide +kernel
    exact (hn k h4).elim
  · exact h u v hu hv rfl
  · apply h (-u) (-v) hu (by simp [hv])
    unfold T
    congr 1
    ext i j
    simp only [vecMulVec_apply,Pi.neg_apply,neg_mul_neg]

#print axioms outer_table_filter
end HS.AlmostSimple.TernaryRankOne.PSL43Pair
