module

public import Witness.NineMatrixCode

@[expose] public section

namespace HS.AlmostSimple

namespace NineSubgroup

def genA := NineMatrix.digits 0 1 2 0
def genB := NineMatrix.digits 1 4 0 1
def conjugatorOne := NineMatrix.digits 0 1 2 1
def conjugatorTwo := NineMatrix.digits 0 1 2 2
def conjugatorThree := NineMatrix.digits 0 4 7 0
def conjugatorOneInv := NineMatrix.digits 1 2 1 0
def conjugatorTwoInv := NineMatrix.digits 2 2 1 0
def conjugatorThreeInv := NineMatrix.digits 0 8 5 0

structure Entry where
  matrix : NineMatrix
  word : String
  nextA : ℕ
  nextB : ℕ

/-- Sixty word representatives, with right transitions under each of
the two generators. All assertions about this table are checked below. -/
def table : List Entry := [
  ⟨NineMatrix.digits 1 0 0 1, "", 1, 2⟩,
  ⟨NineMatrix.digits 0 1 2 0, "A", 0, 3⟩,
  ⟨NineMatrix.digits 1 4 0 1, "B", 4, 5⟩,
  ⟨NineMatrix.digits 0 1 2 8, "AB", 6, 7⟩,
  ⟨NineMatrix.digits 4 2 1 0, "BA", 2, 8⟩,
  ⟨NineMatrix.digits 1 8 0 1, "BB", 9, 0⟩,
  ⟨NineMatrix.digits 1 0 8 1, "ABA", 3, 10⟩,
  ⟨NineMatrix.digits 0 1 2 4, "ABB", 11, 1⟩,
  ⟨NineMatrix.digits 4 8 1 4, "BAB", 12, 13⟩,
  ⟨NineMatrix.digits 4 1 2 0, "BBA", 5, 14⟩,
  ⟨NineMatrix.digits 1 4 8 4, "ABAB", 15, 16⟩,
  ⟨NineMatrix.digits 1 0 4 1, "ABBA", 7, 17⟩,
  ⟨NineMatrix.digits 4 4 8 1, "BABA", 8, 18⟩,
  ⟨NineMatrix.digits 4 5 1 8, "BABB", 19, 4⟩,
  ⟨NineMatrix.digits 4 7 2 8, "BBAB", 20, 21⟩,
  ⟨NineMatrix.digits 4 2 4 4, "ABABA", 10, 22⟩,
  ⟨NineMatrix.digits 1 8 8 7, "ABABB", 23, 6⟩,
  ⟨NineMatrix.digits 1 4 4 7, "ABBAB", 24, 25⟩,
  ⟨NineMatrix.digits 4 1 8 4, "BABAB", 25, 26⟩,
  ⟨NineMatrix.digits 5 8 8 2, "BABBA", 13, 27⟩,
  ⟨NineMatrix.digits 5 4 4 2, "BBABA", 14, 28⟩,
  ⟨NineMatrix.digits 4 4 2 4, "BBABB", 22, 9⟩,
  ⟨NineMatrix.digits 4 8 4 1, "ABABAB", 21, 29⟩,
  ⟨NineMatrix.digits 4 1 5 8, "ABABBA", 16, 30⟩,
  ⟨NineMatrix.digits 4 2 7 8, "ABBABA", 17, 31⟩,
  ⟨NineMatrix.digits 1 8 4 4, "ABBABB", 18, 11⟩,
  ⟨NineMatrix.digits 4 7 8 7, "BABABB", 32, 12⟩,
  ⟨NineMatrix.digits 5 6 8 5, "BABBAB", 33, 34⟩,
  ⟨NineMatrix.digits 5 5 4 8, "BBABAB", 34, 35⟩,
  ⟨NineMatrix.digits 4 5 4 7, "ABABABB", 36, 15⟩,
  ⟨NineMatrix.digits 4 7 5 6, "ABABBAB", 37, 38⟩,
  ⟨NineMatrix.digits 4 8 7 7, "ABBABAB", 38, 39⟩,
  ⟨NineMatrix.digits 5 4 5 8, "BABABBA", 26, 40⟩,
  ⟨NineMatrix.digits 3 5 7 8, "BABBABA", 27, 41⟩,
  ⟨NineMatrix.digits 5 7 8 8, "BABBABB", 28, 19⟩,
  ⟨NineMatrix.digits 5 3 4 5, "BBABABB", 42, 20⟩,
  ⟨NineMatrix.digits 5 8 7 8, "ABABABBA", 29, 43⟩,
  ⟨NineMatrix.digits 5 4 3 5, "ABABBABA", 30, 44⟩,
  ⟨NineMatrix.digits 4 4 5 7, "ABABBABB", 31, 23⟩,
  ⟨NineMatrix.digits 4 5 7 6, "ABBABABB", 45, 24⟩,
  ⟨NineMatrix.digits 5 5 5 6, "BABABBAB", 46, 47⟩,
  ⟨NineMatrix.digits 3 7 7 7, "BABBABAB", 47, 48⟩,
  ⟨NineMatrix.digits 3 7 5 8, "BBABABBA", 35, 49⟩,
  ⟨NineMatrix.digits 5 6 7 7, "ABABABBAB", 50, 51⟩,
  ⟨NineMatrix.digits 5 5 3 7, "ABABBABAB", 51, 52⟩,
  ⟨NineMatrix.digits 5 8 6 5, "ABBABABBA", 39, 53⟩,
  ⟨NineMatrix.digits 5 7 6 7, "BABABBABA", 40, 45⟩,
  ⟨NineMatrix.digits 5 3 5 7, "BABABBABB", 41, 32⟩,
  ⟨NineMatrix.digits 3 0 7 6, "BABBABABB", 54, 33⟩,
  ⟨NineMatrix.digits 3 0 5 6, "BBABABBAB", 55, 50⟩,
  ⟨NineMatrix.digits 3 5 5 7, "ABABABBABA", 43, 42⟩,
  ⟨NineMatrix.digits 5 7 7 6, "ABABABBABB", 44, 36⟩,
  ⟨NineMatrix.digits 5 3 3 0, "ABABBABABB", 56, 37⟩,
  ⟨NineMatrix.digits 5 6 6 0, "ABBABABBAB", 57, 46⟩,
  ⟨NineMatrix.digits 0 3 3 7, "BABBABABBA", 48, 58⟩,
  ⟨NineMatrix.digits 0 3 3 5, "BBABABBABA", 49, 54⟩,
  ⟨NineMatrix.digits 3 7 0 6, "ABABBABABBA", 52, 59⟩,
  ⟨NineMatrix.digits 3 5 0 6, "ABBABABBABA", 53, 56⟩,
  ⟨NineMatrix.digits 0 3 3 0, "BABBABABBAB", 59, 55⟩,
  ⟨NineMatrix.digits 3 0 0 6, "ABABBABABBAB", 58, 57⟩,
]

def wordMatrix : List Char → NineMatrix
  | [] => NineMatrix.one
  | c::cs => (if c = 'A' then genA else genB).mul (wordMatrix cs)

def Entry.validCheck (e : Entry) : Prop :=
  e.matrix.Valid ∧ (wordMatrix e.word.toList).Same e.matrix ∧
    ((table[e.nextA]?).any (fun u => decide ((e.matrix.mul genA).Same u.matrix))) = true ∧
    ((table[e.nextB]?).any (fun u => decide ((e.matrix.mul genB).Same u.matrix))) = true

instance (e : Entry) : Decidable e.validCheck := by unfold Entry.validCheck; infer_instance

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
theorem table_checked (e : Entry) (he : e ∈ table) : e.validCheck := by
  have h : (table.all fun r => decide r.validCheck) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h e he)

def coeffKey (v : NineCoeff) : ℕ :=
  v.1.val + 3*v.2.val

def matrixKey (m : NineMatrix) : ℕ :=
  729*coeffKey m.a + 81*coeffKey m.b + 9*coeffKey m.c + coeffKey m.d

def projectiveKey (m : NineMatrix) : ℕ := min (matrixKey m) (matrixKey m.neg)

theorem projectiveKey_same {a b : NineMatrix} (h : a.Same b) :
    projectiveKey a = projectiveKey b := by
  rcases h with rfl|rfl
  · rfl
  · have h : a.neg.neg=a := by
      cases a
      simp [NineMatrix.neg,NineCoeff.neg]
    rw [projectiveKey,projectiveKey,h,min_comm]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
theorem table_keys_nodup : (table.map (fun e => projectiveKey e.matrix)).Nodup := by
  decide +kernel

theorem table_length : table.length = 60 := by decide +kernel

def represented (m : NineMatrix) : Bool :=
  table.any (fun e => decide (m.Same e.matrix))

def conjugate (g gi m : NineMatrix) : NineMatrix := (g.mul m).mul gi

def survives (m : NineMatrix) : Bool :=
  represented (conjugate conjugatorOne conjugatorOneInv m) &&
    represented (conjugate conjugatorTwo conjugatorTwoInv m) &&
    represented (conjugate conjugatorThree conjugatorThreeInv m)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
theorem table_core_checked (e : Entry) (he : e ∈ table) (h : survives e.matrix = true) :
    e.matrix.Same NineMatrix.one := by
  have hb : (table.all fun r => decide (survives r.matrix = true → r.matrix.Same NineMatrix.one)) =
      true := by decide +kernel
  exact (of_decide_eq_true (List.all_eq_true.mp hb e he)) h

#print axioms table_checked
#print axioms table_keys_nodup
#print axioms table_core_checked

end NineSubgroup
end HS.AlmostSimple
