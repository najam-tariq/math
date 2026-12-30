import NT.GeometryAndTopology.TraceIndecomposability.Laurent
import NT.GeometryAndTopology.TraceIndecomposability.Trace

namespace FGTrace

variable {I : Type*} [DecidableEq I]

def coordinate (i : I) : Exponent I := fun j => if j = i then 1 else 0

def signedCoordinate (i : I) (swap : Bool) : Exponent I :=
  if swap then -coordinate i else coordinate i

/-- An edge has a traversal direction and a convention for which
diagonal entry contains the shear square root. They do not affect parity. -/
inductive Letter (I : Type*)
  | left | right | edge (i : I) (reverse swap : Bool)

noncomputable section

def matrixLetter : Letter I → Mat₂ (Laurent I)
  | .left => !![1,1;0,1]
  | .right => !![1,0;1,1]
  | .edge i _ swap =>
      let e := signedCoordinate i swap
      !![AddMonoidAlgebra.single e 1,0;0,AddMonoidAlgebra.single (-e) 1]

def letterParity : Letter I → Parity I
  | .left | .right => 0
  | .edge i _ _ => parity (coordinate i)

def pathLetter : Letter I → FreeGroup I
  | .left | .right => 1
  | .edge i reverse _ => if reverse then (FreeGroup.of i)⁻¹ else FreeGroup.of i

def matrixWord (w : List (Letter I)) : Mat₂ (Laurent I) :=
  (w.map matrixLetter).prod

def wordParity (w : List (Letter I)) : Parity I :=
  (w.map letterParity).sum

def pathWord (w : List (Letter I)) : FreeGroup I :=
  (w.map pathLetter).prod

def edgeParity : FreeGroup I →* Multiplicative (Parity I) :=
  FreeGroup.lift (fun i => Multiplicative.ofAdd (parity (coordinate i)))

theorem edgeParity_letter (l : Letter I) :
    (edgeParity (pathLetter l)).toAdd = letterParity l := by
  cases l with
  | left | right =>
    change (edgeParity (1 : FreeGroup I)).toAdd = _
    rw [map_one]
    rfl
  | edge i reverse swap =>
    cases reverse
    · simp [pathLetter, edgeParity, letterParity]
    · simp [pathLetter, edgeParity, letterParity]
      change -parity (coordinate i) = parity (coordinate i)
      have h := parity_self_add (parity (coordinate i))
      exact neg_eq_of_add_eq_zero_right h

theorem edgeParity_word (w : List (Letter I)) :
    (edgeParity (pathWord w)).toAdd = wordParity w := by
  induction w with
  | nil => change (edgeParity (1 : FreeGroup I)).toAdd = 0; rw [map_one]; rfl
  | cons l w ih =>
    change (edgeParity (pathLetter l * pathWord w)).toAdd = letterParity l + wordParity w
    rw [map_mul]
    change (edgeParity (pathLetter l)).toAdd + (edgeParity (pathWord w)).toAdd = _
    rw [edgeParity_letter, ih]

theorem matrixLetter_positive (l : Letter I) (i j : Fin 2) :
    Positive (matrixLetter l i j) := by
  cases l <;> fin_cases i <;> fin_cases j <;>
    first | exact positive_zero | exact positive_one | exact positive_single _ (by decide)

theorem parity_signed (i : I) (swap : Bool) :
    parity (signedCoordinate i swap) = parity (coordinate i) := by
  cases swap <;> simp [signedCoordinate]

theorem matrixLetter_homogeneous (l : Letter I) (i j : Fin 2) :
    Homogeneous (letterParity l) (matrixLetter l i j) := by
  cases l with
  | left | right =>
    fin_cases i <;> fin_cases j <;> first | exact homogeneous_one | exact homogeneous_zero _
  | edge k reverse swap =>
    fin_cases i <;> fin_cases j
    · change Homogeneous (parity (coordinate k)) (AddMonoidAlgebra.single (signedCoordinate k swap) 1)
      rw [← parity_signed k swap]
      exact homogeneous_single _ _
    · exact homogeneous_zero _
    · exact homogeneous_zero _
    · change Homogeneous (parity (coordinate k)) (AddMonoidAlgebra.single (-(signedCoordinate k swap)) 1)
      rw [← parity_signed k swap, ← parity_neg (signedCoordinate k swap)]
      exact homogeneous_single _ _

omit [DecidableEq I] in
theorem identity_positive (i j : Fin 2) : Positive ((1 : Mat₂ (Laurent I)) i j) := by
  fin_cases i <;> fin_cases j <;> first | exact positive_zero | exact positive_one

omit [DecidableEq I] in
theorem identity_homogeneous (i j : Fin 2) : Homogeneous 0 ((1 : Mat₂ (Laurent I)) i j) := by
  fin_cases i <;> fin_cases j <;> first | exact homogeneous_one | exact homogeneous_zero _

theorem word_positive (w : List (Letter I)) (i j : Fin 2) :
    Positive (matrixWord w i j) := by
  induction w generalizing i j with
  | nil => exact identity_positive i j
  | cons l w ih =>
    change Positive ((matrixLetter l * matrixWord w) i j)
    rw [mul_at]
    exact positive_add (positive_mul (matrixLetter_positive l i 0) (ih 0 j))
      (positive_mul (matrixLetter_positive l i 1) (ih 1 j))

theorem word_homogeneous (w : List (Letter I)) (i j : Fin 2) :
    Homogeneous (wordParity w) (matrixWord w i j) := by
  induction w generalizing i j with
  | nil => exact identity_homogeneous i j
  | cons l w ih =>
    change Homogeneous (letterParity l + wordParity w) ((matrixLetter l * matrixWord w) i j)
    rw [mul_at]
    exact homogeneous_add (homogeneous_mul (matrixLetter_homogeneous l i 0) (ih 0 j))
      (homogeneous_mul (matrixLetter_homogeneous l i 1) (ih 1 j))

theorem letter_det (l : Letter I) : (matrixLetter l).det = 1 := by
  cases l with
  | left | right => simp [matrixLetter, Matrix.det_fin_two]
  | edge i reverse swap =>
    simp [matrixLetter, Matrix.det_fin_two, AddMonoidAlgebra.single_mul_single,
      AddMonoidAlgebra.one_def]

theorem word_det (w : List (Letter I)) : (matrixWord w).det = 1 := by
  induction w with
  | nil => exact Matrix.det_one
  | cons l w ih =>
    change (matrixLetter l * matrixWord w).det = 1
    rw [Matrix.det_mul, letter_det, ih, one_mul]

omit [DecidableEq I] in
theorem positive_trace {M : Mat₂ (Laurent I)} (h : ∀ i j, Positive (M i j)) :
    Positive M.trace := by
  rw [Matrix.trace_fin_two]
  exact positive_add (h 0 0) (h 1 1)

omit [DecidableEq I] in
theorem homogeneous_trace {M : Mat₂ (Laurent I)} {p : Parity I}
    (h : ∀ i j, Homogeneous p (M i j)) : Homogeneous p M.trace := by
  rw [Matrix.trace_fin_two]
  exact homogeneous_add (h 0 0) (h 1 1)

def traceWord (w : List (Letter I)) : Laurent I := (matrixWord w).trace

theorem traceWord_positive (w : List (Letter I)) : Positive (traceWord w) :=
  positive_trace (word_positive w)

theorem traceWord_homogeneous (w : List (Letter I)) :
    Homogeneous (wordParity w) (traceWord w) :=
  homogeneous_trace (word_homogeneous w)

theorem traceWord_square_positive (w : List (Letter I)) : Positive ((traceWord w)^2 - 2) := by
  rw [show (traceWord w)^2 - 2 = (matrixWord w * matrixWord w).trace by
    rw [trace_square, word_det, mul_one]; rfl]
  apply positive_trace
  intro i j
  rw [mul_at]
  exact positive_add (positive_mul (word_positive w i 0) (word_positive w 0 j))
    (positive_mul (word_positive w i 1) (word_positive w 1 j))

theorem traceWord_square_homogeneous (w : List (Letter I)) :
    Homogeneous 0 ((traceWord w)^2 - 2) := by
  rw [show (traceWord w)^2 - 2 = (matrixWord w * matrixWord w).trace by
    rw [trace_square, word_det, mul_one]; rfl]
  rw [← parity_self_add (wordParity w)]
  apply homogeneous_trace
  intro i j
  rw [mul_at]
  exact homogeneous_add (homogeneous_mul (word_homogeneous w i 0) (word_homogeneous w 0 j))
    (homogeneous_mul (word_homogeneous w i 1) (word_homogeneous w 1 j))

theorem letter_atOnes_nonneg (l : Letter I) (i j : Fin 2) :
    0 ≤ atOnes (matrixLetter l i j) := by
  cases l <;> fin_cases i <;> fin_cases j <;> simp [matrixLetter]

theorem letter_atOnes_diag (l : Letter I) (i : Fin 2) :
    atOnes (matrixLetter l i i) = 1 := by
  cases l <;> fin_cases i <;> simp [matrixLetter]

theorem word_atOnes_nonneg (w : List (Letter I)) (i j : Fin 2) :
    0 ≤ atOnes (matrixWord w i j) := by
  induction w generalizing i j with
  | nil =>
    change 0 ≤ atOnes ((1 : Mat₂ (Laurent I)) i j)
    fin_cases i <;> fin_cases j <;> simp
  | cons l w ih =>
    change 0 ≤ atOnes ((matrixLetter l * matrixWord w) i j)
    rw [mul_at,map_add,map_mul,map_mul]
    exact add_nonneg (mul_nonneg (letter_atOnes_nonneg l i 0) (ih 0 j))
      (mul_nonneg (letter_atOnes_nonneg l i 1) (ih 1 j))

theorem word_atOnes_diag (w : List (Letter I)) (i : Fin 2) :
    1 ≤ atOnes (matrixWord w i i) := by
  induction w with
  | nil => change 1 ≤ atOnes ((1 : Mat₂ (Laurent I)) i i); simp
  | cons l w ih =>
    change 1 ≤ atOnes ((matrixLetter l * matrixWord w) i i)
    rw [mul_at,map_add,map_mul,map_mul]
    fin_cases i
    · change 1 ≤ atOnes (matrixLetter l 0 0) * atOnes (matrixWord w 0 0) +
        atOnes (matrixLetter l 0 1) * atOnes (matrixWord w 1 0)
      rw [letter_atOnes_diag,one_mul]
      exact le_add_of_le_of_nonneg ih
        (mul_nonneg (letter_atOnes_nonneg l 0 1) (word_atOnes_nonneg w 1 0))
    · change 1 ≤ atOnes (matrixLetter l 1 0) * atOnes (matrixWord w 0 1) +
        atOnes (matrixLetter l 1 1) * atOnes (matrixWord w 1 1)
      rw [letter_atOnes_diag,one_mul]
      exact le_add_of_nonneg_of_le
        (mul_nonneg (letter_atOnes_nonneg l 1 0) (word_atOnes_nonneg w 0 1)) ih

theorem traceWord_atOnes (w : List (Letter I)) : 2 ≤ atOnes (traceWord w) := by
  unfold traceWord
  rw [Matrix.trace_fin_two,map_add]
  exact add_le_add (word_atOnes_diag w 0) (word_atOnes_diag w 1)

end

end FGTrace
