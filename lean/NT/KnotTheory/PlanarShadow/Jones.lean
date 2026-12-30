import NT.KnotTheory.PlanarShadow.Diagram

namespace Kauffman

namespace Bracket

abbrev Monomial := ℤ × ℤ
abbrev Poly := List Monomial

def coeff (p : Poly) (d : ℤ) : ℤ :=
  (p.map fun (e,c) => if e = d then c else 0).sum

/-- Combine equal exponents and omit a coefficient if it becomes zero. -/
def insert (m : Monomial) : Poly → Poly
  | [] => if m.2 = 0 then [] else [m]
  | x :: xs =>
      if m.1 = x.1 then
        if m.2 + x.2 = 0 then xs else (m.1, m.2 + x.2) :: xs
      else x :: insert m xs

@[simp] theorem coeff_cons (m : Monomial) (p : Poly) (d : ℤ) :
    coeff (m::p) d = (if m.1 = d then m.2 else 0) + coeff p d := rfl

theorem coeff_insert (m : Monomial) (p : Poly) (d : ℤ) :
    coeff (insert m p) d = (if m.1 = d then m.2 else 0) + coeff p d := by
  rcases m with ⟨e,c⟩
  induction p with
  | nil => by_cases hz : c = 0 <;> simp [insert, coeff, hz]
  | cons x xs ih =>
    rcases x with ⟨f,b⟩
    by_cases hef : e = f
    · subst f
      by_cases hd : e = d <;> by_cases hz : c + b = 0 <;>
        simp [insert, coeff, hz, hd] <;> omega
    · rw [insert, if_neg (show (e,c).1 ≠ (f,b).1 from hef), coeff_cons, coeff_cons, ih]
      ring

def normalize (p : Poly) : Poly := p.foldr insert []

theorem coeff_normalize (p : Poly) (d : ℤ) :
    coeff (normalize p) d = coeff p d := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    change coeff (insert x (normalize xs)) d =
      (if x.1 = d then x.2 else 0) + coeff xs d
    rw [coeff_insert, ih]

/-- A real crossing supplies its two indices in the cyclic traversal and its writhe.
The portions between real encounters, including all virtual intersections,
are the edges glued together by a smoothing. -/
structure Crossing where
  positive : Bool
  first : ℕ
  second : ℕ
  deriving DecidableEq, Repr

def smoothingData (vs : List Visit) (n : ℕ) : List Crossing :=
  (List.range n).filterMap fun i =>
    match vs.zipIdx.filter (fun (v,_) => v.label == i) with
    | [(v,p),(_,q)] => some ⟨v.positive,p,q⟩
    | _ => none

theorem witness_smoothing_data : smoothingData diagramVisits 8 =
    [⟨true,0,11⟩,⟨true,1,6⟩,⟨true,7,12⟩,⟨false,2,13⟩,
     ⟨false,3,8⟩,⟨false,9,14⟩,⟨true,4,15⟩,⟨true,5,10⟩] := by decide

/-- Join the components labeled at positions i and j. -/
def merge (rep : List ℕ) (i j : ℕ) : List ℕ :=
  let a := rep[i]?.getD i
  let b := rep[j]?.getD j
  if a = b then rep else rep.map fun c => if c = a then b else c

/-- The two pairs of gap edges joined at one resolution. A gap has the label
of the encounter it follows. True means cup–cap, false means parallel. -/
def joins (n : ℕ) (cap : Bool) (x : Crossing) : (ℕ × ℕ) × (ℕ × ℕ) :=
  let i := (x.first+n-1) % n
  let j := (x.second+n-1) % n
  if cap then ((i,j),(x.first,x.second)) else ((i,x.second),(x.first,j))

def components (n : ℕ) (xs : List Crossing) (s : ℕ) : List ℕ :=
  xs.zipIdx.foldl (fun rep (x,k) =>
    let ((i,j),(p,q)) := joins n (s.testBit k) x
    merge (merge rep i j) p q) (List.range n)

def circleCount (n : ℕ) (xs : List Crossing) (s : ℕ) : ℕ :=
  (components n xs s).eraseDups.length

def stateExponent (xs : List Crossing) (s : ℕ) : ℤ :=
  (xs.zipIdx.map fun (x,j) => if s.testBit j == x.positive then -1 else 1).sum

def writhe (xs : List Crossing) : ℤ :=
  (xs.map fun x => if x.positive then 1 else -1).sum

/-- The Laurent monomials of A^(state exponent) (-A²-A⁻²)^(cycles-1),
including the global factor (-A³)^(-writhe). -/
def normalizedTerms (n : ℕ) (xs : List Crossing) (s : ℕ) : Poly :=
  let k := circleCount n xs s - 1
  let e := stateExponent xs s - 3 * writhe xs
  let sign : ℤ := (-1) ^ (k + (writhe xs).natAbs)
  (List.range (k+1)).map fun (j : ℕ) =>
    (e + 2*(k : ℤ) - 4*(j : ℤ), sign * (k.choose j : ℤ))

def normalizedStateSum (n : ℕ) (xs : List Crossing) : Poly :=
  (List.range (2^xs.length)).flatMap (normalizedTerms n xs)

def witnessBracket := normalizedStateSum diagramVisits.length (smoothingData diagramVisits 8)

theorem witness_writhe : writhe (smoothingData diagramVisits 8) = 2 := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
theorem witness_state_sum : normalize witnessBracket = [(0,1)] := by
  unfold witnessBracket
  rw [witness_smoothing_data, show diagramVisits.length = 16 by decide]
  decide

theorem witness_jones (d : ℤ) :
    coeff witnessBracket d = if d = 0 then 1 else 0 := by
  rw [← coeff_normalize, witness_state_sum]
  simp [coeff, eq_comm]

#print axioms witness_jones

end Bracket

end Kauffman
