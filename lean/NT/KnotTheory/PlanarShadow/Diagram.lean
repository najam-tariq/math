import Mathlib

namespace Kauffman

/-- One level of a three-strand braid, read from top to bottom.
The number is the left incoming position, numbered from zero. -/
inductive Level where
  | real (i label : ℕ) (positive : Bool)
  | virtual (i : ℕ)
  deriving DecidableEq, Repr

def Level.left : Level → ℕ
  | .real i _ _ | .virtual i => i

structure Visit where
  label : ℕ
  isOver : Bool
  positive : Bool
  deriving DecidableEq, Repr

def swapAdjacent (i p : ℕ) : ℕ :=
  if p = i then i + 1 else if p = i + 1 then i else p

def encounter (p : ℕ) : Level → Option Visit
  | .virtual _ => none
  | .real i j s =>
      if p = i ∨ p = i + 1 then some ⟨j, (p == i) == s, s⟩ else none

/-- Follow a strand and record its real-crossing encounters in order. -/
def trace : List Level → ℕ → ℕ × List Visit
  | [], p => (p, [])
  | l :: ls, p =>
      let (q, vs) := trace ls (swapAdjacent l.left p)
      (q, (encounter p l).toList ++ vs)

def visitOrbit (w : List Level) (k p : ℕ) : List Visit :=
  match k with
  | 0 => []
  | n + 1 => let (q, vs) := trace w p
             vs ++ visitOrbit w n q

def classical : List Level :=
  [.real 0 0 true, .real 1 1 true, .real 0 2 true, .real 1 3 false,
   .real 0 4 false, .real 1 5 false, .real 0 6 true, .real 1 7 true]

/-- The list of flanked crossings is indexed by the original labels a,…,h. -/
def flank : Level → List Level
  | .real i j s =>
      if j ∈ ([0,1,2,3,5] : List ℕ) then [.virtual i, .real i j s, .virtual i]
      else [.real i j s]
  | .virtual i => [.virtual i]

def witness : List Level := classical.flatMap flank

def diagramVisits : List Visit := visitOrbit witness 3 0

theorem braid_closure_cycles :
    (([0,1,2].map fun p => (trace classical p).1) = [2,0,1]) ∧
    (([0,1,2].map fun p => (trace witness p).1) = [2,0,1]) := by decide

theorem shadow_word :
    diagramVisits.map Visit.label = [0,1,3,4,6,7,1,2,4,5,7,0,2,3,5,6] ∧
    diagramVisits.map Visit.label = (visitOrbit classical 3 0).map Visit.label := by decide

/-- Arrows obtained by forgetting heights but using writhe to order the
two tangent directions. The positions are numbered starting at one. -/
def flatArrowCode (vs : List Visit) (labels : List ℕ) : List (ℕ × ℕ) :=
  let pos := vs.zipIdx 1
  let endpoint (j : ℕ) (tail : Bool) :=
    ((pos.find? fun (v, _) => v.label == j && ((v.isOver == v.positive) == tail)).map Prod.snd).getD 0
  labels.map fun j => (endpoint j true, endpoint j false)

theorem projected_arrows :
    flatArrowCode diagramVisits (List.range 8) =
      [(12,1), (7,2), (8,13), (3,14), (9,4), (15,10), (5,16), (6,11)] := by decide

#print axioms shadow_word
#print axioms projected_arrows

end Kauffman
