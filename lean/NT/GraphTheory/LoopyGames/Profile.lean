import Mathlib.Tactic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Bitwise

namespace KNSV

abbrev Edge := Nat × Nat

/-- The mask contains the currently retained vertices of a component.
The size and external activity always describe the whole component. -/
structure Block where
  vertices : Nat
  size : Nat
  activity : Nat
  deriving Repr, Inhabited, DecidableEq, Ord, BEq

abbrev State := List Block
abbrev Table := List (State × Nat)

def singleton (i : Nat) : Block := ⟨1 <<< i,1,0⟩

def initial (n : Nat) : State := (List.range n).map singleton

def Block.has (b : Block) (v : Nat) : Bool := b.vertices.testBit v

def touches (e : Edge) (b : Block) : Bool := b.has e.1 || b.has e.2
def spans (e : Edge) (b : Block) : Bool := b.has e.1 && b.has e.2

def bump (e : Edge) (b : Block) : Block :=
  if spans e b then { b with activity := b.activity+1 } else b

def aggregate (bs : State) : Block :=
  ⟨(bs.map Block.vertices).foldr Nat.lor 0, (bs.map Block.size).sum, (bs.map Block.activity).sum⟩

def contract (e : Edge) (s : State) : State :=
  aggregate (s.filter (touches e)) :: s.filter (fun b => !(touches e b))

/-- Edges are processed from largest to smallest. An edge internal to
a component is active and cannot be a forest edge. Otherwise omission
and insertion are the two possible forest histories. -/
def steps (e : Edge) (s : State) : List State :=
  if s.any (spans e) then [s.map (bump e)] else [s,contract e s]

def edgeMask (e : Edge) : Nat := (1 <<< e.1) ||| (1 <<< e.2)

def liveMask (es : List Edge) : Nat := (es.map edgeMask).foldr Nat.lor 0

def forget (mask : Nat) (s : State) : State :=
  s.map fun b => { b with vertices := b.vertices &&& mask }

def canonical (s : State) : State := s.insertionSort (fun a b => (compare a b).isLE=true)

def advance (e : Edge) (future : List Edge) (s : State) : List State :=
  (steps e s).map fun t => canonical (forget (liveMask future) t)

def exhaustive : List Edge → State → List State
  | [], s => [s]
  | e :: es, s => (steps e s).flatMap (exhaustive es)

def uKey (s : State) : List Nat × Nat :=
  ((s.map Block.size).mergeSort, (s.map Block.activity).sum)

def loopyKey (s : State) : List Nat :=
  (s.map fun b => b.size-1+b.activity).mergeSort

/-- The statistic in Corollary 6.3, equation (6.7): sizes of the
forest components and total external activity. -/
def uCoeff (n : Nat) (es : List Edge) (k : List Nat × Nat) : Nat :=
  ((exhaustive es (initial n)).filter (fun s => uKey s == k)).length

/-- The coefficient after setting the deletion variable to 1 in
Theorem 2.2, equation (2.2). -/
def normalizedLoopyCoeff (n : Nat) (es : List Edge) (k : List Nat) : Nat :=
  ((exhaustive es (initial n)).filter (fun s => loopyKey s == k)).length

def squash {K : Type*} [DecidableEq K] (rows : List (K × Nat)) : List (K × Nat) :=
  match rows with
  | [] => []
  | (s,n) :: rs =>
    match squash rs with
    | [] => [(s,n)]
    | (t,m) :: qs =>
      if s=t then (s,n+m)::qs else (s,n)::(t,m)::qs

def sortRows (rows : Table) : Table :=
  rows.mergeSort fun a b => (compare a.1 b.1).isLE

def stepTable (e : Edge) (es : List Edge) (rows : Table) : Table :=
  squash (sortRows (rows.flatMap fun (s,n) => (advance e es s).map fun t => (t,n)))

def certificateRun (es : List Edge) (rows : Table) : Table :=
  match es with
  | [] => rows
  | e::es => certificateRun es (stepTable e es rows)

def table (n : Nat) (es : List Edge) : Table := certificateRun es [(canonical (forget (liveMask es) (initial n)),1)]

def tableCount {K : Type*} [BEq K] (key : State → K) (k : K) (rows : Table) : Nat :=
  ((rows.filter (fun x => key x.1 == k)).map Prod.snd).sum

end KNSV
