import NT.Combinatorics.MincNine.Counter

namespace Minc

def digit (m : ℕ) (j : I) := (m/4^j.val)%4

abbrev Keys := I→ℕ

def initKeys : Keys := fun _=>0

def updateKeys (g : Keys) (r : Row) : Keys := fun j=>4*g j+r.val j

def Row.swap (r : Row) (a b : I) : Row :=
  ⟨Equiv.swap a b r.a,Equiv.swap a b r.b,Equiv.swap a b r.c⟩

def classOf (g : Keys) (i : I) : List I :=
  (List.finRange 9).filter fun j=>g j==g i

def pick (g : Keys) (x : I) (protectedColumns : List I) : I :=
  if x∈protectedColumns then x else
  ((classOf g x).find? fun t=> !(protectedColumns.contains t)).getD x

/-- Move occupied columns as far toward the low base-four positions
as possible within each prefix class. If a column occurs twice, it is
moved before the singly occurring one in the same class. -/
def normalize (g : Keys) (r : Row) : Row :=
  let t := if r.b=r.c then (⟨r.b,r.c,r.a⟩ : Row) else r
  let x := t.a
  let x' := pick g x []
  let t := t.swap x x'
  let y := t.b
  let y' := pick g y [x']
  let t := t.swap y y'
  let z := t.c
  let z' := pick g z [x',y']
  t.swap z z'

def fits (m : ℕ) (r : Row) : Bool :=
  decide (r.val r.a≤digit m r.a) && decide (r.val r.b≤digit m r.b) &&
  decide (r.val r.c≤digit m r.c)

def adjCols : List (I×I) :=
  (List.finRange 8).map fun j=>(j.castSucc,j.succ)

def sortedInClasses (g : Keys) (r : Row) : Bool :=
  adjCols.all fun (a,b)=>decide (g a=g b → r.val b≤r.val a)

def coreRows (k m : ℕ) (rs : List Row) : List Row :=
  if k=0 then rs.filter (fun r=>r.pack==m) else rs.filter (fits m)

def enough (rs : List Row) : Bool := decide (42≤count rs 0)

def search : ℕ→ℕ→Keys→List Row→List Row→Bool
  | 0,_,_,_,chosen => enough chosen
  | k+1,m,g,candidates,chosen =>
      let active := coreRows k m candidates
      let options := active.filter (sortedInClasses g)
      options.all fun r=>
        let next := active.filter (fun s=>decide (r.pack≤(normalize g s).pack))
        search k (m-r.pack) (updateKeys g r) next (chosen++[r])

/-- Follow an explicitly named prefix and then run an exhaustive
subsearch. A disallowed prefix is vacuous. -/
def checkPrefix : ℕ→ℕ→Keys→List Row→List Row→List Row→Bool
  | 0,_,_,_,chosen,_ => enough chosen
  | k+1,m,g,candidates,chosen,[]=>search (k+1) m g candidates chosen
  | k+1,m,g,candidates,chosen,r::rest =>
      let active := coreRows k m candidates
      let options := active.filter (sortedInClasses g)
      if r∈options then
        let next := active.filter (fun s=>decide (r.pack≤(normalize g s).pack))
        checkPrefix k (m-r.pack) (updateKeys g r) next (chosen++[r]) rest
      else true

def start : ℕ := 4^9-1

def entire : Bool := search 9 start initKeys rows []

def extremizerRows : List Row :=
  [⟨0,1,2⟩,⟨0,3,4⟩,⟨1,3,5⟩,⟨2,4,6⟩,⟨2,5,7⟩,
   ⟨3,6,7⟩,⟨4,5,8⟩,⟨1,6,8⟩,⟨0,7,8⟩]
-- Matrix entries are the multiplicities of the listed columns.

end Minc
