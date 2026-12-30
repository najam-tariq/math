import NT.Combinatorics.MincNine.Search

namespace Minc

structure Node where
  left : ℕ
  quota : ℕ
  keys : Keys
  candidates : List Row
  chosen : List Row

def Node.run (s : Node) : Bool :=
  search s.left s.quota s.keys s.candidates s.chosen

def Node.children (s : Node) : List Node :=
  match s.left with
  | 0 => [s]
  | k+1 =>
    let eligible := coreRows k s.quota s.candidates
    (eligible.filter (sortedInClasses s.keys)).map fun r=>
      ⟨k,s.quota-r.pack,updateKeys s.keys r,
        eligible.filter (fun x=>decide (r.pack≤(normalize s.keys x).pack)),
        s.chosen++[r]⟩

theorem Node.one_step (s : Node) : s.children.all Node.run=s.run := by
  cases s with
  | mk k m g candidates chosen =>
    cases k <;> simp [Node.children,Node.run,search,List.all_map]

/-- A stage can be checked separately and its literal output passed to
the next stage. Missing or reordered states must be justified by the
checked list equality, never by an external leaf count. -/
def Node.frontier : ℕ→Node→List Node
  | 0,s => [s]
  | k+1,s => s.children.flatMap (Node.frontier k)

theorem Node.frontier_ok (k : ℕ) (s : Node) :
    (s.frontier k).all Node.run=s.run := by
  induction k generalizing s with
  | zero => simp [Node.frontier]
  | succ k ih => simp [Node.frontier,List.all_flatMap,ih,Node.one_step]

def initial : Node := ⟨9,start,initKeys,rows,[]⟩

theorem certificate_of_frontier (depth : ℕ) (actual : List Node)
    (h : initial.frontier depth=actual) (ha : actual.all Node.run=true) :
    entire=true := by
  exact (Node.frontier_ok depth initial).symm.trans (h ▸ ha)

def Node.follow : Node→List Row→Option Node
  | s,[]=>some s
  | s,r::rs=>do
    if s.left=0 then none else
      let t ← s.children.find? (fun t=>t.chosen.getLast?==some r)
      t.follow rs

/-- This test fails for a nonexistent prefix, even if a vacuous
prefix restriction would succeed. -/
def runNamedPrefix (p : List Row) : Bool :=
  match initial.follow p with
  | none=>false
  | some t=>t.run

end Minc
