import NT.GraphTheory.LoopyGames.Profile

namespace KNSV

def graph6G : List Nat := [76,63,96,64,63,98,71,92,92,102,97,65,63,83]
def graph6H : List Nat := [76,63,96,64,63,98,71,107,122,106,97,65,63,83]

/-- The order-13 graph6 short header, followed by the upper triangle
in column order, with six bits per character. -/
def decode13 (bytes : List Nat) : List Edge :=
  let cs := bytes.drop 1
  (List.range 13).flatMap fun j =>
    (List.range j).filterMap fun i =>
      let k := j*(j-1)/2+i
      let a := (cs[k/6]?.getD 0)-63
      if a.testBit (5-k%6) then some (i,j) else none

/-- Edge order for the decreasing-order forest scan. Theorem 2.2 and
Corollary 6.3 in the source permit any choice of edge order. -/
def graphG : List Edge :=
  [(3,7),(3,11),(3,9),(3,10),(6,10),(2,6),(7,9),(7,10),(7,12),(9,11),(1,9),(9,10),
   (9,12),(2,9),(8,9),(5,9),(1,8),(1,5),(2,10),(8,10),(0,10),(4,8),(0,4),(0,8)]

def graphH : List Edge :=
  [(1,5),(1,10),(1,8),(2,6),(2,10),(2,9),(5,10),(6,9),(3,10),(3,9),(3,7),(3,11),
   (9,10),(7,10),(8,10),(7,9),(9,11),(0,9),(8,9),(9,12),(7,12),(0,8),(0,4),(4,8)]

private def orderEdges (es : List Edge) : List Edge :=
  es.insertionSort (fun a b => a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2))

theorem graphG_decode : (decode13 graph6G).Perm graphG := by
  have h : orderEdges (decode13 graph6G)=orderEdges graphG := by decide +kernel
  have h₁ : (orderEdges (decode13 graph6G)).Perm (decode13 graph6G) := List.perm_insertionSort _ _
  have h₂ : (orderEdges graphG).Perm graphG := List.perm_insertionSort _ _
  exact h₁.symm.trans (h ▸ h₂)

theorem graphH_decode : (decode13 graph6H).Perm graphH := by
  have h : orderEdges (decode13 graph6H)=orderEdges graphH := by decide +kernel
  have h₁ : (orderEdges (decode13 graph6H)).Perm (decode13 graph6H) := List.perm_insertionSort _ _
  have h₂ : (orderEdges graphH).Perm graphH := List.perm_insertionSort _ _
  exact h₁.symm.trans (h ▸ h₂)

def SimpleEncoding (n : Nat) (es : List Edge) : Prop :=
  es.Nodup ∧ es.Forall (fun e => e.1<e.2 ∧ e.2<n)

theorem graphG_simple : SimpleEncoding 13 graphG := by unfold SimpleEncoding; decide
theorem graphH_simple : SimpleEncoding 13 graphH := by unfold SimpleEncoding; decide
theorem graph_sizes : graphG.length=24 ∧ graphH.length=24 := by decide

#print axioms graphG_decode
#print axioms graphH_decode
#print axioms graphG_simple

end KNSV
