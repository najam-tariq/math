import Mathlib

open Finset

namespace W449

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Neighbors in a specified finite set. -/
def neighborsIn (S : Finset V) (v : V) : Finset V := S.filter (G.Adj v)

def highVertices : Finset V := univ.filter (fun v => 3 ≤ G.degree v)

/-- A 2-independent set induces maximum degree at most one. -/
def TwoIndependent (X : Finset V) : Prop :=
  ∀ v ∈ X, (neighborsIn G X v).card ≤ 1

def highEdges : Finset (Sym2 V) := G.edgeFinset ∩ (highVertices G).sym2

/-- The official bound, using floor(m/2), equal to ceil((m-1)/2). -/
def Written449 : Prop :=
  ∀ X : Finset V, TwoIndependent G X →
    X.card ≤ (univ \ highVertices G).card + (highEdges G).card / 2

end W449
