import NT.Shared.Graffiti422.Structure

open Finset

namespace W422

def maxVertices {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  univ.filter (fun v => G.degree v = G.maxDegree)

/-- A strict comparison with n/2, written without rounding. -/
def aboveHalf {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  univ.filter (fun v => Fintype.card V < 2 * G.degree v)

/-- Official 422a: connected finite graphs of order greater than three. -/
def Conjecture422a : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    3 < Fintype.card V → G.Connected →
      idomNumber G ≤ alphaOn G (univ \ maxVertices G) +
        2 * ((G.induce (maxVertices G : Set V)).edgeFinset.card / 3)

/-- Official 422c. The complement of aboveHalf is the original set A. -/
def Conjecture422c : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    3 < Fintype.card V → G.Connected →
      idomNumber G ≤ alphaOn G (univ \ aboveHalf G) +
        2 * ((G.induce (aboveHalf G : Set V)).maxDegree / 3)

end W422
