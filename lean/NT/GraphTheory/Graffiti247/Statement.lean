import Mathlib

open Finset

namespace W247

/-- Total domination uses open neighborhoods, including at selected vertices. -/
def TotalDominates {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v, ∃ u ∈ S, G.Adj v u

/-- Ordinary paths, allowing singleton paths. The flattened list contains every
vertex exactly once. No requirement is imposed on chords. -/
def PathCover {V : Type*} (G : SimpleGraph V) (C : List (List V)) : Prop :=
  (∀ l ∈ C, l ≠ [] ∧ l.IsChain G.Adj) ∧ C.flatten.Nodup ∧
    ∀ v : V, v ∈ C.flatten

noncomputable def totalDominationNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {n : ℕ | ∃ S : Finset V, TotalDominates G S ∧ S.card = n}

noncomputable def pathCoverNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {n : ℕ | ∃ C : List (List V), PathCover G C ∧ C.length = n}

/-- Graffiti.pc 247. The two-vertex condition makes total domination well-defined
for the connected graphs in the published formulation. -/
def Conjecture247 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    2 ≤ Fintype.card V → G.Connected → (∃ d : ℕ, G.IsRegularOfDegree d) →
    2 * pathCoverNumber G ≤ totalDominationNumber G

end W247
