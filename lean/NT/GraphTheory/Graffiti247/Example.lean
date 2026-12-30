import NT.GraphTheory.Graffiti247.Statement

open Finset

namespace W247

abbrev V := Option (Fin 4 × Fin 9)
def hub : V := none
def vertex (i : Fin 4) (j : Fin 9) : V := some (i,j)
def port (j : Fin 9) : Prop := j = 0 ∨ j = 1

instance (j : Fin 9) : Decidable (port j) := by unfold port; infer_instance

def adj : V → V → Prop
  | none, none => False
  | none, some b => port b.2
  | some a, none => port a.2
  | some a, some b => a.1 = b.1 ∧ a.2 ≠ b.2 ∧ ¬ (port a.2 ∧ port b.2)

instance adjDecidable : DecidableRel adj := by
  intro a b
  cases a <;> cases b <;> unfold adj <;> infer_instance

def exampleGraph : SimpleGraph V where
  Adj := adj
  symm := by
    intro a b h
    cases a <;> cases b <;> simp only [adj] at *
    all_goals grind
  loopless := ⟨by
    intro a
    cases a <;> simp [adj]⟩

instance : DecidableRel exampleGraph.Adj := adjDecidable

theorem example_order : Fintype.card V = 37 := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem example_regular : exampleGraph.IsRegularOfDegree 8 := by
  have h : ∀ v : V, (univ.filter (exampleGraph.Adj v)).card = 8 := by decide
  intro v
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  exact h v

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem example_connected : exampleGraph.Connected := by
  have h : ∀ v : V, v = hub ∨ exampleGraph.Adj hub v ∨
      ∃ u : V, exampleGraph.Adj hub u ∧ exampleGraph.Adj u v := by decide
  apply (SimpleGraph.connected_iff_exists_forall_reachable (G := exampleGraph)).mpr
  refine ⟨hub, fun v => ?_⟩
  rcases h v with rfl | h | ⟨u,h₁,h₂⟩
  · exact SimpleGraph.Reachable.refl _
  · exact h.reachable
  · exact h₁.reachable.trans h₂.reachable

def box : V → Option (Fin 4) := Option.map Prod.fst

theorem box_eq_of_adj {u v : V} (hu : u ≠ hub) (hv : v ≠ hub)
    (h : exampleGraph.Adj u v) : box u = box v := by
  cases u with
  | none => exact False.elim (hu rfl)
  | some a =>
    cases v with
    | none => exact False.elim (hv rfl)
    | some b =>
      exact congrArg some ((show adj (some a) (some b) from h).1)

theorem neighbor_of_nonport_box (i : Fin 4) (v : V) (h : exampleGraph.Adj (vertex i 2) v) :
    box v = some i := by
  cases v with
  | none =>
    have hn : ¬ port 2 := by decide
    exact False.elim (hn h)
  | some b =>
    exact congrArg some ((show adj (vertex i 2) (some b) from h).1.symm)

def chosenDom : Finset V := {hub, vertex 0 0, vertex 1 0, vertex 2 0, vertex 3 0}

theorem chosenDom_card : chosenDom.card = 5 := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem chosenDom_dominates : TotalDominates exampleGraph chosenDom := by
  change ∀ v : V, ∃ u ∈ chosenDom, exampleGraph.Adj v u
  decide

def blockPath (i : Fin 4) : List V :=
  [vertex i 0, vertex i 2, vertex i 3, vertex i 4, vertex i 5,
   vertex i 6, vertex i 7, vertex i 8, vertex i 1]

def chosenCover : List (List V) := [blockPath 0 ++ hub :: blockPath 1, blockPath 2, blockPath 3]

theorem chosenCover_length : chosenCover.length = 3 := rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem chosenCover_covers : PathCover exampleGraph chosenCover := by
  change (∀ l ∈ chosenCover, l ≠ [] ∧ l.IsChain exampleGraph.Adj) ∧
    chosenCover.flatten.Nodup ∧ (∀ v : V, v ∈ chosenCover.flatten)
  refine ⟨?_, ?_, ?_⟩
  · intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · decide
    rcases List.mem_cons.mp hl with rfl | hl
    · decide
    rcases List.mem_singleton.mp hl with rfl
    decide
  · decide
  · decide

#print axioms example_regular
#print axioms chosenCover_covers

end W247
