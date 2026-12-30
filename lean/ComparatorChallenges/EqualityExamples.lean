/- Frozen reference for family 067. Keep separate from the candidate import graph. -/
import NT.GraphTheory.EqualityExamples.Statement

namespace BasteMatchingEquality

set_option maxRecDepth 9000
set_option maxHeartbeats 8000000

abbrev Vertex := BlockVertices 4 3

def a (i : Fin 3) (j : Fin 4) : Vertex := (i, false, j)
def b (i : Fin 3) (j : Fin 4) : Vertex := (i, true, j)

def forward (u v : Vertex) : Prop :=
  u.2.1 = true ∧ v.2.1 = false ∧ u.2.2 = 0 ∧ v.2.2 = 0 ∧ v.1 = u.1 + 1

instance : DecidableRel forward := fun _ _ =>
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

def adj (u v : Vertex) : Prop :=
  deletedBlockAdj u v ∨ forward u v ∨ forward v u

instance : DecidableRel adj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _ ∨ _))

def graph : SimpleGraph Vertex where
  Adj := adj
  symm := by
    intro u v h
    unfold adj deletedBlockAdj at *
    rcases h with ⟨hi, hb, hj⟩ | h | h
    · exact Or.inl ⟨hi.symm, hb.symm, fun he => hj he.symm⟩
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  loopless := ⟨by
    intro v
    unfold adj deletedBlockAdj forward
    grind⟩

instance : DecidableRel graph.Adj := inferInstanceAs (DecidableRel adj)

theorem graph_order : Fintype.card Vertex = 24 := by decide

theorem graph_regular : graph.IsRegularOfDegree 4 := by
  change ∀ u : Vertex, graph.degree u = 4
  decide

theorem graph_connected : graph.Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable (G := graph)).mpr
  refine ⟨a 0 1, ?_⟩
  intro w
  have blockAnchor (i : Fin 3) (w : Bool × Fin 4) :
      graph.Reachable (a i 1) (i,w) := by
    rcases w with ⟨s,j⟩
    cases s
    · have hl : graph.Adj (a i 1) (b i 1) :=
        Or.inl ⟨rfl, (by decide : false ≠ true), fun h => (by decide : ¬ (1 : ℕ) = 0) h.1⟩
      have hr : graph.Adj (b i 1) (a i j) :=
        Or.inl ⟨rfl, (by decide : true ≠ false), fun h => (by decide : ¬ (1 : ℕ) = 0) h.1⟩
      exact hl.reachable.trans hr.reachable
    · exact (show graph.Adj (a i 1) (b i j) from
        Or.inl ⟨rfl, (by decide : false ≠ true), fun h => (by decide : ¬ (1 : ℕ) = 0) h.1⟩).reachable
  have step (i : Fin 3) : graph.Reachable (a i 1) (a (i + 1) 1) :=
    (blockAnchor i (true,0)).trans <|
      (show graph.Adj (b i 0) (a (i + 1) 0) from Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl,rfl⟩)).reachable.trans
        (blockAnchor (i + 1) (false,0)).symm
  have root (i : Fin 3) : graph.Reachable (a 0 1) (a i 1) := by
    fin_cases i
    · exact SimpleGraph.Reachable.rfl
    · exact step 0
    · exact (step 0).trans (step 1)
  exact (root w.1).trans (blockAnchor w.1 w.2)

theorem graph_has_odd_blocks : HasOddDeletedBlockUnion graph 4 :=
  ⟨3, ⟨1, by decide⟩, Equiv.refl _, fun _ _ h => Or.inl h⟩

/-- The ten edges in the dossier, using zero-based block indices. -/
def pairs : List (Vertex × Vertex) :=
  [(a 0 2, b 0 2), (a 0 3, b 0 3), (a 1 2, b 1 2), (a 1 3, b 1 3),
   (a 2 2, b 2 2), (a 2 3, b 2 3), (b 0 0, a 1 0), (a 0 0, b 0 1),
   (a 1 1, b 1 0), (a 2 1, b 2 1)]

def mate (u : Vertex) : Vertex :=
  pairs.foldr (fun (l,r) v => if u = l then r else if u = r then l else v) u

theorem mate_involutive : Function.Involutive mate := by
  change ∀ u : Vertex, mate (mate u) = u
  decide

theorem mate_edges : ∀ u, mate u ≠ u → graph.Adj u (mate u) := by decide

theorem mate_fixed_independent :
    ∀ u v, mate u = u → mate v = v → ¬ graph.Adj u v := by decide

def matching : graph.Subgraph where
  verts := {u | mate u ≠ u}
  Adj u v := mate u = v ∧ mate u ≠ u
  adj_sub h := h.1 ▸ mate_edges _ h.2
  edge_vert h := h.2
  symm := by
    intro u v h
    obtain ⟨he, hn⟩ := h
    subst v
    exact ⟨mate_involutive u, fun hf => hn ((mate_involutive u).symm.trans hf).symm⟩

theorem matching_maximal : MaximalMatching matching := by
  refine ⟨?_, ?_⟩
  · intro u hu
    exact ⟨mate u, ⟨rfl,hu⟩, fun _ hv => hv.1.symm⟩
  · intro u v hu hv
    exact mate_fixed_independent u v (not_not.mp hu) (not_not.mp hv)

theorem nonfixed_card : (Finset.univ.filter (fun u : Vertex => mate u ≠ u)).card = 20 := by decide

theorem matching_size : matchingSize matching = 10 := by
  classical
  have h : 2 * matchingSize matching = 20 := by
    rw [matchingSize_two_eq_verts matching_maximal.1]
    calc
      _ = (Finset.univ.filter (fun u : Vertex => mate u ≠ u)).card :=
        congrArg Finset.card (by ext; simp [matching])
      _ = 20 := nonfixed_card
  omega

theorem witness_rhs : RHS (Fintype.card Vertex) 4 = 11 := by
  rw [graph_order]
  norm_num [RHS]

theorem conjecture1_equality_false : ¬ EqualityConjecture := by
  intro h
  have hEq := (h graph 4 (by decide) graph_connected graph_regular).mpr graph_has_odd_blocks
  have hb := hEq.2 matching matching_maximal
  rw [witness_rhs, matching_size] at hb
  norm_num at hb

#print axioms graph_has_odd_blocks
#print axioms matching_size
#print axioms conjecture1_equality_false

end BasteMatchingEquality
