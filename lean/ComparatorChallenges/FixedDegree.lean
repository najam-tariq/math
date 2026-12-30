/- Frozen reference for family 005. Keep separate from the candidate import graph. -/
import NT.GraphAlgorithms.FixedDegree.Signing
import NT.GraphAlgorithms.FixedDegree.Example

open Finset
open scoped BigOperators

namespace FixedDegree

def TowerVertex : ℕ → Type
  | 0 => Bool × Fin 3
  | n+1 => TowerVertex n × Bool

def TowerEdge : ℕ → Type
  | 0 => Fin 3 × Fin 3
  | n+1 => TowerEdge n × Bool

instance instFintypeTowerVertex (n : ℕ) : Fintype (TowerVertex n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype (Bool × Fin 3))
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (Fintype (TowerVertex n × Bool))

instance instFintypeTowerEdge (n : ℕ) : Fintype (TowerEdge n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype (Fin 3 × Fin 3))
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (Fintype (TowerEdge n × Bool))

theorem tower_vertex_card (n : ℕ) : Fintype.card (TowerVertex n) = 6 * 2^n := by
  induction n with
  | zero =>
    change Fintype.card (Bool × Fin 3) = _
    simp
  | succ n ih =>
    change Fintype.card (TowerVertex n × Bool) = _
    rw [Fintype.card_prod, ih, pow_succ]
    simp [Nat.mul_assoc]

theorem tower_edge_card (n : ℕ) : Fintype.card (TowerEdge n) = 9 * 2^n := by
  induction n with
  | zero =>
    change Fintype.card (Fin 3 × Fin 3) = _
    simp
  | succ n ih =>
    change Fintype.card (TowerEdge n × Bool) = _
    rw [Fintype.card_prod, ih, pow_succ]
    simp [Nat.mul_assoc]

theorem tower_unbounded (n : ℕ) : n+1 ≤ Fintype.card (TowerVertex n) := by
  induction n with
  | zero => rw [tower_vertex_card]; decide
  | succ n ih =>
    rw [tower_vertex_card, pow_succ, ← Nat.mul_assoc, ← tower_vertex_card]
    omega

theorem completeBipartite_simple : completeBipartiteBase.BaseSimple := by
  constructor
  · intro e h
    have he : false = true := congrArg Prod.fst h
    cases he
  · intro e f h
    rcases Sym2.eq_iff.mp h with ⟨h₁,h₂⟩ | ⟨h₁,_⟩
    · exact Prod.ext (congrArg (fun q : Bool × Fin 3 => q.2) h₁)
        (congrArg (fun q : Bool × Fin 3 => q.2) h₂)
    · have he : false = true := congrArg Prod.fst h₁
      cases he

theorem completeBipartite_bipartite : completeBipartiteBase.BaseBipartite :=
  ⟨Prod.fst, fun _ => by change false ≠ true; decide⟩

theorem completeBipartite_upper : completeBipartiteBase.OneSided := by
  intro g hg
  let a : ℝ := g (false,0) + g (false,1) + g (false,2)
  let b : ℝ := g (true,0) + g (true,1) + g (true,2)
  have hz : b = -a := by
    simp only [Fintype.sum_prod_type] at hg
    simp [Fin.sum_univ_succ] at hg
    dsimp [a,b]
    linarith
  have hform : completeBipartiteBase.adjacencyForm g = 2*a*b := by
    simp [Network.adjacencyForm,completeBipartiteBase,Fintype.sum_prod_type,Fin.sum_univ_succ,a,b]
    ring
  have hn : 0 ≤ sqNorm g := sum_nonneg (fun _ _ => sq_nonneg _)
  have hu : 0 ≤ ramanujanUpper := by unfold ramanujanUpper; positivity
  calc
    _ = -(2*a^2) := by rw [hform,hz]; ring
    _ ≤ 0 := by nlinarith only [sq_nonneg a]
    _ ≤ _ := mul_nonneg hu hn

/-- Check the whole tower by induction, importing only the existence of
one good signing at each step. The base is the usual K₃,₃. -/
theorem cubic_tower (mss : CubicGoodSigning) (n : ℕ) :
    ∃ G : Network (TowerVertex n) (TowerEdge n),
      G.BaseSimple ∧ G.Cubic ∧ G.BaseBipartite ∧ G.OneSided := by
  induction n with
  | zero => exact ⟨completeBipartiteBase,completeBipartite_simple,completeBipartite_cubic,
      completeBipartite_bipartite,completeBipartite_upper⟩
  | succ n ih =>
    haveI : Nonempty (TowerVertex n) := Fintype.card_pos_iff.mp (by have h := tower_unbounded n; omega)
    obtain ⟨G,hs,hc,hb,hr⟩ := ih
    obtain ⟨s,h⟩ := G.good_base_signing hs hc hr mss
    exact ⟨G.twoLift s,G.twoLift_simple s hs,G.twoLift_cubic s hc,
      G.twoLift_bipartite s hb,G.twoLift_bound s hr h⟩

section Reindex

variable {V E V' E' : Type*}

def Network.reindexed (G : Network V E) (ev : V ≃ V') (ee : E ≃ E') : Network V' E' where
  tail e := ev (G.tail (ee.symm e))
  head e := ev (G.head (ee.symm e))

variable [Fintype V] [Fintype E] [Fintype V'] [Fintype E']

theorem Network.reindexed_cubic (G : Network V E) (ev : V ≃ V') (ee : E ≃ E')
    (hc : G.Cubic) : (G.reindexed ev ee).Cubic := by
  intro g
  rw [← Fintype.sum_equiv ee (fun e => g (ev (G.tail e)) + g (ev (G.head e))) _ (by simp [reindexed])]
  rw [← Fintype.sum_equiv ev (fun v => g (ev v)) _ (fun _ => rfl)]
  exact hc (g ∘ ev)

theorem Network.reindexed_gap (G : Network V E) (ev : V ≃ V') (ee : E ≃ E')
    (hg : G.BaseGap) : (G.reindexed ev ee).BaseGap := by
  intro g hz
  rw [← Fintype.sum_equiv ev (fun v => g (ev v)^2) _ (fun _ => rfl)]
  unfold Network.baseEnergy
  rw [← Fintype.sum_equiv ee (fun e => (g (ev (G.head e)) - g (ev (G.tail e)))^2) _
    (by simp [reindexed])]
  apply hg (g ∘ ev)
  exact (Fintype.sum_equiv ev (g ∘ ev) g (fun _ => rfl)).trans hz

end Reindex

theorem unbounded_from_good_signings (mss : CubicGoodSigning) : UnboundedBaseFamily := by
  intro m
  obtain ⟨G,_,hc,_,hr⟩ := cubic_tower mss m
  let n := Fintype.card (TowerVertex m) - 1
  let k := Fintype.card (TowerEdge m)
  have hu := tower_unbounded m
  have hn : n+1 = Fintype.card (TowerVertex m) := by dsimp [n]; omega
  let ev : TowerVertex m ≃ Fin (n+1) := Fintype.equivOfCardEq (by rw [Fintype.card_fin,hn])
  let ee : TowerEdge m ≃ Fin k := Fintype.equivFin _
  have hg : G.BaseGap := G.baseGap_of_adjacency hc hr
  exact ⟨n,k,G.reindexed ev ee,by omega,G.reindexed_cubic ev ee hc,G.reindexed_gap ev ee hg⟩

/-- The exact orders, edge counts, and weighted clique comparison in
the counterexample family. In particular the defect is uniform in height. -/
theorem counterexamples_at_every_height (mss : CubicGoodSigning) (n : ℕ) :
    ∃ G : Network (TowerVertex n) (TowerEdge n),
      G.baseGraph.Connected ∧
      Fintype.card (VertexOf (TowerVertex n) (TowerEdge n)) = 8997 * 2^n ∧
      Nat.card G.graph.edgeSet = 9000 * 2^n ∧
      G.graph.Connected ∧ ordinaryAverageDegree G.graph = 6000/2999 ∧
      (∀ e, 0 < G.scaledWeights e) ∧ Approximates G.graph G.scaledWeights 35792000 := by
  haveI : Nonempty (TowerVertex n) := Fintype.card_pos_iff.mp (by have h := tower_unbounded n; omega)
  obtain ⟨G,hs,hc,_,hr⟩ := cubic_tower mss n
  have hg := G.baseGap_of_adjacency hc hr
  refine ⟨G,G.baseGraph_connected hs hg,?_,?_,G.expanded_connected hc hg,
    G.ordinary_average_degree hc,G.scaled_weights_pos,G.scales_to_clique hc hg⟩
  · rw [vertex_count,tower_vertex_card,tower_edge_card]
    ring
  · rw [G.edge_count,tower_edge_card]
    ring

#print axioms counterexamples_at_every_height

theorem fixed_degree_false (mss : CubicGoodSigning) : ¬FixedDegreeConjecture :=
  conditional_fixed_degree_false (unbounded_from_good_signings mss)

#print axioms cubic_tower
#print axioms unbounded_from_good_signings
#print axioms fixed_degree_false

end FixedDegree
