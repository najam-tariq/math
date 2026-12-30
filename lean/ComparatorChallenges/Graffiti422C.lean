/- Frozen reference for family 056. Keep separate from the candidate import graph. -/
import NT.Shared.Graffiti422.Statement

open Finset

namespace W422.C

def q (i : Fin 2) : ℕ := if i = 0 then 2 else 3
def t (i : Fin 2) : ℕ := if i = 0 then 11 else 7
abbrev V := Vertex q t
def G : SimpleGraph V := patternGraph q t

instance : DecidableRel G.Adj := inferInstanceAs (DecidableRel (patternGraph q t).Adj)

theorem hq : ∀ i, 2 ≤ q i := by intro i; fin_cases i <;> decide
theorem ht : ∀ i, 0 < t i := by intro i; fin_cases i <;> decide
theorem order : Fintype.card V = 49 := by decide

set_option maxRecDepth 19000 in
set_option maxHeartbeats 16000000 in
theorem degrees (v : V) : G.degree v =
    (match v with | .inl _ => 24 | .inr _ => 25) := by
  have h : ∀ x : V, (univ.filter (G.Adj x)).card =
      (match x with | .inl _ => 24 | .inr _ => 25) := by decide
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  exact h v

theorem roomCompl : univ \ aboveHalf G = roomVertices q t := by
  classical
  ext v
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, aboveHalf, Finset.mem_filter]
  rw [order]
  cases v <;> rw [degrees] <;> norm_num

theorem highSubgraph_degree_zero : (G.induce (aboveHalf G : Set V)).maxDegree = 0 := by
  have hb : G.induce (aboveHalf G : Set V) = ⊥ :=
    induced_bot_on_patterns (aboveHalf G) (by
      intro v hv hR
      rw [← roomCompl] at hR
      exact (Finset.mem_sdiff.mp hR).2 hv)
  apply le_antisymm ?_ (Nat.zero_le _)
  apply SimpleGraph.maxDegree_le_of_forall_degree_le
  intro v
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  have h : ∀ w, ¬ (G.induce (aboveHalf G : Set V)).Adj v w := by
    intro w
    rw [hb]
    simp
  apply Nat.le_zero.mpr
  rw [Finset.card_eq_zero]
  exact Finset.filter_eq_empty_iff.mpr fun w _ => h w

theorem conjecture422c_false : ¬ Conjecture422c := by
  intro h
  have hG := h G (by rw [order]; decide) (patternGraph_connected (by decide) hq ht)
  rw [roomCompl, highSubgraph_degree_zero] at hG
  rw [show idomNumber G = 3 from pattern_idom_exact hq ht,
    show alphaOn G (roomVertices q t) = 2 from pattern_alpha_rooms (by decide) hq ht] at hG
  omega

#print axioms conjecture422c_false

end W422.C
