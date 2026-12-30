/- Frozen reference for family 055. Keep separate from the candidate import graph. -/
import NT.Shared.Graffiti422.Statement

open Finset

namespace W422.A

def q : Fin 3 → ℕ := fun _ => 2
def t : Fin 3 → ℕ := fun _ => 4
abbrev V := Vertex q t
def G : SimpleGraph V := patternGraph q t

instance : DecidableRel G.Adj := inferInstanceAs (DecidableRel (patternGraph q t).Adj)

theorem hq : ∀ i, 2 ≤ q i := by intro i; change 2 ≤ 2; decide
theorem ht : ∀ i, 0 < t i := by intro i; change 0 < 4; decide
theorem order : Fintype.card V = 32 := by decide

set_option maxRecDepth 15000 in
set_option maxHeartbeats 12000000 in
theorem degrees (v : V) : G.degree v =
    (match v with | .inl _ => 11 | .inr _ => 12) := by
  have h : ∀ x : V, (univ.filter (G.Adj x)).card =
      (match x with | .inl _ => 11 | .inr _ => 12) := by decide
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  exact h v

theorem maximumDegree : G.maxDegree = 12 := by
  refine le_antisymm (G.maxDegree_le_of_forall_degree_le _ fun v => ?_) ?_
  · cases v <;> rw [degrees] <;> norm_num
  · have h := G.degree_le_maxDegree (Sum.inr (zeroPattern hq))
    rw [degrees] at h
    exact h

theorem roomCompl : univ \ maxVertices G = roomVertices q t := by
  classical
  ext v
  cases v <;> simp [maxVertices, maximumDegree, degrees]

theorem edgesOnMax_zero : (G.induce (maxVertices G : Set V)).edgeFinset.card = 0 := by
  have hb : G.induce (maxVertices G : Set V) = ⊥ :=
    induced_bot_on_patterns (maxVertices G) (by
      intro v hv hR
      rw [← roomCompl] at hR
      exact (Finset.mem_sdiff.mp hR).2 hv)
  have he : (G.induce (maxVertices G : Set V)).edgeFinset = ∅ := by
    ext e
    simp [SimpleGraph.mem_edgeFinset, hb]
  simp [he]

theorem conjecture422a_false : ¬ Conjecture422a := by
  intro h
  have hG := h G (by rw [order]; decide) (patternGraph_connected (by decide) hq ht)
  rw [roomCompl, edgesOnMax_zero] at hG
  rw [show idomNumber G = 4 from pattern_idom_exact hq ht,
    show alphaOn G (roomVertices q t) = 3 from pattern_alpha_rooms (by decide) hq ht] at hG
  omega

#print axioms conjecture422a_false

end W422.A
