/- Frozen reference for family 041. Keep separate from the candidate import graph. -/
import NT.NetworkScience.IsolatedCenter.LocalFlow
import NT.NetworkScience.IsolatedCenter.Centering
import Mathlib.Topology.Order.IntermediateValue

namespace Flock

open Set
open scoped Topology

noncomputable section

theorem stays_in_board {lam bound T : ℝ} (hT : 0 ≤ T)
    (hboundary : ∀ q, Board q → ¬ BoardInner q → bound ≤ publishedU lam q)
    {s : ℝ→State} (hs : ContinuousOn s (Icc 0 T))
    (hH : AntitoneOn (fun t=>Hamiltonian lam (s t)) (Icc 0 T))
    (hstart : BoardInner (s 0).1) (hlow : Hamiltonian lam (s 0) < bound) :
    ∀ t ∈ Icc (0:ℝ) T, BoardInner (s t).1 := by
  let u := {x : State | BoardInner x.1}
  let v := {x : State | Board x.1}
  let trace := s '' Icc 0 T
  have hu : IsOpen u := boardInner_open.preimage continuous_fst
  have hv : IsClosed v := board_closed.preimage continuous_fst
  have hcv : closure u ⊆ v := closure_minimal (fun x hc=>boardInner_board hc) hv
  have hAt : closure u∩trace ⊆ u := by
    rintro _ ⟨hc,a,ha,rfl⟩
    have hb : Board (s a).1 := hcv hc
    by_contra hn
    have hg := hboundary (s a).1 hb hn
    have hh := (hH (show (0:ℝ)∈Icc 0 T from ⟨le_rfl,hT⟩) ha ha.1).trans_lt hlow
    have hp : publishedU lam (s a).1 ≤ Hamiltonian lam (s a) := by
      unfold Hamiltonian
      linarith [J_nonneg (s a).2]
    exact (not_lt_of_ge hg) (hp.trans_lt hh)
  have hint : (trace∩u).Nonempty := ⟨s 0,⟨0,⟨le_rfl,hT⟩,rfl⟩,hstart⟩
  have hpc : IsPreconnected trace := isPreconnected_Icc.image s hs
  have hsub : trace ⊆ u := hpc.subset_of_closure_inter_subset hu hint hAt
  exact fun t ht=>hsub ⟨t,ht,rfl⟩

/-- At every positive feedback up to the explicit value in the archive,
the exact source system has a centered local minimum with two components.
The relatively open set of centered starts is obtained by intersecting U
with the centered state space. Every point of U admits a local solution,
and every solution stays disconnected throughout its forward interval. -/
theorem disconnected_local_minimum_and_open_basin {lam c₂ : ℝ}
    (hpos : 0 < lam) (hupper : lam ≤ feedback) (h₂ : 0 < c₂) :
    ∃ (q : Config) (U : Set State), PositionalWitness lam q ∧ Function.Injective q ∧
      IsOpen U ∧ (q,0) ∈ U ∧ CenteredState (q,0) ∧
      (∀ x ∈ U, ∃ T > (0:ℝ), ∃ s : ℝ→State, s 0=x ∧ StructuralSegment lam c₂ T s) ∧
      ∀ (T : ℝ) (s : ℝ→State), 0 ≤ T → StructuralSegment lam c₂ T s → s 0 ∈ U →
        ∀ t ∈ Icc (0:ℝ) T, TwoComponents (s t).1 ∧ (CenteredState (s 0) → CenteredState (s t)) := by
  obtain ⟨q,hq,hInner,hMin,hE⟩ := ref_minimum_on_board hpos hupper
  obtain ⟨gain,hgain,hborder⟩ := positive_boundary_separation hpos hE hMin
  let bound := publishedU lam q+gain
  let U := {x : State | BoardInner x.1 ∧ Hamiltonian lam x < bound}
  have hU : IsOpen U := (boardInner_open.preimage continuous_fst).inter
    (isOpen_lt (H_cont lam) continuous_const)
  have hinit : (q,(0:Config))∈U := by
    refine ⟨hInner,?_⟩
    change publishedU lam q+J (0:Config)<bound
    have hJ : J (0:Config)=0 := by simp [J]
    rw [hJ,add_zero]
    exact lt_add_of_pos_right _ hgain
  have hc : CenteredState (q,0) := ⟨hq.1,by simp [CentersAtOrigin]⟩
  refine ⟨q,U,hq,board_distinct (boardInner_board hInner),hU,hinit,hc,fun _ hx=>model_initial_flow lam c₂ hx.1,?_⟩
  intro T s hT hs h₀ t ht
  refine ⟨board_twoComponents (boardInner_board
    (stays_in_board hT hborder hs.1 (structural_segment_energy_antitone h₂.le hs) h₀.1 h₀.2 t ht)),?_⟩
  exact fun hc=>centering_preserved hpos h₂.le hT hs hc t ht

#print axioms disconnected_local_minimum_and_open_basin

end
end Flock
