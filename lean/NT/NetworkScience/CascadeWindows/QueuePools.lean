import NT.NetworkScience.CascadeWindows.QueueHistory
import NT.NetworkScience.CascadeWindows.SupercriticalDrift

open Finset SimpleGraph MeasureTheory
open scoped unitInterval ENNReal BigOperators

namespace Watts.GraphQueue

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Embed possible target labels as edges incident to one vertex.
The map is injective even before diagonal edges are removed. -/
def incidentEmbedding (v : V) : V ↪ Sym2 V where
  toFun u := s(v,u)
  inj' := by
    intro a b h
    rcases (Sym2.mk_eq_mk_iff (p:=(v,a)) (q:=(v,b))).mp h with h|h
    · exact congrArg Prod.snd h
    · exact (congrArg Prod.snd h).trans (congrArg Prod.fst h)

def poolLabels (S : GraphQueue V) (v : V) (i : Fin 3) : Finset V :=
  if i = 0 then S.blockedᶜ
  else if i = 1 then S.unqueried v ∩ S.queue
  else (S.unqueried v \ S.blockedᶜ) \ (S.unqueried v ∩ S.queue)

theorem poolLabels_zero (S : GraphQueue V) (v : V) : S.poolLabels v 0 = S.blockedᶜ := by
  simp [poolLabels]

theorem poolLabels_one (S : GraphQueue V) (v : V) :
    S.poolLabels v 1 = S.unqueried v ∩ S.queue := by
  simp [poolLabels]

theorem poolLabels_two (S : GraphQueue V) (v : V) :
    S.poolLabels v 2 = (S.unqueried v \ S.blockedᶜ) \ (S.unqueried v ∩ S.queue) := by
  simp [poolLabels]

theorem blocked_pools_union (S : GraphQueue V) (v : V) (hq : S.queue ⊆ S.blocked) :
    S.poolLabels v 1 ∪ S.poolLabels v 2 = S.unqueried v \ S.blockedᶜ := by
  rw [poolLabels_one,poolLabels_two]
  ext u
  have h (hu : u ∈ S.queue) : u ∈ S.blocked := hq hu
  simp only [mem_union, mem_sdiff,mem_inter,mem_compl,not_not]
  by_cases hu : u ∈ S.queue
  · simp [hu,h hu]
  · simp [hu]

theorem poolLabels_pairwise (S : GraphQueue V) (v : V) (hq : S.queue ⊆ S.blocked) :
    Pairwise (fun i j : Fin 3 => Disjoint (S.poolLabels v i) (S.poolLabels v j)) := by
  have h01 : Disjoint (S.poolLabels v 0) (S.poolLabels v 1) := by
    rw [poolLabels_zero,poolLabels_one]
    exact Finset.disjoint_left.mpr (fun _ h0 h1 => mem_compl.mp h0 (hq (mem_inter.mp h1).2))
  have h02 : Disjoint (S.poolLabels v 0) (S.poolLabels v 2) := by
    rw [poolLabels_zero,poolLabels_two]
    exact Finset.disjoint_left.mpr (fun _ h0 h2 => (mem_sdiff.mp (mem_sdiff.mp h2).1).2 h0)
  have h12 : Disjoint (S.poolLabels v 1) (S.poolLabels v 2) := by
    rw [poolLabels_one,poolLabels_two]
    exact Finset.disjoint_sdiff
  intro i j hne
  fin_cases i <;> fin_cases j <;>
    first | exact (hne rfl).elim | exact h01 | exact h01.symm | exact h02 | exact h02.symm | exact h12 | exact h12.symm

theorem poolLabels_cover (S : GraphQueue V) (v : V) (hq : S.queue ⊆ S.blocked)
    (hf : S.blockedᶜ ⊆ S.unqueried v) :
    S.poolLabels v 0 ∪ (S.poolLabels v 1 ∪ S.poolLabels v 2) = S.unqueried v := by
  rw [poolLabels_zero,blocked_pools_union _ _ hq]
  exact union_sdiff_of_subset hf

def poolEdges (S : GraphQueue V) (v : V) (i : Fin 3) : Finset (Sym2 V) :=
  (S.poolLabels v i).map (incidentEmbedding v)

theorem poolEdges_card (S : GraphQueue V) (v : V) (i : Fin 3) :
    (S.poolEdges v i).card = (S.poolLabels v i).card := card_map _

theorem poolEdges_card_fresh (S : GraphQueue V) (v : V) :
    (S.poolEdges v 0).card = Fintype.card V - S.blocked.card := by
  rw [poolEdges_card,poolLabels_zero,card_compl]

theorem poolEdges_card_blocked (S : GraphQueue V) (v : V) (hq : S.queue ⊆ S.blocked) :
    (S.poolEdges v 1).card + (S.poolEdges v 2).card ≤ S.blocked.card := by
  rw [poolEdges_card,poolEdges_card,←card_union_of_disjoint
    (S.poolLabels_pairwise v hq (show (1:Fin 3) ≠ 2 by decide)), blocked_pools_union _ _ hq]
  exact card_le_card (fun u hu => by
    simpa only [mem_compl,not_not] using (mem_sdiff.mp hu).2)

theorem poolEdges_pairwise (S : GraphQueue V) (v : V) (hq : S.queue ⊆ S.blocked) :
    (↑(univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint (S.poolEdges v) := by
  intro i _ j _ hij
  exact (Finset.disjoint_map _).mpr (S.poolLabels_pairwise v hq hij)

/-- Only other pending labels can conflict with the tested one. -/
theorem poolEdges_card_queue (S : GraphQueue V) (v : V) (hv : v ∈ S.queue) :
    (S.poolEdges v 1).card ≤ S.queue.card-1 := by
  rw [poolEdges_card,poolLabels_one,←card_erase_of_mem hv]
  apply card_le_card
  intro u hu
  obtain ⟨hu',hq⟩ := mem_inter.mp hu
  exact mem_erase.mpr ⟨(S.mem_unqueried v u |>.mp hu').1,hq⟩

theorem present_poolEdges_card (S : GraphQueue V) (H : SimpleGraph V)
    (v : V) (i : Fin 3) [DecidableRel H.Adj] :
    (presentAmong H (S.poolEdges v i)).card =
      ((S.poolLabels v i).filter (fun u => H.Adj v u)).card := by
  classical
  have he : presentAmong H (S.poolEdges v i) =
      ((S.poolLabels v i).filter (fun u => H.Adj v u)).map (incidentEmbedding v) := by
    ext e
    constructor
    · intro h
      obtain ⟨hh,hG⟩ := (presentAmong_spec _ _ _).mp h
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hh
      exact mem_map.mpr ⟨u,mem_filter.mpr ⟨hu,(H.mem_edgeSet).mp hG⟩,rfl⟩
    · intro h
      obtain ⟨u,hu,rfl⟩ := mem_map.mp h
      obtain ⟨hm,hG⟩ := mem_filter.mp hu
      exact (presentAmong_spec _ _ _).mpr ⟨mem_map.mpr ⟨u,hm,rfl⟩,(H.mem_edgeSet).mpr hG⟩
  rw [he,card_map]

section ValidPools

variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem poolLabels_subset_unqueried (S : GraphQueue V) (hS : S.Valid G) (v : V)
    (hv : v ∈ S.queue) (i : Fin 3) :
    S.poolLabels v i ⊆ S.unqueried v := by
  have h0 : S.poolLabels v 0 ⊆ S.unqueried v := by
    rw [poolLabels_zero]
    exact S.fresh_subset_unqueried G hS v hv
  have h1 : S.poolLabels v 1 ⊆ S.unqueried v := by
    rw [poolLabels_one]
    exact inter_subset_left
  have h2 : S.poolLabels v 2 ⊆ S.unqueried v := by
    rw [poolLabels_two]
    exact sdiff_subset.trans sdiff_subset
  fin_cases i <;> first | exact h0 | exact h1 | exact h2

theorem poolEdges_fresh_from_seen (S : GraphQueue V) (hS : S.Valid G) (v : V)
    (hv : v ∈ S.queue) (i : Fin 3) : Disjoint S.seen (S.poolEdges v i) := by
  refine Finset.disjoint_left.mpr ?_
  intro e he hp
  obtain ⟨u,hu,rfl⟩ := mem_map.mp hp
  exact ((S.mem_unqueried v u).mp (S.poolLabels_subset_unqueried G hS v hv i hu)).2 he

theorem poolEdges_non_diag (S : GraphQueue V) (hS : S.Valid G) (v : V)
    (hv : v ∈ S.queue) (i : Fin 3) :
    ∀ e ∈ S.poolEdges v i, ¬e.IsDiag := by
  intro e he
  obtain ⟨u,hu,rfl⟩ := mem_map.mp he
  have h := ((S.mem_unqueried v u).mp (S.poolLabels_subset_unqueried G hS v hv i hu)).1
  simpa only [incidentEmbedding,Function.Embedding.coeFn_mk,Sym2.mk_isDiag_iff] using h.symm

noncomputable def fullChildren (S : GraphQueue V) (φ : V → ℝ) (v : V) (K : ℕ) : ℕ := by
  classical
  let c := fun i => (presentAmong G (S.poolEdges v i)).card
  exact if c 1 = 0 ∧ c 2 = 0 ∧ c 0 ≤ K ∧ φ v ≤ cut (c 0+1) then c 0 else 0

/-- Compare the real stopped scan pointwise with a hypothetical full
scan. The full scan can remove more queued labels; it never produces
more children. Here the loss and reward are functions of just the
three newly queried counts and one fresh cutoff comparison. -/
theorem advance_queue_lower (S : GraphQueue V) (hS : S.Valid G) (φ : V → ℝ)
    (v : V) (hv : v ∈ S.queue) (K : ℕ) :
    S.queue.card-1-(presentAmong G (S.poolEdges v 1)).card + S.fullChildren G φ v K ≤
      (S.advance G φ v K).queue.card := by
  classical
  let c := fun i => (presentAmong G (S.poolEdges v i)).card
  let P := fun i => (S.poolLabels v i).filter (fun u => G.Adj v u)
  let Q := S.queue.erase v
  let H := S.hits G v K
  have hcard (i : Fin 3) : c i = (P i).card := S.present_poolEdges_card G v i
  have hl : Q ∩ H ⊆ P 1 := by
    intro u hu
    obtain ⟨hQ,hH⟩ := mem_inter.mp hu
    obtain ⟨hseen,hadj⟩ := (S.mem_hits G v u K).mp hH
    have hU := S.seen_in_unqueried G v K hseen
    change u ∈ (S.poolLabels v 1).filter _
    rw [poolLabels_one]
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨hU,(mem_erase.mp hQ).2⟩,hadj⟩
  have hLoss : S.queue.card-1-c 1 ≤ (Q \ H).card := by
    rw [←card_erase_of_mem hv,card_sdiff,inter_comm H Q,hcard 1]
    exact Nat.sub_le_sub_left (card_le_card hl) _
  let good := c 1 = 0 ∧ c 2 = 0 ∧ c 0 ≤ K ∧ φ v ≤ cut (c 0+1)
  change _ + (if good then c 0 else 0) ≤
    ((Q \ H) ∪ (if S.succeeds G φ v K then H else ∅)).card
  by_cases hg : good
  · have h1 : P 1 = ∅ := card_eq_zero.mp ((hcard 1).symm.trans hg.1)
    have h2 : P 2 = ∅ := card_eq_zero.mp ((hcard 2).symm.trans hg.2.1)
    have hex : (S.unqueried v).filter (fun u => G.Adj v u) = P 0 := by
      rw [← S.poolLabels_cover v hS.queued_blocked (S.fresh_subset_unqueried G hS v hv)]
      rw [filter_union, filter_union]
      change P 0 ∪ (P 1 ∪ P 2) = P 0
      rw [h1,h2,union_empty,union_empty]
    let ls := (S.unqueried v).sort (· ≤ ·)
    have hLen : (ls.filter (fun u => decide (G.Adj v u))).length = c 0 := by
      rw [← List.toFinset_card_of_nodup ((sort_nodup _ _).filter _),
        List.toFinset_filter,sort_toFinset]
      simpa only [decide_eq_true_eq] using (congrArg card hex).trans (hcard 0).symm
    have hFresh (x : V) (hx : x ∈ ls) (ha : decide (G.Adj v x) = true) :
        decide (x ∉ S.blocked) = true := by
      apply decide_eq_true
      have he : x ∈ (S.unqueried v).filter (fun u => G.Adj v u) :=
        mem_filter.mpr ⟨(mem_sort _).mp hx,of_decide_eq_true ha⟩
      rw [hex] at he
      exact mem_compl.mp (by simpa only [poolLabels_zero] using (mem_filter.mp he).1)
    have spec := cappedReveal_spec (fun u => decide (G.Adj v u))
      (fun u => decide (u ∉ S.blocked)) ls K
    have hp : (S.scan G v K).passed = true := spec.2.2.1.mpr
      ⟨hFresh,hLen ▸ hg.2.2.1⟩
    have hHs : H = P 0 := by
      have hs := spec.2.2.2 hp
      change (S.scan G v K).seen = ls at hs
      change ((S.scan G v K).seen.filter (fun u => decide (G.Adj v u))).toFinset = P 0
      rw [hs,List.toFinset_filter,sort_toFinset]
      simpa only [decide_eq_true_eq] using hex
    have hH : H.card = c 0 := (congrArg card hHs).trans (hcard 0).symm
    have hok : S.succeeds G φ v K := ⟨hp, by simpa only [← hH] using hg.2.2.2⟩
    rw [if_pos hg,if_pos hok,card_union_of_disjoint Finset.disjoint_sdiff.symm,hH]
    exact Nat.add_le_add_right hLoss _
  · rw [if_neg hg,Nat.add_zero]
    exact hLoss.trans (card_le_card subset_union_left)

/-- The actual post-test queue power is bounded by the scalar reward
of the full scan. Its expected value on a history cell can therefore
be computed solely from the three binomial counts and one mark. -/
theorem advance_queue_power_row (S : GraphQueue V) (hS : S.Valid G) (φ : V → ℝ)
    (v : V) (hv : v ∈ S.queue) (K : ℕ) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) :
    let c := fun i => (presentAmong G (S.poolEdges v i)).card
    s^(S.advance G φ v K).queue.card ≤ s^(S.queue.card-1) *
      ((s⁻¹)^(c 1) - (if c 1 = 0 ∧ c 2 = 0 ∧ c 0 ≤ K ∧ φ v ≤ cut (c 0+1)
        then 1-s^(c 0) else 0)) := by
  classical
  let c := fun i => (presentAmong G (S.poolEdges v i)).card
  let good := c 1 = 0 ∧ c 2 = 0 ∧ c 0 ≤ K ∧ φ v ≤ cut (c 0+1)
  let q := S.queue.card-1
  have hj : c 1 ≤ q := (card_le_card
    (fun e h => ((presentAmong_spec G _ e).mp h).1)).trans (S.poolEdges_card_queue v hv)
  change _ ≤ s^q*((s⁻¹)^(c 1)-(if good then 1-s^(c 0) else 0))
  refine (pow_le_pow_of_le_one hs.le hs' (S.advance_queue_lower G hS φ v hv K)).trans_eq ?_
  change s^(q-c 1+(if good then c 0 else 0)) = _
  by_cases hg : good
  · rw [if_pos hg,if_pos hg,hg.1,Nat.sub_zero,pow_zero,pow_add]
    ring
  · rw [if_neg hg,if_neg hg,Nat.add_zero,sub_zero,pow_sub₀ _ hs.ne' hj,inv_pow]

/-- Instantiate the history cylinder law on the three actual pools:
fresh labels, pending candidates, and other unqueried blocked labels.
No independence premise remains in this one-step probability law. -/
theorem history_pool_row_law (p : I) (L : Law) (φ : V → ℝ) (seed : V) (K n : ℕ)
    (v : V) (hv : v ∈ (visited G φ seed K n).queue) (W : Set ℝ) (b : Fin 3 → ℕ) :
    let A := historyAt G φ seed K n
    let C := A.state.poolEdges v
    markedGraphMeasure V p L
      (edgeAndCounts A.pos (A.state.seen \ A.pos) univ C b ×ˢ
        ((↑A.marked : Set V).pi (markSets A.marks) ∩ {ψ | ψ v ∈ W})) =
      markedGraphMeasure V p L A.rectangle *
        ((∏ i : Fin 3, testedMass p (C i).card (b i)) * thresholdMeasure L W) := by
  let S := visited G φ seed K n
  have hS : S.Valid G := visited_valid G φ seed K n
  exact historyAt_next_row_law G p L φ seed K n v hv W univ (S.poolEdges v) b
    (fun i _ => S.poolEdges_fresh_from_seen G hS v hv i)
    (S.poolEdges_pairwise v hS.queued_blocked)
    (fun i _ => S.poolEdges_non_diag G hS v hv i)

end ValidPools

#print axioms poolEdges_card_blocked
#print axioms present_poolEdges_card
#print axioms history_pool_row_law
#print axioms advance_queue_lower
#print axioms advance_queue_power_row

end Watts.GraphQueue
