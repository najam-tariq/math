import NT.NetworkScience.DeletionOrdering.OneTypeStep
import NT.NetworkScience.DeletionOrdering.FiniteAbsence

open Finset
open scoped BigOperators Classical

namespace Newman
noncomputable section

namespace OneType

variable {A V : Type*} [Fintype A] [Fintype V]

/-- The simple graph read from a one-type configuration: parallel
edges and loops make no difference to vertex connectivity. -/
def graph (owner : A→V) (p : Pairing A) : SimpleGraph V where
  Adj u v := u≠v ∧ ∃ a, owner a=u ∧ owner (p.1 a)=v
  symm := by
    rintro u v ⟨hne,a,ha,hb⟩
    refine ⟨hne.symm,p.1 a,hb,?_⟩
    rwa [p.2.involutive]
  loopless.irrefl := fun _ h => h.1 rfl

instance (owner : A→V) (p : Pairing A) : DecidableRel (graph owner p).Adj :=
  fun _ _ => Classical.propDecidable _

lemma paired_reachable (owner : A→V) (p : Pairing A) (a : A) :
    (graph owner p).Reachable (owner a) (owner (p.1 a)) := by
  by_cases h : owner a=owner (p.1 a)
  · rw [h]
  · exact SimpleGraph.Adj.reachable (show (graph owner p).Adj (owner a) (owner (p.1 a)) from
      ⟨h,a,rfl,rfl⟩)

/-- A state stores only discovered owners and a feasible pair history.
Every unpaired stub incident to the currently explored component is
connected to all others in every feasible completion. -/
structure Queue (owner : A→V) where
  hist : History A
  seen : Finset V
  cover : covers owner hist seen
  connects : ∀ p : hist.Completion, ∀ a ∈ active owner hist seen, ∀ b ∈ active owner hist seen,
    (graph owner p.1).Reachable (owner a) (owner b)

namespace Queue

variable {owner : A→V} (Q : Queue owner)

def openStubs : Finset A := active owner Q.hist Q.seen

def remaining : Finset A := Finset.univ \ Q.hist.locked

lemma remaining_nonempty (h : Q.hist.locked.card<Fintype.card A) : Q.remaining.Nonempty := by
  apply Finset.card_pos.mp
  unfold remaining
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ]
  exact Nat.sub_pos_iff_lt.mpr h

def empty (p : Pairing A) : Queue owner where
  hist := ⟨p,∅,by simp⟩
  seen := ∅
  cover := Finset.empty_subset _
  connects := by simp [active,seenStubs]

lemma active_subset_remaining : Q.openStubs⊆Q.remaining := by
  intro a ha
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(Finset.mem_sdiff.mp ha).2⟩

def chooseOrigin (h : Q.hist.locked.card<Fintype.card A) : A :=
  if ha : Q.openStubs.Nonempty then ha.choose else (Q.remaining_nonempty h).choose

lemma chosen_free (h : Q.hist.locked.card<Fintype.card A) : Q.chooseOrigin h ∉ Q.hist.locked := by
  unfold chooseOrigin
  split
  · exact (Finset.mem_sdiff.mp (Q.active_subset_remaining (‹Q.openStubs.Nonempty›.choose_spec))).2
  · exact (Finset.mem_sdiff.mp (Q.remaining_nonempty h).choose_spec).2

/-- A query may begin a fresh component only when all previous active
stubs have been consumed. History and past pairs do not change. -/
def prepare (h : Q.hist.locked.card<Fintype.card A) : Queue owner where
  hist := Q.hist
  seen := if Q.openStubs.Nonempty then Q.seen else insert (owner (Q.chooseOrigin h)) Q.seen
  cover := by
    split
    · exact Q.cover
    · intro a ha
      have hv := (Finset.mem_filter.mp (Q.cover ha)).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_insert_of_mem hv⟩
  connects := by
    split
    · exact Q.connects
    · intro p a ha b hb
      have hn : ¬Q.openStubs.Nonempty := by assumption
      have hsame (c : A)
          (hc : c ∈ active owner Q.hist (insert (owner (Q.chooseOrigin h)) Q.seen)) :
          owner c=owner (Q.chooseOrigin h) := by
        rcases Finset.mem_insert.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hc).1).2 with hh | hh
        · exact hh
        · exact (hn ⟨c,Finset.mem_sdiff.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩,(Finset.mem_sdiff.mp hc).2⟩⟩).elim
      rw [hsame a ha,hsame b hb]

lemma chosen_active (h : Q.hist.locked.card<Fintype.card A) :
    Q.chooseOrigin h ∈ (Q.prepare h).openStubs := by
  change Q.chooseOrigin h ∈ active owner Q.hist
    (if Q.openStubs.Nonempty then Q.seen else insert (owner (Q.chooseOrigin h)) Q.seen)
  split_ifs with ha
  · simpa only [chooseOrigin,dif_pos ha] using ha.choose_spec
  · exact Finset.mem_sdiff.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_insert_self _ _⟩,Q.chosen_free h⟩

lemma prepare_seen_card (h : Q.hist.locked.card<Fintype.card A) :
    (Q.prepare h).seen.card ≤ Q.seen.card+1 := by
  change (if Q.openStubs.Nonempty then Q.seen else insert (owner (Q.chooseOrigin h)) Q.seen).card ≤ _
  split_ifs
  · omega
  · exact Finset.card_insert_le _ _

lemma prepare_active_card (h : Q.hist.locked.card<Fintype.card A) (D : ℕ)
    (hD : ∀ v, degree owner v ≤ D) :
    (Q.openStubs.card:ℝ) ≤ ((Q.prepare h).openStubs.card:ℝ) ∧
      ((Q.prepare h).openStubs.card:ℝ) ≤ (Q.openStubs.card:ℝ)+D := by
  unfold openStubs
  rw [active_card_real _ _ _ (Q.prepare h).cover,active_card_real _ _ _ Q.cover]
  have hs : (Q.prepare h).seen =
      if Q.openStubs.Nonempty then Q.seen else insert (owner (Q.chooseOrigin h)) Q.seen := rfl
  have hh : (Q.prepare h).hist=Q.hist := rfl
  rw [hs,hh]
  split_ifs with ha
  · constructor <;> linarith [(show (0:ℝ) ≤ (D:ℝ) from Nat.cast_nonneg _)]
  · rw [seenStubs_insert_card,Nat.cast_add]
    by_cases hm : owner (Q.chooseOrigin h) ∈ Q.seen
    · simp only [if_pos hm,Nat.cast_zero,add_zero]
      constructor <;> linarith [(show (0:ℝ) ≤ (D:ℝ) from Nat.cast_nonneg _)]
    · rw [if_neg hm]
      constructor <;> linarith [(show (0:ℝ) ≤ (degree owner (owner (Q.chooseOrigin h)):ℝ) from Nat.cast_nonneg _),
        (show (degree owner (owner (Q.chooseOrigin h)):ℝ) ≤ (D:ℝ) from Nat.cast_le.mpr (hD _))]

/-- After revealing a partner, the new active owners still belong to
one component. This invariant holds for every completion of the
new history, not only the witness used to record the pair. -/
def bind {a : A} (ha : a ∈ Q.openStubs) (p : Q.hist.Completion) : Queue owner where
  hist := Q.hist.reveal p a
  seen := insert (owner (Q.hist.perm p a)) Q.seen
  cover := covers_reveal owner Q.hist Q.seen p Q.cover
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).2
  connects := by
    intro q c hc d hd
    let q₀ := (Q.hist.revealEquiv p a q).1
    have he : Q.hist.perm q₀ a=Q.hist.perm p a := (Q.hist.revealEquiv p a q).2
    have hr (x : A)
        (hx : x ∈ active owner (Q.hist.reveal p a) (insert (owner (Q.hist.perm p a)) Q.seen)) :
        (graph owner q.1).Reachable (owner a) (owner x) := by
      rcases Finset.mem_insert.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2 with h | h
      · have hh := paired_reachable owner q.1 a
        change (graph owner q.1).Reachable (owner a) (owner (Q.hist.perm q₀ a)) at hh
        rwa [he,← h] at hh
      · change (graph owner q₀.1).Reachable (owner a) (owner x)
        apply Q.connects q₀ a ha x
        apply Finset.mem_sdiff.mpr
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,?_⟩
        intro hx'
        exact (Finset.mem_sdiff.mp hx).2 ((Q.hist.mem_reveal_locked p a x).mpr (Or.inr (Or.inr hx')))
    exact (hr c hc).symm.trans (hr d hd)

lemma bound_frontier_component (p : Q.hist.Completion) (D : ℕ)
    (hD : ∀ v, degree owner v ≤ D) (hactive : Q.openStubs.Nonempty) :
    ∃ v : V, Q.openStubs.card ≤ D*(FiniteGraph.component (graph owner p.1) v).card := by
  obtain ⟨a,ha⟩ := hactive
  refine ⟨owner a,?_⟩
  let C := FiniteGraph.component (graph owner p.1) (owner a)
  have hs : Q.openStubs⊆ C.biUnion (ownerStubs owner) := by
    intro b hb
    exact Finset.mem_biUnion.mpr ⟨owner b,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,Q.connects p a ha b hb⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  calc
    _ ≤ (C.biUnion (ownerStubs owner)).card := Finset.card_le_card hs
    _ ≤ ∑ v ∈ C, degree owner v := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ C, D := Finset.sum_le_sum fun v _ => hD v
    _ = _ := by rw [Finset.sum_const_nat (fun _ _ => rfl),mul_comm]

#print axioms bind
#print axioms bound_frontier_component

end Queue
end OneType
end
end Newman
