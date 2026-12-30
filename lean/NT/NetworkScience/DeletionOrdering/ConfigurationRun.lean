import NT.NetworkScience.DeletionOrdering.ConfigurationProcess

open Finset
open scoped BigOperators Classical

namespace Newman
noncomputable section
namespace OneType

open Match

namespace History

variable {A : Type*} [Fintype A]

def average (H : History A) (f : H.Completion→ℝ) : ℝ :=
  (∑ p, f p)/Fintype.card H.Completion

lemma average_le (H : History A) (f g : H.Completion→ℝ) (h : ∀ p, f p ≤ g p) :
    H.average f ≤ H.average g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun p _ => h p) (Nat.cast_nonneg _)

lemma average_const (H : History A) (c : ℝ) : H.average (fun _ => c)=c :=
  H.expectation_const c

lemma average_partition (H : History A) (a : A) (f : H.Completion→ℝ) :
    H.average f = ∑ b : A, H.pairProbability a b*
      ((∑ p ∈ H.pairCompletions a b, f p)/(H.pairCompletions a b).card) := by
  have hs : (∑ b : A, ∑ p ∈ H.pairCompletions a b, f p) = ∑ p, f p := by
    unfold Match.History.pairCompletions
    simpa using (Finset.sum_fiberwise_eq_sum_filter (Finset.univ : Finset H.Completion)
      (Finset.univ : Finset A) (fun p => H.perm p a) f)
  rw [average,← hs,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : (H.pairCompletions a b).card=0
  · have he := Finset.card_eq_zero.mp h
    simp [Match.History.pairProbability,he]
  · have h' : ((H.pairCompletions a b).card:ℝ)≠0 := Nat.cast_ne_zero.mpr h
    unfold Match.History.pairProbability
    field_simp

end History

namespace Queue

variable {A V : Type*} [Fintype A] [Fintype V] [Nonempty A] {owner : A→V}

lemma observed_legitimate (Q : Queue owner) (h : Q.hasRoom) (p : Q.hist.Completion) :
    Q.legitimate h (Q.hist.perm p (Q.origin h)) :=
  ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩

def continuationEquiv (Q : Queue owner) (h : Q.hasRoom) {b : A} (hb : Q.legitimate h b) :
    (Q.act h hb).hist.Completion ≃ {p : Q.hist.Completion // Q.hist.perm p (Q.origin h)=b} :=
  (Q.hist.revealEquiv (Q.refFor h hb) (Q.origin h)).trans
    (Equiv.subtypeEquivRight (by intro p; rw [Q.refFor_partner h hb]))

def restrict (Q : Queue owner) (h : Q.hasRoom) {b : A} (hb : Q.legitimate h b)
    (p : Q.hist.Completion) (hp : Q.hist.perm p (Q.origin h)=b) : (Q.act h hb).hist.Completion :=
  (Q.continuationEquiv h hb).symm ⟨p,hp⟩

lemma restrict_matching (Q : Queue owner) (h : Q.hasRoom) {b : A} (hb : Q.legitimate h b)
    (p : Q.hist.Completion) (hp : Q.hist.perm p (Q.origin h)=b) :
    (Q.restrict h hb p hp).1=p.1 := rfl

/-- Run the actual exploration on a single hidden full matching. The
next history is chosen from the revealed partner only; any feasible
reference matching for that history yields the same completion fiber. -/
def endFrontier : ℕ→(Q : Queue owner)→Q.hist.Completion→ℝ
  | 0, Q, _ => Q.openStubs.card
  | t+1, Q, p =>
    if hr : Q.hasRoom then
      let b := Q.hist.perm p (Q.origin hr)
      let hb := Q.observed_legitimate hr p
      endFrontier t (Q.act hr (b := b) hb) (Q.restrict hr hb p rfl)
    else Q.openStubs.card

lemma endFrontier_succ (Q : Queue owner) (t : ℕ) (h : Q.hasRoom) {b : A}
    (hb : Q.legitimate h b) (p : Q.hist.Completion) (hp : Q.hist.perm p (Q.origin h)=b) :
    endFrontier (t+1) Q p = endFrontier t (Q.act h hb) (Q.restrict h hb p hp) := by
  subst b
  exact dif_pos h

lemma continuation_card (Q : Queue owner) (h : Q.hasRoom) {b : A} (hb : Q.legitimate h b) :
    Fintype.card (Q.act h hb).hist.Completion=(Q.hist.pairCompletions (Q.origin h) b).card := by
  rw [Match.History.pairCompletions,← Fintype.card_subtype]
  exact Fintype.card_congr (Q.continuationEquiv h hb)

set_option maxHeartbeats 1000000 in
/-- Evaluating the outcome on a single uniform full matching agrees
with following the conditional branch law. This is where adaptive
history choices are tied back to the original finite ensemble. -/
theorem average_endFrontier {D : ℕ} {η : ℝ} :
    ∀ t (Q : Queue owner), Good D η t Q → ∀ g : ℝ→ℝ,
      Q.hist.average (fun p => g (endFrontier t Q p)) =
        (process owner).eval t Q (fun r => g ((Q.openStubs.card:ℝ)+r)) := by
  intro t
  induction t with
  | zero =>
    intro Q _ g
    simp only [endFrontier,Exploration.Process.eval,add_zero]
    exact Q.hist.average_const _
  | succ t ih =>
    intro Q hs g
    have hr := Q.good_hasRoom hs
    rw [Q.hist.average_partition (Q.origin hr)]
    simp only [Exploration.Process.eval,process]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : Q.legitimate hr b
    · have hsum :
          (∑ p ∈ Q.hist.pairCompletions (Q.origin hr) b, g (endFrontier (t+1) Q p)) =
            ∑ q : (Q.act hr hb).hist.Completion, g (endFrontier t (Q.act hr hb) q) := by
        rw [Finset.sum_subtype (p := fun p => Q.hist.perm p (Q.origin hr)=b) _
          (fun _ => by simp [Match.History.pairCompletions])]
        refine (Fintype.sum_equiv (Q.continuationEquiv hr hb) _ _ ?_).symm
        intro q
        let p := Q.continuationEquiv hr hb q
        have he : Q.restrict hr hb p.1 p.2=q :=
          (Q.continuationEquiv hr hb).symm_apply_apply q
        rw [endFrontier_succ Q t hr hb p.1 p.2,he]
      rw [hsum,← Q.continuation_card hr hb]
      have hp : 0<Q.branchWeight b := by
        rw [branchWeight,dif_pos hr,Match.History.pairProbability]
        exact div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr hb)) (Nat.cast_pos.mpr Fintype.card_pos)
      have hgood := Q.good_next hs b hp
      rw [next,dif_pos hr,dif_pos hb] at hgood
      rw [← History.average,ih _ hgood g,branchWeight,dif_pos hr]
      rw [reward,next,dif_pos hr,dif_pos hb]
      congr 1
      apply congrArg ((process owner).eval t (Q.act hr hb))
      funext r
      exact congrArg g (by ring)
    · have hz := Q.impossible_weight_zero hr b hb
      rw [hz,zero_mul]
      rw [branchWeight,dif_pos hr] at hz
      rw [hz,zero_mul]

/-- A large active frontier found by the run forces a large component
of the very full matching the algorithm was run on. -/
theorem endFrontier_component_bound (D : ℕ) (hD : ∀ v, degree owner v ≤ D) :
    ∀ t (Q : Queue owner) (p : Q.hist.Completion), 0<endFrontier t Q p →
      ∃ v : V, endFrontier t Q p ≤ (D:ℝ)*
        (FiniteGraph.component (graph owner p.1) v).card := by
  intro t
  induction t with
  | zero =>
    intro Q p h
    have ha : Q.openStubs.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp h)
    obtain ⟨v,hv⟩ := Q.bound_frontier_component p D hD ha
    refine ⟨v,?_⟩
    change (Q.openStubs.card:ℝ) ≤ (D:ℝ)*(FiniteGraph.component (graph owner p.1) v).card
    exact_mod_cast hv
  | succ t ih =>
    intro Q p h
    by_cases hr : Q.hasRoom
    · let hb := Q.observed_legitimate hr p
      rw [endFrontier_succ Q t hr hb p rfl] at h ⊢
      obtain ⟨v,hv⟩ := ih (Q.act hr hb) (Q.restrict hr hb p rfl) h
      rw [Q.restrict_matching hr hb p rfl] at hv
      exact ⟨v,hv⟩
    · have he : endFrontier (t+1) Q p=(Q.openStubs.card:ℝ) := dif_neg hr
      rw [he] at h ⊢
      obtain ⟨v,hv⟩ := Q.bound_frontier_component p D hD (Finset.card_pos.mp (Nat.cast_pos.mp h))
      exact ⟨v,by exact_mod_cast hv⟩

#print axioms average_endFrontier
#print axioms endFrontier_component_bound

end Queue
end OneType
end
end Newman
