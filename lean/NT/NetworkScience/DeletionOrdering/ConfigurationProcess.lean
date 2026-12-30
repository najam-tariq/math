import NT.NetworkScience.DeletionOrdering.ConfigurationQueue
import NT.NetworkScience.DeletionOrdering.ExplorationDrift

open Finset
open scoped BigOperators Classical

namespace Newman
noncomputable section
namespace OneType
namespace Queue

open Exploration

variable {A V : Type*} [Fintype A] [Fintype V] [Nonempty A] {owner : A→V}

def hasRoom (Q : Queue owner) : Prop := Q.hist.locked.card<Fintype.card A

def origin (Q : Queue owner) (h : Q.hasRoom) : A := Q.chooseOrigin h

abbrev legitimate (Q : Queue owner) (h : Q.hasRoom) (b : A) : Prop :=
  (Q.hist.pairCompletions (Q.origin h) b).Nonempty

def refFor (Q : Queue owner) (h : Q.hasRoom) {b : A} (hb : Q.legitimate h b) :
    Q.hist.Completion := hb.choose

lemma refFor_partner (Q : Queue owner) (h : Q.hasRoom) {b : A} (hb : Q.legitimate h b) :
    Q.hist.perm (Q.refFor h hb) (Q.origin h)=b :=
  (Finset.mem_filter.mp hb.choose_spec).2

def act (Q : Queue owner) (h : Q.hasRoom) {b : A} (hb : Q.legitimate h b) : Queue owner :=
  (Q.prepare h).bind (Q.chosen_active h) (Q.refFor h hb)

def branchWeight (Q : Queue owner) (b : A) : ℝ :=
  if h : Q.hasRoom then Q.hist.pairProbability (Q.origin h) b
  else if b=Classical.choice (inferInstance : Nonempty A) then 1 else 0

def next (Q : Queue owner) (b : A) : Queue owner :=
  if h : Q.hasRoom then if hb : Q.legitimate h b then Q.act h hb else Q else Q

def reward (Q : Queue owner) (b : A) : ℝ :=
  ((Q.next b).openStubs.card:ℝ)-Q.openStubs.card

def process (owner : A→V) : Process (Queue owner) A where
  weight := branchWeight
  weight_nonneg Q b := by
    unfold branchWeight
    split_ifs
    all_goals first | exact Q.hist.pairProbability_nonneg _ _ | norm_num
  weight_sum Q := by
    by_cases h : Q.hasRoom
    · simpa only [branchWeight,dif_pos h] using Q.hist.pairProbability_sum_one (Q.origin h)
    · simp only [branchWeight,dif_neg h]
      simp [Finset.sum_ite_eq']
  next := next
  reward := reward

lemma impossible_weight_zero (Q : Queue owner) (h : Q.hasRoom) (b : A)
    (hb : ¬Q.legitimate h b) : Q.branchWeight b=0 := by
  have he : Q.hist.pairCompletions (Q.origin h) b=∅ := Finset.not_nonempty_iff_eq_empty.mp hb
  simp [branchWeight,h,Match.History.pairProbability,he]

lemma act_seen_card (Q : Queue owner) (h : Q.hasRoom) {b : A} (hb : Q.legitimate h b) :
    (Q.act h hb).seen.card ≤ Q.seen.card+2 :=
  (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Q.prepare_seen_card h) 1)

lemma act_lock_card (Q : Queue owner) (h : Q.hasRoom) {b : A} (hb : Q.legitimate h b) :
    (Q.act h hb).hist.locked.card=Q.hist.locked.card+2 :=
  reveal_card Q.hist (Q.refFor h hb) (Q.chosen_free h)

lemma act_reward_formula (Q : Queue owner) (h : Q.hasRoom) {b : A} (hb : Q.legitimate h b) :
    Q.reward b =
      (((Q.prepare h).openStubs.card:ℝ)-Q.openStubs.card)+
          (discoveredWeight owner (Q.prepare h).seen b-2) := by
  rw [reward,next,dif_pos h,dif_pos hb]
  have he := frontier_increment owner (Q.prepare h).hist (Q.prepare h).seen
    (Q.refFor h hb) (Q.prepare h).cover (Q.chosen_active h)
  change (((Q.act h hb).openStubs.card:ℝ)-(Q.prepare h).openStubs.card) =
      discoveredWeight owner (Q.prepare h).seen (Q.hist.perm (Q.refFor h hb) (Q.origin h))-2 at he
  rw [Q.refFor_partner h hb] at he
  linarith only [he]

lemma reward_bounded (Q : Queue owner) (D : ℕ) (hD : ∀ v, degree owner v ≤ D) (b : A) :
    |Q.reward b| ≤ 2*(D:ℝ)+2 := by
  by_cases h : Q.hasRoom
  · by_cases hb : Q.legitimate h b
    · rw [Q.act_reward_formula h hb]
      have hp := Q.prepare_active_card h D hD
      have hw₀ : 0 ≤ discoveredWeight owner (Q.prepare h).seen b := by unfold discoveredWeight; positivity
      have hw₁ : discoveredWeight owner (Q.prepare h).seen b ≤ D := by
        unfold discoveredWeight
        split
        · positivity
        · exact Nat.cast_le.mpr (hD _)
      exact abs_le.mpr ⟨by linarith only [hp.1,hw₀,Nat.cast_nonneg (α := ℝ) D],
        by linarith only [hp.2,hw₁]⟩
    · rw [reward,next,dif_pos h,dif_neg hb,sub_self,abs_zero]
      positivity
  · rw [reward,next,dif_neg h,sub_self,abs_zero]
    positivity

/-- Two vertices per query is a deterministic upper bound on the
number of new owners (one root and one partner). -/
def Good (D : ℕ) (η : ℝ) (t : ℕ) (Q : Queue owner) : Prop :=
  Q.hist.locked.card+2*t ≤ Fintype.card A ∧
    ((Q.seen.card+2*t:ℕ):ℝ)*(D:ℝ)^2 ≤ (η/2)*(Fintype.card A:ℝ)

lemma good_hasRoom (Q : Queue owner) {D t : ℕ} {η : ℝ}
    (h : Good D η (t+1) Q) : Q.hasRoom := by
  unfold hasRoom
  have hh := h.1
  omega

lemma good_next (Q : Queue owner) {D t : ℕ} {η : ℝ}
    (h : Good D η (t+1) Q) (b : A) (hw : 0<Q.branchWeight b) :
    Good D η t (Q.next b) := by
  have hr := Q.good_hasRoom h
  have hb : Q.legitimate hr b := by
    by_contra hh
    exact hw.ne' (Q.impossible_weight_zero hr b hh)
  rw [next,dif_pos hr,dif_pos hb]
  constructor
  · rw [Q.act_lock_card hr hb]
    have hh := h.1
    omega
  · apply le_trans _ h.2
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply Nat.cast_le.mpr
    have hs := Q.act_seen_card hr hb
    omega

lemma good_drift (Q : Queue owner) {D t : ℕ} {η : ℝ}
    (h : Good D η (t+1) Q) (hD : ∀ v, degree owner v ≤ D) (hη : 0<η)
    (hm : (2+η)*(Fintype.card A:ℝ) ≤ ∑ a : A, (degree owner (owner a):ℝ)) :
    η/2 ≤ ∑ b : A, Q.branchWeight b*Q.reward b := by
  have hr := Q.good_hasRoom h
  let R := Q.prepare hr
  have hseen : (R.seen.card:ℝ)*(D:ℝ)^2 ≤ (η/2)*(Fintype.card A:ℝ) := by
    apply le_trans _ h.2
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply Nat.cast_le.mpr
    have hs : R.seen.card ≤ Q.seen.card+1 := Q.prepare_seen_card hr
    omega
  have hd := positive_frontier_drift owner R.hist R.seen R.cover (Q.chosen_active hr) D hD η hη hm hseen
  apply hd.trans
  apply Finset.sum_le_sum
  intro b _
  change Q.hist.pairProbability (Q.origin hr) b*(discoveredWeight owner R.seen b-2) ≤ _
  by_cases hb : Q.legitimate hr b
  · rw [branchWeight,dif_pos hr,Q.act_reward_formula hr hb]
    apply mul_le_mul_of_nonneg_left _ (Q.hist.pairProbability_nonneg _ _)
    have hh := (Q.prepare_active_card hr D hD).1
    linarith only [hh]
  · rw [Q.impossible_weight_zero hr b hb,zero_mul]
    have hz := Q.impossible_weight_zero hr b hb
    rw [branchWeight,dif_pos hr] at hz
    rw [hz,zero_mul]

#print axioms good_drift
#print axioms good_next

end Queue
end OneType
end
end Newman
