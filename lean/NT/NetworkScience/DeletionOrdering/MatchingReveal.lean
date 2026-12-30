import NT.NetworkScience.DeletionOrdering.MatchingExposure

open Finset
open scoped BigOperators Classical

namespace Newman
noncomputable section

namespace Match
namespace History

variable {A I : Type*} [Fintype A] [DecidableEq I]
  {color : A→I} {M : I→I→ℕ} (H : History color M)

/-- Revealing the queried pair extends the lock by both of its stubs.
The new reference can be any of the previously feasible completions
with that revealed partner. -/
def reveal (p : H.Completion) (a : A) : History color M where
  reference := p.1
  locked := insert (H.perm p a) (insert a H.locked)
  closed x hx := by
    change H.perm p x∈insert (H.perm p a) (insert a H.locked)
    simp only [Finset.mem_insert] at hx ⊢
    rcases hx with h | h | h
    · subst x
      exact Or.inr (Or.inl ((H.valid p).involutive a))
    · subst x
      exact Or.inl rfl
    · exact Or.inr (Or.inr (by simpa only [H.agrees p h] using H.closed x h))

lemma mem_reveal_locked (p : H.Completion) (a x : A) :
    x∈(H.reveal p a).locked ↔ x=H.perm p a ∨ x=a ∨ x∈H.locked := by
  simp [reveal]

lemma reveal_lock_growth (p : H.Completion) (a : A) :
    (H.reveal p a).locked.card ≤ H.locked.card+2 :=
  (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)

/-- Uniform conditioning on the next exact exposed pair leaves the
uniform law on the extended completions. This is a bijection, so it
also applies independently of which witness completion was picked. -/
def revealEquiv (p : H.Completion) (a : A) :
    (H.reveal p a).Completion ≃ {q : H.Completion // H.perm q a=H.perm p a} where
  toFun q := by
    let q' : H.Completion := ⟨q.1, fun x hx => by
      have hx' : x∈(H.reveal p a).locked := mem_insert_of_mem (mem_insert_of_mem hx)
      exact ((H.reveal p a).agrees q hx').trans (H.agrees p hx)⟩
    have ha : a∈(H.reveal p a).locked := mem_insert_of_mem (mem_insert_self _ _)
    exact ⟨q',(H.reveal p a).agrees q ha⟩
  invFun q := ⟨q.1.1, fun x hx => by
    change x ∈ insert (H.perm p a) (insert a H.locked) at hx
    change H.perm q.1 x=H.perm p x
    simp only [mem_insert] at hx
    rcases hx with h | h | h
    · subst x
      calc
        _ = H.perm q.1 (H.perm q.1 a) := congrArg (H.perm q.1) q.2.symm
        _ = a := (H.valid q.1).involutive a
        _ = _ := ((H.valid p).involutive a).symm
    · subst x
      exact q.2
    · rw [H.agrees q.1 h, H.agrees p h]⟩
  left_inv q := rfl
  right_inv q := rfl

theorem reveal_completions_card (p : H.Completion) (a : A) :
    Fintype.card (H.reveal p a).Completion = (H.pairCompletions a (H.perm p a)).card := by
  rw [pairCompletions,← Fintype.card_subtype]
  exact Fintype.card_congr (H.revealEquiv p a)

def badCompletions (a : A) (j : I) (bad : Finset A) : Finset H.Completion :=
  H.classCompletions a j |>.filter (fun p => H.perm p a∈bad)

lemma badCompletions_eq_sum {a : A} (ha : a∉H.locked) (j : I) (bad : Finset A) :
    (H.badCompletions a j bad).card =
      ∑ b∈H.candidates a j∩bad, (H.pairCompletions a b).card := by
  unfold badCompletions classCompletions pairCompletions
  rw [Finset.filter_filter]
  have hh := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset H.Completion) (H.candidates a j∩bad) (fun p => H.perm p a)
  simpa only [Finset.mem_inter,H.perm_mem_candidates _ ha] using hh.symm

/-- Each conditional collision or other bad-partner event is
proportional to its number of allowed labels. -/
theorem bad_partner_probability {a : A} (ha : a∉H.locked) (j : I)
    (bad : Finset A) (hn : (H.classCompletions a j).Nonempty) :
    ((H.badCompletions a j bad).card:ℝ)/(H.classCompletions a j).card =
      (((H.candidates a j)∩bad).card:ℝ)/(H.candidates a j).card := by
  obtain ⟨q,hq⟩ := hn
  let b := H.perm q a
  have hb : b∈H.candidates a j :=
    (H.perm_mem_candidates q ha).2 (Finset.mem_filter.mp hq).2
  have hq' : 0<((H.classCompletions a j).card:ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨q,hq⟩)
  have hb' : 0<((H.candidates a j).card:ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨b,hb⟩)
  apply (div_eq_div_iff hq'.ne' hb'.ne').2
  have hh :
      (H.badCompletions a j bad).card * (H.candidates a j).card =
        ((H.candidates a j)∩bad).card*(H.classCompletions a j).card := by
    rw [H.badCompletions_eq_sum ha j bad,
      Finset.sum_const_nat (fun c hc => H.pairCompletions_card_eq (Finset.mem_inter.mp hc).1 hb),
      mul_assoc,H.uniform_candidate_count ha hb]
  exact_mod_cast hh

#print axioms reveal_completions_card
#print axioms bad_partner_probability

end History
end Match

end
end Newman
