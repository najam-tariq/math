import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

namespace AutonomousStrange.SeparatedExcursions

/-- A trajectory starts good, stays good at ordinary steps, and
recovers b steps after a marked step if it was good a steps before.
Separation makes that earlier point available for the recovery. -/
theorem good_of_no_recent_marks {a b n : ℕ} (hb : 0 < b)
    {good mark : ℕ→Prop} (hstart : good 0)
    (hfirst : ∀ i < n, mark i → a ≤ i)
    (hsep : ∀ i j, i < j → j < n → mark i → mark j → i+(a+b) ≤ j)
    (htrap : ∀ i < n, ¬mark i → good i → good (i+1))
    (hrecover : ∀ i, i+b ≤ n → mark i → good (i-a) → good (i+b)) :
    ∀ k ≤ n, (∀ i < k, mark i → i+b ≤ k) → good k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk hnone
    by_cases hzero : k=0
    · simpa only [hzero] using hstart
    by_cases hrec : ∃ i < k, mark i ∧ i+b=k
    · obtain ⟨i,hi,hmark,he⟩ := hrec
      have hg : good (i-a) := ih (i-a) (by omega) (by omega) (fun j hj hjm => by
        have hs := hsep j i (by omega) (by omega) hjm hmark
        omega)
      simpa only [he] using hrecover i (he.symm ▸ hk) hmark hg
    · have hk' : k-1 < n := by omega
      have hmk : ¬mark (k-1) := by
        intro hm
        have h := hnone (k-1) (by omega) hm
        exact hrec ⟨k-1,by omega,hm,by omega⟩
      have hg : good (k-1) := ih (k-1) (by omega) (by omega) (fun j hj hjm => by
        have h := hnone j (by omega) hjm
        by_contra! hn
        exact hrec ⟨j,by omega,hjm,by omega⟩)
      simpa only [show k-1+1=k by omega] using htrap _ hk' hmk hg

/-- At most one mark fits in any aligned block of the separation length. -/
theorem mark_count {D n : ℕ} (hD : 0 < D) (mark : ℕ→Prop) [DecidablePred mark]
    (hsep : ∀ i j, i < j → j < n → mark i → mark j → i+D ≤ j) :
    ((Finset.range n).filter mark).card ≤ n/D+1 := by
  let A := (Finset.range n).filter mark
  let f (i : ℕ) := i/D
  have hmap : Set.MapsTo f (↑A : Set ℕ) (↑(Finset.range (n/D+1)) : Set ℕ) := by
    intro i hi
    have hi' := (Finset.mem_filter.mp hi).1
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Finset.mem_range.mp hi').le))
  have hlt (i j : ℕ) (hi : i∈A) (hj : j∈A) (hij : i < j) : f i < f j := by
    have hi' := Finset.mem_filter.mp hi
    have hj' := Finset.mem_filter.mp hj
    have hs := hsep i j hij (Finset.mem_range.mp hj'.1) hi'.2 hj'.2
    change i+D ≤ j at hs
    have hl := Nat.div_mul_le_self i D
    have hm : (i/D+1)*D ≤ j := by
      rw [Nat.add_mul,one_mul]
      omega
    exact (Nat.le_div_iff_mul_le hD).mpr hm
  have hf : (↑A : Set ℕ).InjOn f := by
    intro i hi j hj he
    rcases lt_trichotomy i j with h | h | h
    · exact ((hlt i j hi hj h).ne he).elim
    · exact h
    · exact ((hlt j i hj hi h).ne he.symm).elim
  simpa only [Finset.card_range] using Finset.card_le_card_of_injOn f hmap hf

/-- The number of times without a guaranteed good fiber is at most
one excursion of length b per marked block. The estimate is on actual
integer times, with endpoints included exactly as stated. -/
theorem bad_time_count {a b D n : ℕ} (hb : 0 < b) (hD : a+b ≤ D)
    (good mark : ℕ→Prop) [DecidablePred good] [DecidablePred mark] (hstart : good 0)
    (hfirst : ∀ i < n, mark i → a ≤ i)
    (hsep : ∀ i j, i < j → j < n → mark i → mark j → i+D ≤ j)
    (htrap : ∀ i < n, ¬mark i → good i → good (i+1))
    (hrecover : ∀ i, i+b ≤ n → mark i → good (i-a) → good (i+b)) :
    ((Finset.range (n+1)).filter (fun k => ¬good k)).card ≤ (n/D+1)*b := by
  let A := (Finset.range n).filter mark
  let C (i : ℕ) := Finset.Ico i (i+b)
  have hcover : (Finset.range (n+1)).filter (fun k => ¬good k) ⊆ A.biUnion C := by
    intro k hk
    obtain ⟨hk,hbad⟩ := Finset.mem_filter.mp hk
    have hk' : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    by_contra hn
    apply hbad
    apply good_of_no_recent_marks hb hstart hfirst
      (fun i j hij hjn hi hj => (Nat.add_le_add_left hD i).trans (hsep i j hij hjn hi hj))
      htrap hrecover k hk'
    intro i hi him
    by_contra! hni
    exact hn (Finset.mem_biUnion.mpr ⟨i,Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (hi.trans_le hk'),him⟩,Finset.mem_Ico.mpr ⟨hi.le,hni⟩⟩)
  calc
    _ ≤ (A.biUnion C).card := Finset.card_le_card hcover
    _ ≤ ∑ i ∈ A, (C i).card := Finset.card_biUnion_le
    _ = A.card*b := by
      have hh (i : ℕ) : (C i).card=b := by
        unfold C
        rw [Nat.card_Ico]
        omega
      simp [hh,nsmul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (mark_count (by omega) mark hsep)

#print axioms good_of_no_recent_marks
#print axioms bad_time_count

end AutonomousStrange.SeparatedExcursions
