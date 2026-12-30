import NT.DynamicalSystems.AutonomousAttractor.SeparatedExcursionCount

namespace AutonomousStrange.SeparatedExcursions

open Set
open scoped BigOperators

/-- A time is clear when every strictly earlier mark, at every
level, has reached its recovery time. -/
def ClearAt {ι : Type*} (mark : ι→ℕ→Prop) (R : ι→ℕ) (k : ℕ) : Prop :=
  ∀ a, ∀ i < k, mark a i → i+R a ≤ k

/-- The finite induction for any family of nested excursions.
A recovery can be used at a clear time only if its required earlier
point is also clear. This is where mixed separation enters. -/
theorem good_of_clear {ι : Type*} {n : ℕ} (mark : ι→ℕ→Prop)
    (lead R : ι→ℕ) (good : ℕ→Prop) (hR : ∀ a, 0 < R a) (hstart : good 0)
    (htrap : ∀ i < n, (∀ a, ¬mark a i) → good i → good (i+1))
    (hearlier : ∀ a i, mark a i → i+R a ≤ n →
      ClearAt mark R (i+R a) → ClearAt mark R (i-lead a))
    (hrecover : ∀ a i, mark a i → i+R a ≤ n → good (i-lead a) → good (i+R a)) :
    ∀ k ≤ n, ClearAt mark R k → good k := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk hclear
    by_cases hz : k=0
    · simpa only [hz] using hstart
    by_cases hex : ∃ a, ∃ i < k, mark a i ∧ i+R a=k
    · obtain ⟨a,i,hi,him,he⟩ := hex
      have hbound : i+R a ≤ n := he ▸ hk
      have hbefore := hearlier a i him hbound (he.symm ▸ hclear)
      have hgood := ih (i-lead a) (by omega) (by omega) hbefore
      exact he ▸ hrecover a i him hbound hgood
    · have hprev : ClearAt mark R (k-1) := by
        intro a j hj hjm
        have hf := hclear a j (by omega) hjm
        by_contra! hbad
        exact hex ⟨a,j,by omega,hjm,by omega⟩
      have hnot (a : ι) : ¬mark a (k-1) := by
        intro ha
        have hh := hclear a (k-1) (by omega) ha
        have hp := hR a
        exact hex ⟨a,k-1,by omega,ha,by omega⟩
      have hgood := ih (k-1) (by omega) (by omega) hprev
      simpa only [show k-1+1=k by omega] using htrap (k-1) (by omega) hnot hgood

/-- Union bound for the exceptional times at finitely many levels.
The marks of different levels need not be separated from each other. -/
theorem bad_time_count_of_clear {ι : Type*} [Fintype ι] {n : ℕ}
    (mark : ι→ℕ→Prop) (R D : ι→ℕ) (good : ℕ→Prop)
    [DecidablePred good] [∀ a, DecidablePred (mark a)]
    (hD : ∀ a, 0 < D a)
    (hsep : ∀ a i j, i < j → j < n → mark a i → mark a j → i+D a ≤ j)
    (hgood : ∀ k ≤ n, ClearAt mark R k → good k) :
    ((Finset.range (n+1)).filter (fun k => ¬good k)).card ≤ ∑ a, (n/D a+1)*R a := by
  classical
  let A (a : ι) := (Finset.range n).filter (mark a)
  let C (a : ι) (i : ℕ) := Finset.Ico i (i+R a)
  let layer (a : ι) := (A a).biUnion (C a)
  let cover := Finset.univ.biUnion layer
  have hcover : (Finset.range (n+1)).filter (fun k => ¬good k) ⊆ cover := by
    intro k hk
    obtain ⟨hk,hbad⟩ := Finset.mem_filter.mp hk
    have hk' : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    by_contra hnot
    apply hbad
    apply hgood k hk'
    intro a i hi him
    by_contra! hni
    exact hnot (Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,Finset.mem_biUnion.mpr
      ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hi.trans_le hk'),him⟩,
        Finset.mem_Ico.mpr ⟨hi.le,hni⟩⟩⟩)
  have hbound (a : ι) : (layer a).card ≤ (n/D a+1)*R a := by
    have hlen (i : ℕ) : (C a i).card=R a := by
      unfold C
      rw [Nat.card_Ico]
      omega
    calc
      _ ≤ ∑ i ∈ A a, (C a i).card := Finset.card_biUnion_le
      _ = (A a).card*R a := by simp [hlen,nsmul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (mark_count (hD a) (mark a) (hsep a))
  exact (Finset.card_le_card hcover).trans
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun a _ => hbound a)))

#print axioms good_of_clear
#print axioms bad_time_count_of_clear

end AutonomousStrange.SeparatedExcursions
