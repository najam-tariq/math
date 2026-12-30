import NT.Analysis.CrackSupport.CutListSeam

open Set
open scoped BigOperators

namespace MumfordShah
noncomputable section

theorem refitIntervalCost_self (μ : ℝ) (G : Piece) (x : ℝ) :
    refitIntervalCost μ G (x,x) = 0 := if_neg (lt_irrefl _)

theorem orderedStripLists.bounds {j n : ℕ} {c : Fin (n+1) → ℝ}
    (hc : c ∈ orderedStripLists j n) (i : Fin (n+1)) :
    c i ∈ Icc (testLeft j) (testRight j) := mem_pi.mp hc.1 i (mem_univ _)

theorem orderedStripLists.mono {j n : ℕ} {c : Fin (n+1) → ℝ}
    (hc : c ∈ orderedStripLists j n) : Monotone c := hc.2

theorem orderedStripLists.remove {j n : ℕ} {c : Fin (n+2) → ℝ}
    (hc : c ∈ orderedStripLists j (n+1)) (k : Fin (n+2)) :
    (fun i => c (k.succAbove i)) ∈ orderedStripLists j n :=
  ⟨mem_pi.mpr (fun i _ => orderedStripLists.bounds hc (k.succAbove i)),
   (orderedStripLists.mono hc).comp (Fin.strictMono_succAbove k).monotone⟩

/-- Removing the second copy of an ordinary coincident cut changes no fitted
bulk term: its middle interval has zero length, and the two endpoint values
that replace one another at the neighboring edge are equal. -/
theorem orderedStripCost_delete_equal (μ : ℝ) (j n : ℕ)
    (c : Fin (n+2) → ℝ) (k : Fin (n+1)) (hk : c k.castSucc = c k.succ) :
    orderedStripCost μ j n (fun i => c (k.succ.succAbove i)) + 2/μ =
      orderedStripCost μ j (n+1) c := by
  let W := refitIntervalCost μ (liftedTrial j)
  let E (i : Fin (n+1)) := W (c i.castSucc,c i.succ)
  have hE (i : Fin n) :
      W (c (k.succ.succAbove i.castSucc),c (k.succ.succAbove i.succ)) = E (k.succAbove i) := by
    rcases lt_trichotomy i.castSucc k with h|h|h
    · have h₁ : i.castSucc.castSucc < k.succ := by
        simp only [Fin.lt_def,Fin.val_castSucc,Fin.val_succ] at h ⊢
        omega
      have h₂ : i.succ.castSucc < k.succ := by
        simp only [Fin.lt_def,Fin.val_castSucc,Fin.val_succ] at h ⊢
        omega
      rw [Fin.succAbove_of_castSucc_lt _ _ h₁,Fin.succAbove_of_castSucc_lt _ _ h₂,
        Fin.succAbove_of_castSucc_lt _ _ h]
      dsimp only [E]
      rw [Fin.succ_castSucc]
    · have h₂ : k.succ ≤ i.succ.castSucc := by
        rw [← h,Fin.succ_castSucc]
      rw [← h,Fin.succAbove_succ_self, Fin.succAbove_castSucc_self]
      rw [Fin.succAbove_of_le_castSucc]
      · dsimp only [E]
        rw [← Fin.succ_castSucc, h, hk]
      · rwa [h]
    · have h₁ : k.succ ≤ i.castSucc.castSucc := by
        simp only [Fin.lt_def,Fin.le_def,Fin.val_castSucc,Fin.val_succ] at h ⊢
        omega
      have h₂ : k.succ ≤ i.succ.castSucc := by
        simp only [Fin.lt_def,Fin.le_def,Fin.val_castSucc,Fin.val_succ] at h ⊢
        omega
      rw [Fin.succAbove_of_le_castSucc _ _ h₁,Fin.succAbove_of_le_castSucc _ _ h₂,
        Fin.succAbove_of_le_castSucc _ _ h.le,Fin.succ_castSucc]
  have hsum : (∑ i : Fin n, W (c (k.succ.succAbove i.castSucc),c (k.succ.succAbove i.succ))) =
      ∑ i : Fin (n+1), E i := by
    have hz : E k = 0 := by
      change W (c k.castSucc,c k.succ) = 0
      rw [hk]
      exact refitIntervalCost_self _ _ _
    rw [Fin.sum_univ_succAbove E k,hz,zero_add]
    exact Finset.sum_congr rfl (fun i _ => hE i)
  have hFirst : k.succ.succAbove 0 = 0 := Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero _)
  have hLast : c (k.succ.succAbove (Fin.last n)) = c (Fin.last (n+1)) := by
    by_cases h : k.succ = Fin.last (n+1)
    · have h' : k = Fin.last n := (Fin.succ_inj).mp (h.trans (Fin.succ_last n).symm)
      rw [h,Fin.succAbove_last_apply,← Fin.succ_last,← h',hk]
    · rw [Fin.succAbove_ne_last_last h]
  change (∑ i : Fin n, W (c (k.succ.succAbove i.castSucc),c (k.succ.succAbove i.succ))) +
    W (c (k.succ.succAbove (Fin.last n)),c (k.succ.succAbove 0)+testPeriod j) +
    (2/μ)*((n:ℝ)+1) + 2/μ =
    (∑ i : Fin (n+1), E i) + W (c (Fin.last (n+1)),c 0+testPeriod j) +
    (2/μ)*(((n+1:ℕ):ℝ)+1)
  rw [hFirst,hLast,hsum]
  push_cast
  ring

/-- If both endpoints of the fundamental domain appear, they record the same
point. Delete the left copy, using translation invariance for its outgoing
edge, which becomes the new wrap edge. -/
theorem orderedStripCost_delete_seam {μ : ℝ} (hμ : 0<μ) (j n : ℕ)
    (c : Fin (n+2) → ℝ) (hc : c ∈ orderedStripLists j (n+1))
    (hL : c 0 = testLeft j) (hR : c (Fin.last (n+1)) = testRight j) :
    orderedStripCost μ j n (fun i => c i.succ) + 2/μ = orderedStripCost μ j (n+1) c := by
  let W := refitIntervalCost μ (liftedTrial j)
  let E (i : Fin (n+1)) := W (c i.castSucc,c i.succ)
  have hsum : (∑ i : Fin (n+1), E i) =
      W (testLeft j,c (0 : Fin (n+1)).succ) +
        ∑ i : Fin n, W (c i.castSucc.succ,c i.succ.succ) := by
    rw [Fin.sum_univ_succ]
    unfold E
    simp only [Fin.castSucc_zero,hL,Fin.succ_castSucc]
  have hz : W (c (Fin.last (n+1)),c 0+testPeriod j) = 0 := by
    rw [hL,hR,test_left_add_period]
    exact refitIntervalCost_self _ _ _
  have hW : W (c (Fin.last n).succ,c (0 : Fin (n+1)).succ+testPeriod j) =
      W (testLeft j,c (0 : Fin (n+1)).succ) := by
    rw [Fin.succ_last,hR,← test_left_add_period j]
    exact liftedTrial_cost_shift hμ j le_rfl (orderedStripLists.bounds hc _).2
  change (∑ i : Fin n, W (c i.castSucc.succ,c i.succ.succ)) +
    W (c (Fin.last n).succ,c (0 : Fin (n+1)).succ+testPeriod j) +
    (2/μ)*((n:ℝ)+1) + 2/μ =
    (∑ i : Fin (n+1), E i) + W (c (Fin.last (n+1)),c 0+testPeriod j) +
    (2/μ)*(((n+1:ℕ):ℝ)+1)
  rw [hsum,hz,hW]
  push_cast
  ring

/-- A true circular cut list has distinct coordinates and no duplicate copy
at the two representatives of the seam. -/
def StripTrialChoice.distinct {j : ℕ} : StripTrialChoice j → Prop
  | none => True
  | some ⟨n,⟨c,_⟩⟩ => StrictMono c ∧ c (Fin.last n) < c 0 + testPeriod j

theorem stripTrialCost_minimizer_distinct {μ : ℝ} (hμ : 0<μ) (j : ℕ)
    {p : StripTrialChoice j} (hp : ∀ q, stripTrialCost μ j p ≤ stripTrialCost μ j q) :
    p.distinct := by
  rcases p with _|⟨n,⟨c,hc⟩⟩
  · trivial
  change StrictMono c ∧ c (Fin.last n) < c 0 + testPeriod j
  cases n with
  | zero =>
    constructor
    · exact Fin.strictMono_iff_lt_succ.mpr fun i => Fin.elim0 i
    · have ht := test_left_lt_right j
      change c 0 < c 0 + testPeriod j
      unfold testPeriod
      linarith only [ht]
  | succ n =>
    have hpos : 0 < 2/μ := div_pos (by norm_num) hμ
    constructor
    · apply Fin.strictMono_iff_lt_succ.mpr
      intro k
      by_contra! hh
      have hh' := le_antisymm ((orderedStripLists.mono hc) (Fin.castSucc_le_succ k)) hh
      let q : StripTrialChoice j := some ⟨n, ⟨_,orderedStripLists.remove hc k.succ⟩⟩
      have hq := hp q
      change orderedStripCost μ j (n+1) c ≤ orderedStripCost μ j n (fun i => c (k.succ.succAbove i)) at hq
      linarith only [hq,orderedStripCost_delete_equal μ j n c k hh',hpos]
    · by_contra! hh
      have heL := (orderedStripLists.bounds hc 0).1
      have heR := (orderedStripLists.bounds hc (Fin.last (n+1))).2
      have hP := test_left_add_period j
      have hL : c 0 = testLeft j := by linarith only [hh,heL,heR,hP]
      have hR : c (Fin.last (n+1)) = testRight j := by linarith only [hh,heL,heR,hP]
      let q : StripTrialChoice j := some ⟨n, ⟨fun i => c i.succ,by
        simpa only [Fin.succAbove_zero] using orderedStripLists.remove hc 0⟩⟩
      have hq := hp q
      change orderedStripCost μ j (n+1) c ≤ orderedStripCost μ j n (fun i => c i.succ) at hq
      linarith only [hq,orderedStripCost_delete_seam hμ j n c hc hL hR,hpos]

theorem stripTrialCost_attains_distinct {μ : ℝ} (hμ : 0<μ) (j : ℕ) :
    ∃ p : StripTrialChoice j, p.distinct ∧ ∀ q, stripTrialCost μ j p ≤ stripTrialCost μ j q := by
  obtain ⟨p,hp⟩ := stripTrialCost_attains hμ j
  exact ⟨p,stripTrialCost_minimizer_distinct hμ j hp,hp⟩

#print axioms orderedStripCost_delete_equal
#print axioms orderedStripCost_delete_seam
#print axioms stripTrialCost_attains_distinct

end
end MumfordShah
