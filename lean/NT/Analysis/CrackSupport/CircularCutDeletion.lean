import NT.Analysis.CrackSupport.UncutRotation

open Set
open scoped BigOperators

namespace MumfordShah
noncomputable section

/-- Removing an interior cut only replaces its two incident edges by their
union and saves the price of one cut. The other edges, including the wrap
edge, are unchanged. -/
theorem orderedStripCost_delete_interior (μ : ℝ) (j n : ℕ) (c : Fin (n+3) → ℝ)
    (k : Fin (n+1)) :
    let a := c k.castSucc.castSucc
    let x := c k.castSucc.succ
    let b := c k.succ.succ
    let W := refitIntervalCost μ (liftedTrial j)
    orderedStripCost μ j (n+1) (fun i => c (k.castSucc.succ.succAbove i)) -
      orderedStripCost μ j (n+2) c = W (a,b)-W (a,x)-W (x,b)-2/μ := by
  dsimp only
  let W := refitIntervalCost μ (liftedTrial j)
  let E (i : Fin (n+2)) := W (c i.castSucc,c i.succ)
  let d (i : Fin (n+2)) := c (k.castSucc.succ.succAbove i)
  let N (i : Fin (n+1)) := W (d i.castSucc,d i.succ)
  let M := W (c k.castSucc.castSucc,c k.succ.succ)
  let P := k.castSucc
  have hN (i : Fin (n+1)) :
      N i + (if i=k then E k.succ else 0) =
        E (P.succAbove i) + (if i=k then M else 0) := by
    rcases lt_trichotomy i k with h|h|h
    · have h₁ : i.castSucc.castSucc < P.succ := by
        unfold P
        simp only [Fin.lt_def,Fin.val_castSucc,Fin.val_succ] at h ⊢
        omega
      have h₂ : i.succ.castSucc < P.succ := by
        unfold P
        simp only [Fin.lt_def,Fin.val_castSucc,Fin.val_succ] at h ⊢
        omega
      have h₃ : i.castSucc < P := Fin.castSucc_lt_castSucc_iff.mpr h
      simp only [if_neg h.ne,add_zero,N,d]
      change W (c (P.succ.succAbove i.castSucc),c (P.succ.succAbove i.succ)) = E (P.succAbove i)
      rw [Fin.succAbove_of_castSucc_lt _ _ h₁,Fin.succAbove_of_castSucc_lt _ _ h₂,
        Fin.succAbove_of_castSucc_lt _ _ h₃]
      dsimp only [E]
      rw [Fin.succ_castSucc]
    · subst i
      have h₁ : k.castSucc.castSucc < P.succ := by
        simp [P,Fin.lt_def]
      have h₂ : P.succ ≤ k.succ.castSucc := by
        rw [Fin.succ_castSucc]
      simp only [N,d]
      change W (c (P.succ.succAbove k.castSucc),c (P.succ.succAbove k.succ)) + E k.succ =
        E (P.succAbove k) + M
      rw [Fin.succAbove_of_castSucc_lt _ _ h₁,Fin.succAbove_of_le_castSucc _ _ h₂,
        show P.succAbove k=k.succ from Fin.succAbove_castSucc_self k,add_comm]
    · have h₁ : P.succ ≤ i.castSucc.castSucc := by
        unfold P
        simp only [Fin.lt_def,Fin.le_def,Fin.val_castSucc,Fin.val_succ] at h ⊢
        omega
      have h₂ : P.succ ≤ i.succ.castSucc := by
        unfold P
        simp only [Fin.lt_def,Fin.le_def,Fin.val_castSucc,Fin.val_succ] at h ⊢
        omega
      have h₃ : P ≤ i.castSucc := Fin.castSucc_le_castSucc_iff.mpr h.le
      simp only [if_neg (Ne.symm h.ne),add_zero,N,d]
      change W (c (P.succ.succAbove i.castSucc),c (P.succ.succAbove i.succ)) = E (P.succAbove i)
      rw [Fin.succAbove_of_le_castSucc _ _ h₁,Fin.succAbove_of_le_castSucc _ _ h₂,
        Fin.succAbove_of_le_castSucc _ _ h₃]
      dsimp only [E]
      rw [Fin.succ_castSucc]
  have hsum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun i _ => hN i)
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true] at hsum
  have hold := Fin.sum_univ_succAbove E P
  have hFirst : d 0 = c 0 := by dsimp only [d]; rw [Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero _)]
  have hLast : d (Fin.last (n+1)) = c (Fin.last (n+2)) := by
    dsimp only [d]
    apply congrArg c
    apply Fin.succAbove_ne_last_last
    rw [← Fin.succ_last]
    exact fun h => (Fin.castSucc_ne_last k) (Fin.succ_inj.mp h)
  change (∑ i : Fin (n+1), N i) + W (d (Fin.last (n+1)),d 0+testPeriod j) +
      (2/μ)*(((n+1:ℕ):ℝ)+1) -
      ((∑ i : Fin (n+2), E i) + W (c (Fin.last (n+2)),c 0+testPeriod j) + (2/μ)*(((n+2:ℕ):ℝ)+1)) =
    M-E P-E k.succ-2/μ
  rw [hFirst,hLast]
  push_cast
  calc
    _ = ((∑ i : Fin (n+1), N i)+E k.succ)-((∑ i : Fin (n+2), E i)+E k.succ)-2/μ := by ring
    _ = _ := by rw [hsum,hold]; ring

theorem orderedStripCost_delete_first {μ : ℝ} (hμ : 0<μ) (j n : ℕ) (c : Fin (n+2) → ℝ)
    (hc : c ∈ orderedStripLists j (n+1)) :
    let T := testPeriod j
    let a := c (Fin.last (n+1))
    let x := c 0+T
    let b := c (0 : Fin (n+1)).succ+T
    let W := refitIntervalCost μ (liftedTrial j)
    orderedStripCost μ j n (fun i => c i.succ) - orderedStripCost μ j (n+1) c =
      W (a,b)-W (a,x)-W (x,b)-2/μ := by
  dsimp only
  let T := testPeriod j
  let W := refitIntervalCost μ (liftedTrial j)
  let E (i : Fin (n+1)) := W (c i.castSucc,c i.succ)
  have hE := Fin.sum_univ_succ E
  have hShift := liftedTrial_cost_shift hμ j (orderedStripLists.bounds hc 0).1
    (orderedStripLists.bounds hc (0 : Fin (n+1)).succ).2
  change (∑ i : Fin n, W (c i.castSucc.succ,c i.succ.succ)) +
      W (c (Fin.last n).succ,c (0 : Fin (n+1)).succ+T) + (2/μ)*((n:ℝ)+1) -
      ((∑ i : Fin (n+1), E i) + W (c (Fin.last (n+1)),c 0+T) + (2/μ)*(((n+1:ℕ):ℝ)+1)) =
    W (c (Fin.last (n+1)),c (0 : Fin (n+1)).succ+T) -
      W (c (Fin.last (n+1)),c 0+T) - W (c 0+T,c (0 : Fin (n+1)).succ+T)-2/μ
  change W (c 0+T,c (0 : Fin (n+1)).succ+T) = W (c 0,c (0 : Fin (n+1)).succ) at hShift
  rw [hShift,Fin.succ_last,hE]
  simp only [E,Fin.castSucc_zero,Fin.succ_castSucc]
  push_cast
  ring

theorem orderedStripCost_delete_last (μ : ℝ) (j n : ℕ) (c : Fin (n+2) → ℝ) :
    let a := c (Fin.last n).castSucc
    let x := c (Fin.last (n+1))
    let b := c 0+testPeriod j
    let W := refitIntervalCost μ (liftedTrial j)
    orderedStripCost μ j n (fun i => c i.castSucc) - orderedStripCost μ j (n+1) c =
      W (a,b)-W (a,x)-W (x,b)-2/μ := by
  dsimp only
  let W := refitIntervalCost μ (liftedTrial j)
  let E (i : Fin (n+1)) := W (c i.castSucc,c i.succ)
  have hE := Fin.sum_univ_castSucc E
  change (∑ i : Fin n, W (c i.castSucc.castSucc,c i.succ.castSucc)) +
      W (c (Fin.last n).castSucc,c (0 : Fin (n+1)).castSucc+testPeriod j) + (2/μ)*((n:ℝ)+1) -
      ((∑ i : Fin (n+1), E i) + W (c (Fin.last (n+1)),c 0+testPeriod j) + (2/μ)*(((n+1:ℕ):ℝ)+1)) =
    W (c (Fin.last n).castSucc,c 0+testPeriod j) -
      W (c (Fin.last n).castSucc,c (Fin.last (n+1))) - W (c (Fin.last (n+1)),c 0+testPeriod j)-2/μ
  rw [hE]
  simp only [E,Fin.castSucc_zero,Fin.succ_last,Fin.succ_castSucc]
  push_cast
  ring

theorem orderedStripCost_single (μ : ℝ) (j : ℕ) (c : Fin 1 → ℝ) :
    orderedStripCost μ j 0 c = refitIntervalCost μ (liftedTrial j) (c 0,c 0+testPeriod j)+2/μ := by
  simp [orderedStripCost]

theorem insertNth_ordered {j n : ℕ} (c : Fin (n+1) → ℝ) (hc : c ∈ orderedStripLists j n)
    (x : ℝ) (hx : x ∈ Icc (testLeft j) (testRight j)) (k : Fin (n+2))
    (hL : ∀ i, i.castSucc < k → c i ≤ x)
    (hR : ∀ i, k ≤ i.castSucc → x ≤ c i) :
    Fin.insertNth (α := fun _ => ℝ) k x c ∈ orderedStripLists j (n+1) := by
  classical
  refine ⟨mem_pi.mpr (fun i _ => ?_),?_⟩
  · rcases Fin.eq_self_or_eq_succAbove k i with hi|⟨s,hi⟩
    · rw [hi,Fin.insertNth_apply_same]
      exact hx
    · rw [hi,Fin.insertNth_apply_succAbove]
      exact orderedStripLists.bounds hc s
  intro i s h
  rcases Fin.eq_self_or_eq_succAbove k i with hi|⟨l,hi⟩ <;>
    rcases Fin.eq_self_or_eq_succAbove k s with hs|⟨r,hs⟩
  · rw [hi,hs]
  · rw [hi,hs] at h ⊢
    have hr : k < k.succAbove r := lt_of_le_of_ne h (Fin.ne_succAbove k r)
    simpa only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove] using
      hR r ((Fin.lt_succAbove_iff_le_castSucc k r).mp hr)
  · rw [hi,hs] at h ⊢
    have hl : k.succAbove l < k := lt_of_le_of_ne h (Fin.succAbove_ne k l)
    simpa only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove] using
      hL l ((Fin.succAbove_lt_iff_castSucc_lt k l).mp hl)
  · rw [hi,hs] at h ⊢
    simpa only [Fin.insertNth_apply_succAbove] using
      (orderedStripLists.mono hc) ((Fin.strictMono_succAbove k).le_iff_le.mp h)

#print axioms orderedStripCost_delete_interior
#print axioms orderedStripCost_delete_first
#print axioms orderedStripCost_delete_last

end
end MumfordShah
