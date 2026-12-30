import NT.Analysis.CrackSupport.CircularCutDeletion

open Set

namespace MumfordShah
noncomputable section

/-- Positive bulk saving from splitting one interval, before paying the
additional cut price. All three terms are canonical refits. -/
def splitBulkSaving (μ : ℝ) (j : ℕ) (a t b : ℝ) : ℝ :=
  let W := refitIntervalCost μ (liftedTrial j)
  W (a,b)-W (a,t)-W (t,b)

theorem stripTrial_insert_internal (μ : ℝ) (j n : ℕ) (c : Fin (n+2) → ℝ)
    (hc : c ∈ orderedStripLists j (n+1)) (i : Fin (n+1)) {x : ℝ}
    (hx : x ∈ Ioo (c i.castSucc) (c i.succ)) :
    ∃ p : StripTrialChoice j, stripTrialCost μ j p =
      orderedStripCost μ j (n+1) c+2/μ-splitBulkSaving μ j (c i.castSucc) x (c i.succ) := by
  let k : Fin (n+3) := i.castSucc.succ
  let z : Fin (n+3) → ℝ := Fin.insertNth k x c
  have hx' : x ∈ Icc (testLeft j) (testRight j) :=
    ⟨(orderedStripLists.bounds hc i.castSucc).1.trans hx.1.le,
      hx.2.le.trans (orderedStripLists.bounds hc i.succ).2⟩
  have hz : z ∈ orderedStripLists j (n+2) := insertNth_ordered c hc x hx' k
    (fun l h => ((orderedStripLists.mono hc) (show l ≤ i.castSucc by
      simp only [k,Fin.lt_def,Fin.le_def,Fin.val_castSucc,Fin.val_succ] at h ⊢
      omega)).trans hx.1.le)
    (fun l h => hx.2.le.trans ((orderedStripLists.mono hc) (show i.succ ≤ l by
      simp only [k,Fin.le_def,Fin.val_castSucc,Fin.val_succ] at h ⊢
      omega)))
  let p : StripTrialChoice j := some ⟨n+2,⟨z,hz⟩⟩
  have hdel : (fun l => z (i.castSucc.succ.succAbove l))=c := Fin.insertNth_comp_succAbove k x c
  have hz₀ : z i.castSucc.succ=x := by simp [z,k]
  have hza : z i.castSucc.castSucc=c i.castSucc := by
    have h := Fin.insertNth_apply_succAbove (α := fun _ => ℝ) k x c i.castSucc
    change z (i.castSucc.succ.succAbove i.castSucc)=c i.castSucc at h
    rwa [Fin.succAbove_succ_self] at h
  have hzb : z i.succ.succ=c i.succ := by
    have h := Fin.insertNth_apply_succAbove (α := fun _ => ℝ) k x c i.succ
    change z (k.succAbove i.succ)=c i.succ at h
    have he : k ≤ i.succ.castSucc := by dsimp [k]; rw [Fin.succ_castSucc]
    rwa [Fin.succAbove_of_le_castSucc _ _ he] at h
  have hCost := orderedStripCost_delete_interior μ j n z i
  dsimp only at hCost
  rw [hdel,hz₀,hza,hzb] at hCost
  refine ⟨p,?_⟩
  change orderedStripCost μ j (n+2) z = _
  unfold splitBulkSaving
  linarith only [hCost]

/-- In the wrap gap a proposed cut is realized on either shore of the
original seam. The returned cost uses the same lifted interval in both
cases, including proposals at the seam itself. -/
theorem stripTrial_insert_wrap {μ : ℝ} (hμ : 0<μ) (j n : ℕ) (c : Fin (n+1) → ℝ)
    (hc : c ∈ orderedStripLists j n) {x : ℝ}
    (hx : x ∈ Ioo (c (Fin.last n)) (c 0+testPeriod j)) :
    ∃ p : StripTrialChoice j, stripTrialCost μ j p =
      orderedStripCost μ j n c+2/μ-splitBulkSaving μ j (c (Fin.last n)) x (c 0+testPeriod j) := by
  let T := testPeriod j
  let A := testLeft j
  let B := testRight j
  have hAB : A+T=B := test_left_add_period j
  by_cases hB : x≤B
  · let k := Fin.last (n+1)
    let z : Fin (n+2) → ℝ := Fin.insertNth k x c
    have hx' : x ∈ Icc A B := ⟨(orderedStripLists.bounds hc (Fin.last n)).1.trans hx.1.le,hB⟩
    have hz : z ∈ orderedStripLists j (n+1) := insertNth_ordered c hc x hx' k
      (fun i _ => ((orderedStripLists.mono hc) (Fin.le_last i)).trans hx.1.le)
      (fun i h => (not_le_of_gt (Fin.castSucc_lt_last i) h).elim)
    let p : StripTrialChoice j := some ⟨n+1,⟨z,hz⟩⟩
    have hdel : (fun i => z i.castSucc)=c := by
      have h := Fin.insertNth_comp_succAbove k x c
      simpa only [k,Fin.succAbove_last,Function.comp_def] using h
    have hzl : z (Fin.last (n+1))=x := by simp [z,k]
    have hz₀ : z 0=c 0 := by simpa only [Fin.castSucc_zero] using congrFun hdel 0
    have hzf : z (Fin.last n).castSucc=c (Fin.last n) := congrFun hdel (Fin.last n)
    have hCost := orderedStripCost_delete_last μ j n z
    dsimp only at hCost
    rw [hdel,hz₀,hzf,hzl] at hCost
    refine ⟨p,?_⟩
    change orderedStripCost μ j (n+1) z = _
    unfold splitBulkSaving
    linarith only [hCost]
  · let y := x-T
    let z : Fin (n+2) → ℝ := Fin.insertNth 0 y c
    have hy₀ : A≤y := by
      have h := lt_of_not_ge hB
      dsimp [y]
      linarith only [h,hAB]
    have hy₁ : y<c 0 := by
      have h : x<c 0+T := hx.2
      dsimp [y]
      linarith only [h]
    have hy : y ∈ Icc A B := ⟨hy₀,hy₁.le.trans (orderedStripLists.bounds hc 0).2⟩
    have hz : z ∈ orderedStripLists j (n+1) := insertNth_ordered c hc y hy 0
      (fun i h => (not_lt_of_ge (Fin.zero_le i.castSucc) h).elim)
      (fun i _ => hy₁.le.trans ((orderedStripLists.mono hc) (Fin.zero_le i)))
    let p : StripTrialChoice j := some ⟨n+1,⟨z,hz⟩⟩
    have hdel : (fun i => z i.succ)=c := by
      change (fun i => z ((0 : Fin (n+2)).succAbove i))=c
      exact Fin.insertNth_comp_succAbove 0 y c
    have hz₀ : z 0=y := by simp [z]
    have hzf : z (0 : Fin (n+1)).succ=c 0 := congrFun hdel 0
    have hzl : z (Fin.last (n+1))=c (Fin.last n) := by
      rw [← Fin.succ_last]
      exact congrFun hdel (Fin.last n)
    have hCost := orderedStripCost_delete_first hμ j n z hz
    dsimp only at hCost
    rw [hdel,hz₀,hzf,hzl,show y+testPeriod j=x by dsimp [y,T]; ring] at hCost
    refine ⟨p,?_⟩
    change orderedStripCost μ j (n+1) z = _
    unfold splitBulkSaving
    linarith only [hCost]

#print axioms stripTrial_insert_internal
#print axioms stripTrial_insert_wrap

end
end MumfordShah
