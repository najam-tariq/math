import NT.Analysis.CrackSupport.BumpSlopeGain
import NT.Analysis.CrackSupport.SelectedSliceRefit

open Set Filter MeasureTheory
open scoped ENNReal

namespace MumfordShah
noncomputable section

theorem exists_adjacent_bracket {n : ℕ} (c : Fin (n+2) → ℝ) (x : ℝ)
    (hx : x ∉ range c) (ha : c 0<x) (hb : x<c (Fin.last (n+1))) :
    ∃ i : Fin (n+1), c i.castSucc < x ∧ x < c i.succ := by
  classical
  let U : Finset (Fin (n+2)) := Finset.univ.filter fun i => x<c i
  have hU : U.Nonempty := ⟨Fin.last _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩⟩
  let i := U.min' hU
  have hi : x<c i := (Finset.mem_filter.mp (U.min'_mem hU)).2
  have hi₀ : i≠0 := fun he => (not_lt_of_ge ha.le) (he ▸ hi)
  let k := i.pred hi₀
  have hk : k.succ=i := Fin.succ_pred _ _
  have hlt : k.castSucc < i := by rw [← hk]; exact Fin.castSucc_lt_succ
  refine ⟨k,?_,hk ▸ hi⟩
  by_contra! ht
  have hn : x≠c k.castSucc := fun h => hx ⟨k.castSucc,h.symm⟩
  have ht' : x<c k.castSucc := lt_of_le_of_ne ht hn
  have hmem : k.castSucc ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht'⟩
  exact (not_lt_of_ge (U.min'_le _ hmem)) hlt

/-- A list missing the literal bump cannot be near optimal. The inserted
center is placed in the actual sorted list; its removal recovers the old
list and the checked circular deletion identity computes the energy change. -/
theorem ordered_strip_misses_bump_gap (j n : ℕ) (c : Fin (n+1) → ℝ)
    (hc : c ∈ orderedStripLists j n)
    (hmiss : ∀ i, c i ∉ Ioo (center j-radius j) (center j+radius j)) :
    testReferenceCost (siteMu_pos j) j + siteEta j/(2*siteMu j) ≤ orderedStripCost (siteMu j) j n c := by
  let μ := siteMu j
  let x := center j
  let r := radius j
  let T := testPeriod j
  let W := refitIntervalCost μ (liftedTrial j)
  have hr : 0<r := radius_pos j
  have hx : x ∈ Icc (testLeft j) (testRight j) := by
    unfold testLeft testRight
    exact ⟨by linarith only [hr],by linarith only [hr]⟩
  have hL (i : Fin (n+1)) (hi : c i<x) : c i≤x-r := by
    by_contra! hh
    exact hmiss i ⟨hh,by linarith only [hi,hr]⟩
  have hR (i : Fin (n+1)) (hi : x<c i) : x+r≤c i := by
    by_contra! hh
    exact hmiss i ⟨by linarith only [hi,hr],hh⟩
  have hne (i : Fin (n+1)) : x≠c i := fun he =>
    hmiss i ⟨by linarith only [he,hr],by linarith only [he,hr]⟩
  by_cases hf : x<c 0
  · let z : Fin (n+2) → ℝ := Fin.insertNth 0 x c
    have hz : z ∈ orderedStripLists j (n+1) := insertNth_ordered c hc x hx 0
      (fun i h => (not_lt_of_ge (Fin.zero_le i.castSucc) h).elim)
      (fun i _ => hf.le.trans ((orderedStripLists.mono hc) (Fin.zero_le i)))
    let q : StripTrialChoice j := some ⟨n+1,⟨z,hz⟩⟩
    have hdel : (fun i => z i.succ)=c := by
      change (fun i => z ((0 : Fin (n+2)).succAbove i))=c
      exact Fin.insertNth_comp_succAbove 0 x c
    have hz₀ : z 0=x := by simp [z]
    have hzf : z (0 : Fin (n+1)).succ=c 0 := congrFun hdel 0
    have hzl : z (Fin.last (n+1))=c (Fin.last n) := by
      rw [← Fin.succ_last]
      exact congrFun hdel (Fin.last n)
    have hCost := orderedStripCost_delete_first (siteMu_pos j) j n z hz
    dsimp only at hCost
    rw [hdel,hz₀,hzf,hzl] at hCost
    have hcover : Icc (plateauCenter j true-r/2) (plateauCenter j true+r/2) ⊆
        Icc (c (Fin.last n)) (c 0+T) := by
      intro y hy
      change x+T-r/2≤y ∧ y≤x+T+r/2 at hy
      have h := (orderedStripLists.bounds hc (Fin.last n)).2
      have hT : (x-8*r)+T=testRight j := test_left_add_period j
      exact ⟨by linarith only [hy.1,h,hT,hr],by linarith only [hy.2,hR 0 hf,hr]⟩
    have hg := plateau_center_insertion_gain j true hcover
    change siteEta j/(2*μ) ≤ W (c (Fin.last n),c 0+T) - W (c (Fin.last n),x+T) - W (x+T,c 0+T)-2/μ at hg
    have hq := (testReference_spec (siteMu_pos j) j).2 q
    change testReferenceCost (siteMu_pos j) j ≤ orderedStripCost μ j (n+1) z at hq
    linarith only [hCost,hg,hq]
  by_cases hl : c (Fin.last n)<x
  · let k := Fin.last (n+1)
    let z : Fin (n+2) → ℝ := Fin.insertNth k x c
    have hz : z ∈ orderedStripLists j (n+1) := insertNth_ordered c hc x hx k
      (fun i _ => ((orderedStripLists.mono hc) (Fin.le_last i)).trans hl.le)
      (fun i h => (not_le_of_gt (Fin.castSucc_lt_last i) h).elim)
    let q : StripTrialChoice j := some ⟨n+1,⟨z,hz⟩⟩
    have hdel : (fun i => z i.castSucc)=c := by
      have h := Fin.insertNth_comp_succAbove k x c
      simpa only [k,Fin.succAbove_last,Function.comp_def] using h
    have hzl : z (Fin.last (n+1))=x := by simp [z,k]
    have hz₀ : z 0=c 0 := by simpa only [Fin.castSucc_zero] using congrFun hdel 0
    have hzf : z (Fin.last n).castSucc=c (Fin.last n) := congrFun hdel (Fin.last n)
    have hCost := orderedStripCost_delete_last μ j n z
    dsimp only at hCost
    rw [hdel,hz₀,hzf,hzl] at hCost
    have hcover : Icc (plateauCenter j false-r/2) (plateauCenter j false+r/2) ⊆
        Icc (c (Fin.last n)) (c 0+T) := by
      intro y hy
      change x-r/2≤y ∧ y≤x+r/2 at hy
      have h := (orderedStripLists.bounds hc 0).1
      have hT : testLeft j+T=x+8*r := test_left_add_period j
      exact ⟨by linarith only [hy.1,hL _ hl,hr],by linarith only [hy.2,h,hT,hr]⟩
    have hg := plateau_center_insertion_gain j false hcover
    change siteEta j/(2*μ) ≤ W (c (Fin.last n),c 0+T) - W (c (Fin.last n),x) - W (x,c 0+T)-2/μ at hg
    have hq := (testReference_spec (siteMu_pos j) j).2 q
    change testReferenceCost (siteMu_pos j) j ≤ orderedStripCost μ j (n+1) z at hq
    linarith only [hCost,hg,hq]
  have ha : c 0<x := lt_of_le_of_ne (le_of_not_gt hf) (Ne.symm (hne 0))
  have hb : x<c (Fin.last n) := lt_of_le_of_ne (le_of_not_gt hl) (hne _)
  cases n with
  | zero =>
    exact (not_lt_of_ge ha.le hb).elim
  | succ n =>
    have hx' : x ∉ range c := by rintro ⟨i,h⟩; exact hne i h.symm
    obtain ⟨i,hi,hj⟩ := exists_adjacent_bracket c x hx' ha hb
    let k : Fin (n+3) := i.castSucc.succ
    let z : Fin (n+3) → ℝ := Fin.insertNth k x c
    have hz : z ∈ orderedStripLists j (n+2) := insertNth_ordered c hc x hx k
      (fun l h => ((orderedStripLists.mono hc) (show l ≤ i.castSucc by
        simp only [k,Fin.lt_def,Fin.le_def,Fin.val_castSucc,Fin.val_succ] at h ⊢
        omega)).trans hi.le)
      (fun l h => hj.le.trans ((orderedStripLists.mono hc) (show i.succ ≤ l by
        simp only [k,Fin.le_def,Fin.val_castSucc,Fin.val_succ] at h ⊢
        omega)))
    let q : StripTrialChoice j := some ⟨n+2,⟨z,hz⟩⟩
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
    have hcover : Icc (plateauCenter j false-r/2) (plateauCenter j false+r/2) ⊆
        Icc (c i.castSucc) (c i.succ) := by
      intro y hy
      change x-r/2≤y ∧ y≤x+r/2 at hy
      exact ⟨by linarith only [hy.1,hL _ hi,hr],by linarith only [hy.2,hR _ hj,hr]⟩
    have hg := plateau_center_insertion_gain j false hcover
    change siteEta j/(2*μ) ≤ W (c i.castSucc,c i.succ) - W (c i.castSucc,x) - W (x,c i.succ)-2/μ at hg
    have hq := (testReference_spec (siteMu_pos j) j).2 q
    change testReferenceCost (siteMu_pos j) j ≤ orderedStripCost μ j (n+2) z at hq
    linarith only [hCost,hg,hq]

theorem AdmissiblePair.near_refitted_bump_cut (P : AdmissiblePair) (j : ℕ) (q : StripTrialChoice j)
    {y κ : ℝ} (hq : q.representsCuts (P.horizontalCuts j y))
    (hκ : κ < siteEta j/(2*siteMu j))
    (hnear : stripTrialCost (siteMu j) j q ≤ testReferenceCost (siteMu_pos j) j+κ) :
    ∃ x ∈ P.horizontalCuts j y, x ∈ Ioo (center j-radius j) (center j+radius j) ∧
      Nonempty (LocalCutProfile (stripTrialRefit (siteMu j) j q) (siteMu j) x) := by
  have hN := near_site_trial_nonempty j q hκ hnear
  rcases q with _|⟨n,⟨c,hc⟩⟩
  · exact (hN rfl).elim
  let q : StripTrialChoice j := some ⟨n,⟨c,hc⟩⟩
  have hn : ∃ i, c i ∈ Ioo (center j-radius j) (center j+radius j) := by
    by_contra! h
    have hG := ordered_strip_misses_bump_gap j n c hc h
    change orderedStripCost (siteMu j) j n c ≤ _ at hnear
    linarith only [hG,hnear,hκ]
  obtain ⟨i,hi⟩ := hn
  have hq' : StrictMono c ∧ range c=P.horizontalCuts j y := hq
  have hx : c i ∈ P.horizontalCuts j y := hq'.2 ▸ mem_range_self i
  have hκ' : κ ≤ 1/siteMu j := by
    have h := div_le_div_of_nonneg_right (show siteEta j≤2 by linarith only [siteEta_le_eighth j])
      (show 0 ≤ 2*siteMu j from mul_nonneg (by norm_num) (siteMu_pos j).le)
    have h' : 2/(2*siteMu j)=1/siteMu j := by ring
    rw [h'] at h
    exact hκ.le.trans h
  exact ⟨c i,hx,hi,P.near_refitted_horizontal_cut (siteMu_pos j) j q hq (test_dyadic_half_period j) hκ' hnear hx⟩

#print axioms ordered_strip_misses_bump_gap
#print axioms AdmissiblePair.near_refitted_bump_cut

/-- The transported planar slice profile has an actual cut in the bump and
the verified pair of traces at that cut. This is the input to the local
notch lower bound, before imposing crack avoidance in the notch. -/
theorem AdmissiblePair.exists_test_transport_to_bump (P : AdmissiblePair)
    {δ κ M C : ℝ} (j : ℕ) (hδ : 0≤δ) (hκ : δ<κ)
    (hsmall : κ<siteEta j/(2*siteMu j)) (hM : 0≤M) (hC : 0≤C)
    (hTw : ∀ᵐ y ∂volume.restrict (Ioo (0:ℝ) 1), FitHasTestTwist j (fun x => P.fit (point x y)))
    (hB : ∀ z ∈ stripRegion (testInterval j) \ P.cracks.cut, |P.fit z| ≤ M)
    (hE : P.stripEnergy (testInterval j) (siteMu j) (2/siteMu j) stripBaseImage ≤
      ENNReal.ofReal (testReferenceCost (siteMu_pos j) j+δ))
    (hCap : P.stripEnergy (testInterval j) (siteMu j) (2/siteMu j) stripBaseImage ≤ ENNReal.ofReal (2*C)) :
    ∃ y₀ ∈ Ioo (0:ℝ) 1, ∃ q : StripTrialChoice j, ∃ x ∈ P.horizontalCuts j y₀,
      x ∈ Ioo (center j-radius j) (center j+radius j) ∧
      Nonempty (LocalCutProfile (stripTrialRefit (siteMu j) j q) (siteMu j) x) ∧
      ∀ᵐ y₁ ∂volume.restrict (Ioo (0:ℝ) 1),
        (∫⁻ t in testInterval j, ENNReal.ofReal |P.fit (point t y₁)-stripTrialRefit (siteMu j) j q t|) ≤
          ENNReal.ofReal ((5/4+2*M*siteMu j*(C+1/4))*Real.sqrt δ + Real.sqrt (κ/(siteMu j)^2)) := by
  obtain ⟨y₀,hy,q,hq,hcost,_,ht⟩ :=
    P.exists_test_transport_to_refit (siteMu_pos j) j hδ hκ hM hC hTw hB hE hCap
  obtain ⟨x,hx,hb,hp⟩ := P.near_refitted_bump_cut j q hq hsmall hcost
  exact ⟨y₀,hy,q,x,hx,hb,hp,ht⟩

#print axioms AdmissiblePair.exists_test_transport_to_bump

end
end MumfordShah
