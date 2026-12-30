import NT.Analysis.CrackSupport.CircularCutDeletion
import NT.Analysis.CrackSupport.CutGainBounds
import NT.Analysis.CrackSupport.ActualSliceReference

open Set Real

namespace MumfordShah
noncomputable section

/-- Removing one paid cut from a slice within κ of the true reference
forces its reinsertion to save at least one half of the cut price. -/
theorem cut_gain_of_near_reference {μ q κ gain : ℝ} (hμ : 0<μ) (j : ℕ)
    (p : StripTrialChoice j) (hκ : κ≤1/μ)
    (hnear : q ≤ testReferenceCost hμ j+κ)
    (hdelete : stripTrialCost μ j p - q = gain-2/μ) :
    1/μ ≤ gain := by
  have hM := (testReference_spec hμ j).2 p
  have hPrice : (2:ℝ)/μ=2*(1/μ) := by ring
  linarith only [hM,hκ,hnear,hdelete,hPrice]

/-- For any two positive incident intervals in one lift, an actual insertion
saving of at least 1/μ implies the claimed trace jump and spacing. -/
theorem physical_split_bounds {μ a x b : ℝ} (hμ : 0<μ) (ha : a<x) (hb : x<b) (j : ℕ)
    (hgain : 1/μ ≤ refitIntervalCost μ (liftedTrial j) (a,b) -
      (refitIntervalCost μ (liftedTrial j) (a,x)+refitIntervalCost μ (liftedTrial j) (x,b))) :
    1/μ ≤ |(middleRefit μ j x b).f x-(middleRefit μ j a x).f x| ∧
    1/(16*μ) ≤ x-a ∧ 1/(16*μ) ≤ b-x := by
  let S := cothR (μ*(x-a))+cothR (μ*(b-x))
  obtain ⟨hs,he⟩ := neumannRefit_insert_exact hμ ha hb (liftedTrial j)
  change _ = ((middleRefit μ j a b).d x)^2*S/μ at hs
  change |(middleRefit μ j x b).f x-(middleRefit μ j a x).f x| =
    |(middleRefit μ j a b).d x| * S/μ at he
  have hS : 1≤S := by
    have h₁ := one_lt_cothR (mul_pos hμ (sub_pos.mpr ha))
    have h₂ := one_lt_cothR (mul_pos hμ (sub_pos.mpr hb))
    dsimp [S]
    linarith only [h₁,h₂]
  rw [hs] at hgain
  exact ⟨he ▸ jump_lower_of_gain hμ hS hgain, adjacent_spacing_of_gain hμ ha hb j hgain⟩

/-- Traces at a genuine interior cut of a nearly optimal stored list. -/
theorem near_reference_interior_cut {μ κ : ℝ} (hμ : 0<μ) (j n : ℕ)
    (c : Fin (n+3) → ℝ) (hc : c ∈ orderedStripLists j (n+2))
    (hs : StrictMono c) (k : Fin (n+1)) (hκ : κ≤1/μ)
    (hnear : orderedStripCost μ j (n+2) c ≤ testReferenceCost hμ j+κ) :
    let a := c k.castSucc.castSucc
    let x := c k.castSucc.succ
    let b := c k.succ.succ
    1/μ ≤ |(middleRefit μ j x b).f x-(middleRefit μ j a x).f x| ∧
    1/(16*μ) ≤ x-a ∧ 1/(16*μ) ≤ b-x := by
  dsimp only
  let a := c k.castSucc.castSucc
  let x := c k.castSucc.succ
  let b := c k.succ.succ
  let W := refitIntervalCost μ (liftedTrial j)
  let p : StripTrialChoice j := some ⟨n+1,⟨_,orderedStripLists.remove hc k.castSucc.succ⟩⟩
  have hcost := orderedStripCost_delete_interior μ j n c k
  change stripTrialCost μ j p - orderedStripCost μ j (n+2) c =
    W (a,b)-W (a,x)-W (x,b)-2/μ at hcost
  have hgain := cut_gain_of_near_reference hμ j p hκ hnear hcost
  have ha : a<x := hs Fin.castSucc_lt_succ
  have hb : x<b := hs (Fin.succ_lt_succ_iff.mpr Fin.castSucc_lt_succ)
  exact physical_split_bounds hμ ha hb j (by linarith only [hgain])

/-- For the first listed cut the true left trace is the end of the old wrap
fit, shifted back in value. The right trace is the first unshifted fit. -/
theorem near_reference_first_cut {μ κ : ℝ} (hμ : 0<μ) (j n : ℕ)
    (c : Fin (n+2) → ℝ) (hc : c ∈ orderedStripLists j (n+1))
    (hs : StrictMono c) (hwrap : c (Fin.last (n+1)) < c 0+testPeriod j) (hκ : κ≤1/μ)
    (hnear : orderedStripCost μ j (n+1) c ≤ testReferenceCost hμ j+κ) :
    let a := c (Fin.last (n+1))
    let x := c 0
    let b := c (0 : Fin (n+1)).succ
    1/μ ≤ |(middleRefit μ j x b).f x-((wrapRefit μ j a x).f (x+testPeriod j)-testTwist j)| ∧
      1/(16*μ) ≤ (x+testPeriod j)-a ∧ 1/(16*μ) ≤ b-x := by
  dsimp only
  let a := c (Fin.last (n+1))
  let x := c 0
  let b := c (0 : Fin (n+1)).succ
  let T := testPeriod j
  let W := refitIntervalCost μ (liftedTrial j)
  let p : StripTrialChoice j := some ⟨n,⟨fun i => c i.succ,by
    simpa only [Fin.succAbove_zero] using orderedStripLists.remove hc 0⟩⟩
  have hcost := orderedStripCost_delete_first hμ j n c hc
  change stripTrialCost μ j p - orderedStripCost μ j (n+1) c =
    W (a,b+T)-W (a,x+T)-W (x+T,b+T)-2/μ at hcost
  have hgain := cut_gain_of_near_reference hμ j p hκ hnear hcost
  have hb : x<b := hs (Fin.succ_pos _)
  have hb' : x+T<b+T := by linarith only [hb]
  obtain ⟨hJ,hL,hR⟩ := physical_split_bounds hμ hwrap hb' j (by linarith only [hgain])
  have hSh := (liftedTrial_refit_shift_traces hμ hb j (orderedStripLists.bounds hc 0).1
    (orderedStripLists.bounds hc (0 : Fin (n+1)).succ).2 x ⟨le_rfl,hb.le⟩).1
  change 1/μ ≤ |(middleRefit μ j (x+T) (b+T)).f (x+T)-(wrapRefit μ j a x).f (x+T)| at hJ
  rw [hSh] at hJ
  refine ⟨?_,hL,?_⟩
  · change 1/μ ≤ |(middleRefit μ j x b).f x-((wrapRefit μ j a x).f (x+T)-testTwist j)|
    convert hJ using 2; ring
  · change 1/(16*μ) ≤ b-x
    change 1/(16*μ) ≤ b+T-(x+T) at hR
    linarith only [hR]

/-- At the last listed cut its right-hand piece is the actual wrap refit. -/
theorem near_reference_last_cut {μ κ : ℝ} (hμ : 0<μ) (j n : ℕ)
    (c : Fin (n+2) → ℝ) (hc : c ∈ orderedStripLists j (n+1))
    (hs : StrictMono c) (hwrap : c (Fin.last (n+1)) < c 0+testPeriod j) (hκ : κ≤1/μ)
    (hnear : orderedStripCost μ j (n+1) c ≤ testReferenceCost hμ j+κ) :
    let a := c (Fin.last n).castSucc
    let x := c (Fin.last (n+1))
    let b := c 0+testPeriod j
    1/μ ≤ |(wrapRefit μ j x (c 0)).f x-(middleRefit μ j a x).f x| ∧
      1/(16*μ) ≤ x-a ∧ 1/(16*μ) ≤ b-x := by
  dsimp only
  let a := c (Fin.last n).castSucc
  let x := c (Fin.last (n+1))
  let b := c 0+testPeriod j
  let W := refitIntervalCost μ (liftedTrial j)
  let p : StripTrialChoice j := some ⟨n,⟨fun i => c i.castSucc,by
    simpa only [Fin.succAbove_last] using orderedStripLists.remove hc (Fin.last (n+1))⟩⟩
  have hcost := orderedStripCost_delete_last μ j n c
  change stripTrialCost μ j p - orderedStripCost μ j (n+1) c =
    W (a,b)-W (a,x)-W (x,b)-2/μ at hcost
  have hgain := cut_gain_of_near_reference hμ j p hκ hnear hcost
  have ha : a<x := hs (Fin.castSucc_lt_last _)
  exact physical_split_bounds hμ ha hwrap j (by linarith only [hgain])

/-- In the one-cut case both sides of the cut have the whole circle as the
available fitted interval. At the archived large scales the hyperbolic
factor is at least one. -/
theorem near_reference_only_cut {μ κ : ℝ} (hμ : 0<μ) (j : ℕ)
    (c : Fin 1 → ℝ) (hc : c ∈ orderedStripLists j 0) (hscale : 1≤μ*testPeriod j/2)
    (hκ : κ≤1/μ) (hnear : orderedStripCost μ j 0 c ≤ testReferenceCost hμ j+κ) :
    let x := c 0
    let u := wrapRefit μ j x x
    1/μ ≤ |u.f x-(u.f (x+testPeriod j)-testTwist j)| ∧ 1/(16*μ) ≤ testPeriod j := by
  dsimp only
  let x := c 0
  let f := wrapRefit μ j x x
  let T := testPeriod j
  let v := (uncutRefit μ j).d x
  let S := 2*tanh (μ*T/2)
  obtain ⟨hD,hJ⟩ := first_physical_cut_exact hμ j (orderedStripLists.bounds hc 0)
  have hcost : stripTrialCost μ j none - orderedStripCost μ j 0 c = v^2*S/μ-2/μ := by
    rw [orderedStripCost_single]
    change uncutStripCost μ j - (refitIntervalCost μ (liftedTrial j) (x,x+T)+2/μ) = _
    linarith only [hD]
  have hg := cut_gain_of_near_reference hμ j none hκ hnear hcost
  have hS : 1≤S := by
    have h := half_le_tanh_of_one_le hscale
    dsimp [S,T]
    linarith only [h]
  have hj := jump_lower_of_gain hμ hS hg
  refine ⟨?_,?_⟩
  · change 1/μ ≤ |f.f x-(f.f (x+T)-testTwist j)|
    rw [show f.f x-(f.f (x+T)-testTwist j)=-(f.f (x+T)-f.f x-testTwist j) by ring,abs_neg,hJ]
    exact hj
  · apply (div_le_iff₀ (show 0<16*μ by positivity)).mpr
    nlinarith only [hscale]

#print axioms near_reference_interior_cut
#print axioms near_reference_first_cut
#print axioms near_reference_last_cut
#print axioms near_reference_only_cut

end
end MumfordShah
