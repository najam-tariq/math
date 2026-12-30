import Witness.LanfordOldBranchWindows
import Witness.LanfordActualFlipContinuity

namespace FeigenbaumTangency.LanfordFlipBox
open Set Filter Function
open scoped Topology
noncomputable section

variable {p : WienerCoeffs} (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hn : lanfordWeightedNewton p=p)
    {G : ℝ→ℝ→ℝ} {c : ℝ} (hc : c<0) (D : LanfordCertifiedNegativeFamily g G c)

include hp hn hc D

theorem old_branch_continuity :
    ∀ᶠ n in atTop, ContinuousOn (fun z : ℝ×ℝ => flipReturn g G c n z.1 z.2)
      (longBand ×ˢ lanfordOldInterval) := by
  obtain ⟨M,hM,hBudget⟩ := D.local_jets
  let A := g.trialAmplitude c
  obtain ⟨_,_,hJets⟩ := g.actual_return_jets_of_windows hp hn hc D.width_pos
    (u:=13/100) (v:=5/12) (by norm_num) (by norm_num) le_rfl
    (old_branch_itinerary g hp hn) D.match_local hM hBudget D.local_tip
  obtain ⟨hAC,hMono,_⟩ := g.trialAmplitude_extended hp hn hc
  have hsub : longBand⊆Icc (0:ℝ) (5/12) :=
    Icc_subset_Icc (by norm_num) (by norm_num [lanfordDepth32High])
  let B := longBand ×ˢ lanfordOldInterval
  let T := fun z : ℝ×ℝ => (A z.1,z.2)
  have hT : ContinuousOn T B :=
    (hAC.comp continuous_fst.continuousOn (fun _ hz => hsub hz.1)).prodMk continuous_snd.continuousOn
  filter_upwards [hJets] with n hj
  intro z hz
  have hS := hsub hz.1
  have ha : A (13/100)<A z.1 := hMono (by norm_num [Set.mem_Icc]) hS
    ((by norm_num : (13/100:ℝ)<14/100).trans_le hz.1.1)
  have hb : A z.1<A (5/12) := hMono hS (by norm_num [Set.mem_Icc])
    (hz.1.2.trans_lt (by norm_num [lanfordDepth32High]))
  have hi : A z.1∈interior (Icc (A (13/100)) (A (5/12))) := by
    rw [interior_Icc]; exact ⟨ha,hb⟩
  obtain ⟨P,hP,_⟩ := hj (A z.1) hi
  have hpc : ContinuousWithinAt (P ∘ T) B z :=
    hP.smooth.continuous.continuousAt.comp_continuousWithinAt (hT z hz)
  have hs : Tendsto (fun z : ℝ×ℝ => A z.1) (𝓝[B] z) (𝓝 (A z.1)) :=
    continuous_fst.continuousAt.tendsto.comp (hT z hz)
  apply hpc.congr_of_eventuallyEq_of_mem _ hz
  filter_upwards [hs.eventually hP.agrees,self_mem_nhdsWithin] with y he hy
  exact (he hy.2).symm

def signedTime {p : WienerCoeffs} (g : LanfordCertifiedPhaseGraph p) (c : ℝ) (n : ℕ) (s : ℝ) :=
  -(g.trialAmplitude c s)*((Real.sqrt g.lam)⁻¹)^n

/-- The old cycle is followed on the closed parameter interval from
the superstable center all the way through the neutral rectangle.
Uniqueness is for the nonpositive point in the moving interval. -/
theorem old_branch_from_center :
    ∀ᶠ n in atTop, ∀ b∈lanfordTrialBracket, minimalPeriod (G (signedTime g c n b)) 0=2^(n+33) →
      let H := flipReturn g G c n
      let I := Icc (14/100:ℝ) b
      ∃ u : ℝ→ℝ, ContinuousOn u I ∧ u b=0 ∧
        (∀ t∈I, u t∈Icc (H t 1) 0 ∧ minimalPeriod (H t) (u t)=2) ∧
        (∀ t∈trialBand, ∀ x∈well, H t (H t x)=x → x=u t) := by
  obtain ⟨L,M,hCtl⟩ := old_branch_estimates g hp hn hc D
  filter_upwards [hCtl,old_branch_continuity g hp hn hc D,D.centers,actual_flip_image_pos g hp hn hc D]
    with n hC hCont hMono hImg
  intro b hb hPer H I
  have hLo : (16/100:ℝ)≤b := (by norm_num [lanfordDepth32Low] :
    (16/100:ℝ)≤lanfordDepth32Low).trans hb.1
  have hB : b∈I := right_mem_Icc.mpr ((by norm_num : (14/100:ℝ)≤16/100).trans hLo)
  have hI : I⊆longBand := Icc_subset_Icc_right hb.2
  have hT : trialBand⊆I := Icc_subset_Icc_right hLo
  have hPre := (hC b (hI hB)).2.2.2.2
  have hCrit : IsPeriodicPt (G (signedTime g c n b)) (2^(n+33)) 0 :=
    hPer ▸ isPeriodicPt_minimalPeriod _ _
  have hZero : H b 1=0 := (periodic_iff_negative_trial_endpoint
    (G:=G) (t:=signedTime g c n b) (n:=n+32) (by omega) (fun j hj => (hPre j hj).ne)).mp hCrit
  have hWindow (t : ℝ) (ht : t∈I) : OldWindow (H t) := by
    obtain ⟨_,hl,hpos,hneg,_⟩ := hC t (hI ht)
    refine ⟨hl,?_,hpos⟩
    rcases le_total t lanfordDepth32Low with h|h
    · exact (hneg h).le
    · have htr : t∈lanfordTrialBracket := ⟨h,ht.2.trans hb.2⟩
      have hle : H t 1≤H b 1 := hMono.1.monotoneOn htr hb ht.2
      exact hle.trans_eq hZero
  have hTip (t : ℝ) (ht : t∈I) : OldTipControl (H t) L M := (hC t (hI ht)).1
  obtain ⟨u,hU,hPoints⟩ := continuous_old_two_cycle
    (H:=H) (I:=I) (hCont.mono (fun z hz => ⟨hI hz.1,hz.2⟩)) hTip hWindow
  refine ⟨u,hU,le_antisymm (hPoints b hB).1.2 (hZero ▸ (hPoints b hB).1.1),
    fun t ht => ⟨(hPoints t ht).1,(hPoints t ht).2.2.1⟩,?_⟩
  intro t ht x hx hfix
  have hY : H t x ∈ Ioo (0:ℝ) 1 := hImg (t,x) ⟨ht,hx⟩
  have hmin : H t 1≤H t (H t x) :=
    (hTip t (hT ht)).decreasing (Ioo_subset_Icc_self hY) (by norm_num) hY.2.le
  exact (hPoints t (hT ht)).2.2.2 x ⟨hmin.trans_eq hfix,(well_sub x hx).2.le⟩ hfix

#print axioms old_branch_continuity
#print axioms old_branch_from_center
end
end FeigenbaumTangency.LanfordFlipBox
