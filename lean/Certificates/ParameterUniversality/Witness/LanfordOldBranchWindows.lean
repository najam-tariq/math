import Witness.FlipOldBranch
import Witness.FlipCompactSigns
import Witness.LanfordActualFlipSlopes

namespace FeigenbaumTangency.LanfordFlipBox
open Set Filter Function
open scoped Topology
noncomputable section

def longBand := Icc (14/100:ℝ) lanfordDepth32High

private theorem terminal_window {I : Set ℝ} {F : ℕ→ℝ→ℝ→ℝ} {H : ℝ→ℝ→ℝ} {L M : ℝ}
    (hI : IsCompact I) (h : OldParamMovingLimit I F H)
    (hTip : ∀ᶠ n in atTop, ∀ s∈I, OldTipControl (F n s) L M)
    (hw : ∀ s∈I, H s 1≠0 → H s 1∈Ioo (-1:ℝ) 1 ∧ 0<H s (H s 1)) :
    ∀ᶠ n in atTop, ∀ s∈I, -1<F n s 1 ∧ 0<F n s (F n s 1) := by
  apply compact_eventual_test hI
  intro s hs ns ss hns hss
  have h1 := h s hs 1 (by norm_num) one_ne_zero ns ss (fun _ => 1)
    hns hss (tendsto_const_nhdsWithin (by norm_num))
  by_cases hz : H s 1=0
  · rw [hz] at h1
    have h2 := (h1.pow 2).const_mul M
    rw [zero_pow (by decide : (2:ℕ)≠0),mul_zero] at h2
    filter_upwards [h1.eventually (Ioo_mem_nhds (show (-1:ℝ)<0 by norm_num) zero_lt_one),
      h2.eventually (gt_mem_nhds zero_lt_one),hns.eventually hTip,
      (tendsto_nhdsWithin_iff.mp hss).2] with j hj hsmall ht hin
    have hq := (ht _ hin).quadratic (F (ns j) (ss j) 1) (Ioo_subset_Icc_self hj)
    have hh := (abs_le.mp hq).1
    exact ⟨hj.1,by linarith only [hh,hsmall]⟩
  · obtain ⟨hA,hB⟩ := hw s hs hz
    have hIn := h1.eventually (Ioo_mem_nhds hA.1 hA.2)
    have hArg : Tendsto (fun j => F (ns j) (ss j) 1) atTop (𝓝[Icc (-1:ℝ) 1] (H s 1)) :=
      tendsto_nhdsWithin_iff.mpr ⟨h1,hIn.mono (fun _ h => Ioo_subset_Icc_self h)⟩
    have hV := h s hs _ (Ioo_subset_Icc_self hA) hz ns ss _ hns hss hArg
    exact (hIn.mono (fun _ he => he.1)).and (hV.eventually (lt_mem_nhds hB))

variable {p : WienerCoeffs} (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hn : lanfordWeightedNewton p=p)
    {G : ℝ→ℝ→ℝ} {c : ℝ} (hc : c<0) (D : LanfordCertifiedNegativeFamily g G c)

include hp hn
theorem old_branch_itinerary (j : ℕ) (hj : j<32) (s : ℝ)
    (hs : s∈Icc (13/100:ℝ) (5/12)) :
    let H := lanfordRealCoeffMap (g.orbit j s)
    H 1<0 ∧ StrictOldReturnWindow H ∧
      EqOn (normalizedRealReturn H) (lanfordRealCoeffMap (g.orbit (j+1) s)) (Icc (-1:ℝ) 1) := by
  rcases le_total s ((2057:ℝ)/5000) with h|h
  · exact (lanford_full_bulk_reference g hp hn).1 j hj s
      ⟨(by norm_num : (8923:ℝ)/100000≤13/100).trans hs.1,h⟩
  · exact g.extended_reference_windows hp hn j hj s ⟨h,hs.2⟩

include hc D

theorem old_branch_estimates :
    ∃ L M : ℝ, ∀ᶠ n : ℕ in atTop, ∀ s∈longBand,
      let H := flipReturn g G c n s
      OldTipControl H L M ∧ -1<H 1 ∧ 0<H (H 1) ∧
      (s≤lanfordDepth32Low → H 1<0) ∧
      ∀ j<n+32, finiteNormalizedTimeReturn G j
        (-(g.trialAmplitude c s)*((Real.sqrt g.lam)⁻¹)^n) 1<0 := by
  have hSub : longBand⊆Ioc (0:ℝ) (5/12) := fun _ hs =>
    ⟨(by norm_num : (0:ℝ)<14/100).trans_le hs.1,
      hs.2.trans (by norm_num [lanfordDepth32High])⟩
  have hWide : longBand⊆Icc (13/100:ℝ) (5/12) := Icc_subset_Icc
    (by norm_num) (by norm_num [lanfordDepth32High])
  obtain ⟨hMove,hPre,hTip⟩ := g.actual_moving_itinerary_with_tip (N:=32)
    hp hn isCompact_Icc hSub hc D.width_pos D.match_local D.local_prefix
    (fun j hj s hs => old_branch_itinerary g hp hn j hj s (hWide hs)) (-1) (by norm_num)
  obtain ⟨L,M,ht⟩ := hTip D.tipBound D.local_tip
  let H := limitMap g
  have hLim : OldParamMovingLimit longBand (flipReturn g G c) H := by
    simpa only [flipReturn,H,limitMap,neg_one_mul] using hMove 32 le_rfl
  have hCtl : ∀ᶠ n : ℕ in atTop, ∀ s∈longBand, OldTipControl (flipReturn g G c n s) L M := by
    simpa only [flipReturn,neg_one_mul] using ht
  have hWin (s : ℝ) (hs : s∈longBand) (hz : H s 1≠0) :
      H s 1∈Ioo (-1:ℝ) 1 ∧ 0<H s (H s 1) := by
    rcases le_total s ((2057:ℝ)/5000) with h|h
    · have hh := (lanford_full_bulk_reference g hp hn).2 s
        ⟨(by norm_num : (8923:ℝ)/100000≤14/100).trans hs.1,h⟩
      exact ⟨⟨hh.1.1,hh.1.2.trans zero_lt_one⟩,hh.2.1.1⟩
    · have hh := g.inherited_reference_nonzero hp hn s ⟨h,(hSub hs).2⟩ hz
      exact ⟨hh.1,hh.2.1.1⟩
  have hGood := terminal_window isCompact_Icc hLim hCtl hWin
  let J := Icc (14/100:ℝ) lanfordDepth32Low
  have hJI : J⊆longBand := Icc_subset_Icc_right (by norm_num [lanfordDepth32Low,lanfordDepth32High])
  have hNeg (s : ℝ) (hs : s∈J) : H s 1<0 := by
    rcases le_total s ((2057:ℝ)/5000) with h|h
    · exact ((lanford_full_bulk_reference g hp hn).2 s
        ⟨(by norm_num : (8923:ℝ)/100000≤14/100).trans hs.1,h⟩).1.2
    · have hLow : lanfordDepth32Low∈lanfordExtendedCrossing :=
        by norm_num [lanfordExtendedCrossing,lanfordDepth32Low]
      have hSl := g.extended_endpoint_slope hp hn s ⟨h,(hSub (hJI hs)).2⟩
        lanfordDepth32Low hLow hs.2
      have hL := (lanford_phase_certified_depth32_bracket hp hn g).2.2.2.1
      change lanfordRealCoeffMap (g.orbit 32 s) 1<0
      linarith only [hL,hSl,hs.2]
  have hJL : OldParamMovingLimit J (flipReturn g G c) H := by
    intro s hs x hx hx0 ns ss xs hns hss hxs
    exact hLim s (hJI hs) x hx hx0 ns ss xs hns (hss.mono_right (nhdsWithin_mono _ hJI)) hxs
  refine ⟨L,M,?_⟩
  filter_upwards [hCtl,hGood,hJL.eventually_neg_endpoint isCompact_Icc hNeg,hPre]
    with n h1 h2 h3 h4 s hs
  exact ⟨h1 s hs,(h2 s hs).1,(h2 s hs).2,fun h => h3 s ⟨hs.1,h⟩,
    by simpa only [neg_one_mul] using h4 s hs⟩

#print axioms old_branch_itinerary
#print axioms old_branch_estimates
end
end FeigenbaumTangency.LanfordFlipBox
