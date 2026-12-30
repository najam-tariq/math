import Witness.OuterFlipRegular
import Witness.OuterFlipMarks

namespace FeigenbaumTangency.LanfordFlipBox
open Set Filter Function
open scoped Topology
noncomputable section

/-- The two exterior intervals use opposite strict signs. On the side
toward the old center the endpoint may be the critical point itself;
this assertion concerns the negative mark only. -/
def SignedMark (repel : Bool) (F : ℝ→ℝ) : Prop :=
  ∀ x, NegativeMark F x → -(1:ℝ)/5<x ∧ OuterSign repel (deriv F (F x)*deriv F x)

private theorem signed_of_strip {F : ℝ→ℝ} {L M : ℝ} {b : Bool}
    (h : OldTipControl F L M) (hs : OuterStrip b F) : SignedMark b F := by
  intro x hx
  have hh := hs.at_mark h hx.1 hx.2.1 hx.2.2
  exact ⟨hh.1,hh.2.2⟩

variable {p : WienerCoeffs} (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hn : lanfordWeightedNewton p=p)
    (hLo : (4669201609101:ℝ)/10^12≤g.lam)
    (hHi : g.lam≤(4669201609105:ℝ)/10^12)
    {G : ℝ→ℝ→ℝ} {c : ℝ} (hc : c<0) (D : LanfordCertifiedNegativeFamily g G c)

include hp hn hLo hHi hc D

set_option maxHeartbeats 1400000 in
theorem full_outer_exclusion :
    ∀ᶠ n : ℕ in atTop, ∀ s∈fullOldBand,
      (s≤14/100 → SignedMark true (flipReturn g G c n s)) ∧
      (16/100≤ s → SignedMark false (flipReturn g G c n s)) := by
  let F := flipReturn g G c
  obtain ⟨hlim,C,hC,L,M,hdata⟩ := full_old_regularity g hp hn hLo hHi hc D
  have htransfer (I : Set ℝ) (hI : IsCompact I) (hsub : I⊆fullOldBand) (prop : (ℝ→ℝ)→Prop)
      (ht : ∀ s∈I, ∀ U : ℕ→ℝ→ℝ, MovingSpace U (limitMap g s) →
        Tendsto (fun j => U j 1) atTop (𝓝 (limitMap g s 1)) →
        (∀ᶠ j in atTop, CurvatureCap (U j) (Ioo (-1:ℝ) 1) C) →
        (∀ᶠ j in atTop, OldTipControl (U j) L M) → ∀ᶠ j in atTop, prop (U j)) :
      ∀ᶠ n in atTop, ∀ s∈I, prop (F n s) := by
    apply compact_eventual_test hI
    intro s hs ns ss hns hss
    have hss' := hss.mono_right (nhdsWithin_mono _ hsub)
    let U := fun j => F (ns j) (ss j)
    have hcap : ∀ᶠ j in atTop, CurvatureCap (U j) (Ioo (-1:ℝ) 1) C ∧ OldTipControl (U j) L M := by
      filter_upwards [hns.eventually hdata,(tendsto_nhdsWithin_iff.mp hss').2] with j hj hi
      exact ⟨(hj _ hi).1,(hj _ hi).2.1⟩
    have hmove : MovingSpace U (limitMap g s) := by
      apply moving_space_of_cap (zero_le_one.trans hC) (hcap.mono fun _ h => h.1)
        (fun x hx => lanfordRealCoeffMap_analyticAt _ (abs_lt.mpr hx).le)
      intro x hx hn ks xs hks hxs
      exact hlim s (hsub hs) x (Ioo_subset_Icc_self hx) hn (ns ∘ ks) (ss ∘ ks) xs
        (hns.comp hks) (hss'.comp hks) (tendsto_nhdsWithin_iff.mpr
          ⟨hxs,hxs.eventually (Icc_mem_nhds hx.1 hx.2)⟩)
    exact ht s hs U hmove (hlim s (hsub hs) 1 (by norm_num) one_ne_zero ns ss _
      hns hss' (tendsto_const_nhdsWithin (by norm_num))) (hcap.mono fun _ h => h.1)
      (hcap.mono fun _ h => h.2)
  have low := htransfer (Icc (884/10000:ℝ) (14/100)) isCompact_Icc
    (Icc_subset_Icc_right (by norm_num [lanfordDepth32High])) (SignedMark true) (by
      intro s hs U h _ _ ht
      exact (ht.and (h.strip (low_outer_reference g hp hn hLo hHi hs).2.2)).mono
        fun _ hi => signed_of_strip hi.1 hi.2)
  have high := htransfer (Icc (16/100:ℝ) (2057/5000)) isCompact_Icc
    (Icc_subset_Icc (by norm_num) (by norm_num [lanfordDepth32High])) (SignedMark false) (by
      intro s hs U h _ _ ht
      exact (ht.and (h.strip (high_outer_reference g hp hn hs))).mono
        fun _ hi => signed_of_strip hi.1 hi.2)
  have edge := htransfer (Icc (2057/5000:ℝ) lanfordDepth32High) isCompact_Icc
    (Icc_subset_Icc_left (by norm_num)) (SignedMark false) (by
      intro s hs U h hend hcap ht
      have hi : s∈lanfordExtendedCrossing := ⟨hs.1,hs.2.trans (by norm_num [lanfordDepth32High])⟩
      obtain ⟨he,ha,hb⟩ := center_edge_bounds ((g.extended_crossing_chords hp hn 12 (by decide)).1 s hi)
      have h1 := h.slope_bound hcap (a:= -1/100) (b:=0) (by norm_num)
        (Ioo_subset_Ioo (by norm_num) (by norm_num)) (fun _ hx => hx.2.ne) ha
        (by norm_num : (1:ℝ)/10<3/20)
      have h2 := h.slope_bound hcap zero_lt_one (Ioo_subset_Ioo (by norm_num) le_rfl)
        (fun _ hx => hx.1.ne') hb (by norm_num : (5:ℝ)<6)
      filter_upwards [ht,hend.eventually (lt_mem_nhds he),h1,h2] with j hj he' ha' hb' x hx
      have hle := hj.decreasing (Ioc_subset_Icc_self hx.2.1) (by norm_num) hx.2.1.2
      rw [hx.2.2] at hle
      exact ⟨(by norm_num : -(1:ℝ)/5< -1/100).trans (he'.trans_le hle),edge_at_mark hj hx he' ha' hb'⟩)
  filter_upwards [low,high,edge] with n hl hh he s hs
  refine ⟨fun h => hl s ⟨hs.1,h⟩,fun h => ?_⟩
  rcases le_total s ((2057:ℝ)/5000) with h'|h'
  · exact hh s ⟨h,h'⟩
  · exact he s ⟨h',hs.2⟩

#print axioms full_outer_exclusion
end
end FeigenbaumTangency.LanfordFlipBox
