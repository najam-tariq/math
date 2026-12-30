import Witness.FiniteContactLimit

namespace FeigenbaumTangency.LanfordFlipBox
open Set Function Filter
open scoped Topology
noncomputable section

variable {p : WienerCoeffs} (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hn : lanfordWeightedNewton p=p)
    {G : ℝ→ℝ→ℝ} {c : ℝ} (hc : c<0) (D : LanfordCertifiedNegativeFamily g G c)
    (hLam : g.lam≤5)

include hp hn hc D hLam

theorem moving_contact_positive {s x : ℝ} (hs : s∈Ioo (14/100:ℝ) (16/100)) (hx : x∈well)
    {ns : ℕ→ℕ} {ss xs : ℕ→ℝ}
    (hns : Tendsto ns atTop atTop) (hss : Tendsto ss atTop (𝓝[trialBand] s))
    (hxs : Tendsto xs atTop (𝓝 x)) :
    ∀ᶠ j in atTop, 0<finiteContact (timeReturn G g.lam (ns j)) (g.trialAmplitude c (ss j)) (xs j) := by
  have hh := moving_contact g hp hn hc D hLam hs hx hns hss hxs
  have hnear := hh.eventually (lt_mem_nhds (show -(1:ℝ)/10<0 by norm_num))
  rw [twoScale,eventually_curry_iff] at hnear
  have hsub : 𝓝[>] s≤𝓝[Icc (14/100:ℝ) (16/100)] s := by
    rw [nhdsWithin_eq_nhds.mpr (Icc_mem_nhds hs.1 hs.2)]
    exact nhdsWithin_le_nhds
  have hform := (reference_contact_chords g hp hn (Ioo_subset_Icc_self hs)).filter_mono hsub
  obtain ⟨_,_,_,hLip⟩ := amplitude_local_slope g hp hn hc hLam hs
  obtain ⟨t,ht,hf,hl,hst⟩ := (hnear.and (hform.and (hLip.and self_mem_nhdsWithin))).exists
  have hpos : 0<slope (g.trialAmplitude c) s t :=
    (slope_pos_iff_of_le (le_of_lt hst)).mpr hl.1
  have hbound := hf (ne_of_gt hst) _ hx
  filter_upwards [ht] with j hj
  apply pos_of_mul_pos_right _ hpos.le
  exact (show ∀ u v : ℝ, -(1:ℝ)/10<u-v → 1/10<v → 0<u by
    intro u v h₁ h₂; linarith only [h₁,h₂]) _ _ hj hbound

theorem finite_contact_positive :
    ∀ᶠ n in atTop, ∀ z∈trialBox, neutralPoint (flipReturn g G c n) z →
      z.1∈Ioo (14/100:ℝ) (16/100) ∧
      0<finiteContact (timeReturn G g.lam n) (g.trialAmplitude c z.1) z.2 := by
  obtain ⟨X,_,hX,_,s,hs,he,_,_⟩ := unique_reference_flip g hp hn
  obtain ⟨hx,hper,_⟩ := hX s (Ioo_subset_Icc_self hs)
  have hfix := isPeriodicPt_minimalPeriod (limitMap g s) (X s)
  change minimalPeriod (limitMap g s) (X s)=2 at hper
  rw [hper] at hfix
  have hpair : (s,X s)∈trialBox ∧ neutralPoint (limitMap g) (s,X s) :=
    ⟨⟨Ioo_subset_Icc_self hs,hx⟩,hfix,he⟩
  apply compact_eventual_test (isCompact_Icc.prod isCompact_Icc)
  intro z hz ns zs hns hzs
  have hlim := (tendsto_nhdsWithin_iff.mp hzs).1
  have hxs : Tendsto (fun j => (zs j).2) atTop (𝓝 z.2) := continuous_snd.continuousAt.tendsto.comp hlim
  obtain ⟨_,hR,hM⟩ := actual_flip_moving_twice g hp hn hc D z hz ns zs hns hzs
  by_cases hr : twiceMap (limitMap g) z=z.2
  · by_cases hm : twiceMult (limitMap g) z= -1
    · have heq := (unique_neutral_point_in_box g hp hn).unique (show z∈trialBox ∧
        neutralPoint (limitMap g) z from ⟨hz,hr,hm⟩) hpair
      have hsi : z.1∈Ioo (14/100:ℝ) (16/100) := by rw [heq]; exact hs
      have hss : Tendsto (fun j => (zs j).1) atTop (𝓝[trialBand] z.1) :=
        tendsto_nhdsWithin_iff.mpr ⟨continuous_fst.continuousAt.tendsto.comp hlim,
          (tendsto_nhdsWithin_iff.mp hzs).2.mono fun _ h => h.1⟩
      have hpos := moving_contact_positive g hp hn hc D hLam hsi hz.2 hns hss hxs
      filter_upwards [hpos,(tendsto_nhdsWithin_iff.mp hss).1.eventually
        (Ioo_mem_nhds hsi.1 hsi.2)] with j hj hloc _
      exact ⟨hloc,hj⟩
    · filter_upwards [hM.eventually_ne hm] with j hj h'
      exact (hj h'.2).elim
  · filter_upwards [(hR.sub hxs).eventually_ne (sub_ne_zero.mpr hr)] with j hj h'
    exact (hj (sub_eq_zero.mpr h'.1)).elim

#print axioms moving_contact_positive
#print axioms finite_contact_positive
end
end FeigenbaumTangency.LanfordFlipBox
