import Witness.OuterFlipExclusion
import Witness.NegativeMarkLift
import Witness.LanfordOldOrbitLifts

namespace FeigenbaumTangency.LanfordFlipBox
open Set Filter Function
open scoped Topology
noncomputable section

variable {p : WienerCoeffs} (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hn : lanfordWeightedNewton p=p)
    (hLo : (4669201609101:ℝ)/10^12≤g.lam)
    (hHi : g.lam≤(4669201609105:ℝ)/10^12)
    {G : ℝ→ℝ→ℝ} {c : ℝ} (hc : c<0) (D : LanfordCertifiedNegativeFamily g G c)

include hp hn hLo hHi hc D

set_option maxHeartbeats 1600000 in
theorem full_branch_signed :
    ∀ᶠ n in atTop, ∀ b∈lanfordTrialBracket, minimalPeriod (G (signedTime g c n b)) 0=2^(n+33) →
      let τ := signedTime g c n
      let H := flipReturn g G c n
      let I := Icc (884/10000:ℝ) b
      ∃ u : ℝ→ℝ, ContinuousOn u I ∧ u b=0 ∧
        let y := fun s => realReturnScale (G (τ s)) (n+32)*u s
        (∀ s∈I, y s∈uIcc 0 (realReturnScale (G (τ s)) (n+33)) ∧
          minimalPeriod (G (τ s)) (y s)=2^(n+33)) ∧
        (∀ s∈Ico (884/10000:ℝ) b, u s∈Ioo (-(1:ℝ)/5) 0 ∧ twiceMap H (s,u s)=u s ∧
          HasDerivAt ((G (τ s))^[2^(n+33)]) (twiceMult H (s,u s)) (y s)) ∧
        twiceMult H (14/100,u (14/100))< -1 ∧
        ∃ t∈Ioo (14/100:ℝ) (16/100), neutralPoint H (t,u t) ∧
          RegularFlip (timeReturn G g.lam n) (g.trialAmplitude c t) (u t) ∧
          ∀ s∈Ico (884/10000:ℝ) b, twiceMult H (s,u s)= -1 → s=t := by
  obtain ⟨hm,C,_,L,M,hdata⟩ := full_old_regularity g hp hn hLo hHi hc D
  let J := Icc (884/10000:ℝ) (14/100)
  have hj : J⊆fullOldBand := Icc_subset_Icc_right (by norm_num [lanfordDepth32High])
  have hlim : OldParamMovingLimit J (flipReturn g G c) (limitMap g) := by
    intro s hs x hx hx0 ns ss xs hns hss hxs
    exact hm s (hj hs) x hx hx0 ns ss xs hns (hss.mono_right (nhdsWithin_mono _ hj)) hxs
  have hlow := hlim.eventually_tipStepWindow isCompact_Icc (fun s hs => by
    have h := low_outer_reference g hp hn hLo hHi hs
    exact ⟨h.1,h.2.1⟩)
  obtain ⟨_,_,hhigh⟩ := old_branch_estimates g hp hn hc D
  filter_upwards [hdata,hlow,hhigh,D.centers,full_outer_exclusion g hp hn hLo hHi hc D,
    actual_finite_mark g hp hn hc D,actual_flip_image_pos g hp hn hc D,
    unique_finite_flip g hp hn hc D (by linarith only [hHi])] with n hD hl hh hMono hEx hMark hImg hUnique
  intro b hb hPer τ H I
  have h16 : (16/100:ℝ)<b := (by norm_num [lanfordDepth32Low] :
    (16/100:ℝ)<lanfordDepth32Low).trans_le hb.1
  have hI : I⊆fullOldBand := Icc_subset_Icc_right hb.2
  have hB : b∈I := right_mem_Icc.mpr ((by norm_num : (884/10000:ℝ)≤16/100).trans h16.le)
  have hNZ (s : ℝ) (hs : s∈I) : G (τ s) 0≠0 ∧ realReturnScale (G (τ s)) (n+32)≠0 :=
    raw_scale_ne_zero_of_finite_prefix (by omega) (fun j hj => ((hD s (hI hs)).2.2.2 j hj).ne)
  have hCrit : IsPeriodicPt (G (τ b)) (2^(n+33)) 0 := hPer ▸ isPeriodicPt_minimalPeriod _ _
  have hZero : H b 1=0 := (periodic_iff_negative_trial_endpoint
    (G:=G) (t:=τ b) (n:=n+32) (by omega) (fun j hj => ((hD b (hI hB)).2.2.2 j hj).ne)).mp hCrit
  have hneg (s : ℝ) (hs : s∈Ico (884/10000:ℝ) b) : H s 1<0 := by
    rcases le_total s (14/100) with h|h
    · exact (hl s ⟨hs.1,h⟩).1.2
    rcases le_total s lanfordDepth32Low with h'|h'
    · exact (hh s ⟨h,hs.2.le.trans hb.2⟩).2.2.2.1 h'
    have he : H s 1<H b 1 := hMono.1 ⟨h',hs.2.le.trans hb.2⟩ hb hs.2
    exact he.trans_eq hZero
  have hw (s : ℝ) (hs : s∈I) : OldWindow (H s) := by
    rcases le_total s (14/100) with h|h
    · have hi := hl s ⟨hs.1,h⟩
      exact ⟨hi.1.1,hi.1.2.le,hi.2⟩
    have hi := hh s ⟨h,hs.2.trans hb.2⟩
    refine ⟨hi.2.1,?_,hi.2.2.1⟩
    rcases hs.2.eq_or_lt with he|he
    · exact he.symm ▸ hZero.le
    exact (hneg s ⟨hs.1,he⟩).le
  have hTip (s : ℝ) (hs : s∈I) := (hD s (hI hs)).2.1
  have hcont : ContinuousOn (fun z : ℝ×ℝ => H z.1 z.2) (I ×ˢ lanfordOldInterval) :=
    fun z hz => ((hD z.1 (hI hz.1)).2.2.1 z.2 hz.2).mono (fun _ ht => ⟨hI ht.1,ht.2⟩)
  obtain ⟨u,hu,hpnt⟩ := continuous_old_two_cycle (H:=H) hcont hTip hw
  let K := Ico (884/10000:ℝ) b
  have hKI : K⊆I := Ico_subset_Icc_self
  have hTK : trialBand⊆K := fun _ hs => ⟨(by norm_num : (884/10000:ℝ)≤14/100).trans hs.1,
    hs.2.trans_lt h16⟩
  have hmark (s : ℝ) (hs : s∈K) : NegativeMark (H s) (u s) := by
    obtain ⟨hx,hf,_⟩ := hpnt s (hKI hs)
    have ht := hTip s (hKI hs)
    have hw' := hw s (hKI hs)
    refine ⟨⟨hw'.1.trans_le hx.1,lt_of_le_of_ne hx.2 ?_⟩,old_inner ht hw' hx,hf⟩
    intro he
    rw [he,show H s 0=1 from ht.tip] at hf
    exact (hneg s hs).ne hf
  have hwell (s : ℝ) (hs : s∈trialBand) : u s∈well := by
    obtain ⟨X,_,hX,_⟩ := hMark
    have hx : X s∈well := Ioo_subset_Icc_self (hX s hs).1
    have hxm : NegativeMark (H s) (X s) :=
      ⟨⟨(well_sub _ hx).1.1,(well_sub _ hx).2⟩,Ioo_subset_Ioc_self (hImg (s,X s) ⟨hs,hx⟩),(hX s hs).2.1⟩
    rw [(hmark s (hTK hs)).unique hxm (hTip s (hKI (hTK hs)))]
    exact hx
  refine ⟨u,hu,le_antisymm (hpnt b hB).1.2 (hZero ▸ (hpnt b hB).1.1),?_,?_,?_,?_⟩
  · intro s hs
    obtain ⟨h0,hk⟩ := hNZ s hs
    exact lift_two_in_critical_segment h0 hk (hpnt s hs).1 (hpnt s hs).2.2.1
  · intro s hs
    obtain ⟨h0,hk⟩ := hNZ s (hKI hs)
    have hx := hmark s hs
    have hE := hEx s (hI (hKI hs))
    have hd := hx.twice_deriv (hTip s (hKI hs)) (hD s (hI (hKI hs))).1
    refine ⟨⟨?_,hx.1.2⟩,hx.2.2,(neutral_two_scale_lift h0 hk (hpnt s (hKI hs)).2.2.1 hd).2⟩
    rcases le_total s (14/100) with h|h
    · exact (hE.1 h _ hx).1
    rcases le_total (16/100) s with h'|h'
    · exact (hE.2 h' _ hx).1
    exact (by norm_num [commonLeft] : -(1:ℝ)/5<(commonLeft:ℝ)).trans_le (hwell s ⟨h,h'⟩).1
  · have hi : (14/100:ℝ)∈K := hTK (by norm_num [trialBand])
    exact ((hEx _ (hI (hKI hi))).1 le_rfl _ (hmark _ hi)).2
  · obtain ⟨t,ht,x,hx,_,hne,hreg,huniq⟩ := hUnique
    have hti : t∈trialBand := Ioo_subset_Icc_self ht
    have hxi : x∈well := Ioo_subset_Icc_self hx
    have hxm : NegativeMark (H t) x := ⟨⟨(well_sub _ hxi).1.1,(well_sub _ hxi).2⟩,
      Ioo_subset_Ioc_self (hImg (t,x) ⟨hti,hxi⟩),hne.1⟩
    have he := hxm.unique (hmark t (hTK hti)) (hTip t (hKI (hTK hti)))
    subst x
    refine ⟨t,ht,hne,hreg,?_⟩
    intro s hs he
    have hE := hEx s (hI (hKI hs))
    have hx := hmark s hs
    have hi : s∈trialBand := by
      constructor
      · by_contra! h
        exact (show twiceMult H (s,u s)< -1 from (hE.1 h.le _ hx).2).ne he
      · by_contra! h
        exact (show -1<twiceMult H (s,u s) from (hE.2 h.le _ hx).2).ne' he
    exact congrArg Prod.fst (huniq (s,u s) ⟨hi,hwell s hi⟩ ⟨hx.2.2,he⟩)

#print axioms full_branch_signed
end
end FeigenbaumTangency.LanfordFlipBox
