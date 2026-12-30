import Witness.OuterFlipDomain
import Witness.OuterFlipTransfer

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

theorem full_old_regularity :
    let F := flipReturn g G c
    OldParamMovingLimit fullOldBand F (limitMap g) ∧
    ∃ C≥1, ∃ L M : ℝ, ∀ᶠ n : ℕ in atTop, ∀ s∈fullOldBand,
      CurvatureCap (F n s) (Ioo (-1:ℝ) 1) C ∧ OldTipControl (F n s) L M ∧
      (∀ x∈Icc (-1:ℝ) 1, ContinuousWithinAt (fun z : ℝ×ℝ => F n z.1 z.2) (fullOldBand ×ˢ Icc (-1:ℝ) 1) (s,x)) ∧
      ∀ j<n+32, finiteNormalizedTimeReturn G j
        (-(g.trialAmplitude c s)*((Real.sqrt g.lam)⁻¹)^n) 1<0 := by
  intro F
  obtain ⟨B,hB,hBudget⟩ := D.local_jets
  let A := g.trialAmplitude c
  have hSub : fullOldBand⊆Ioc (0:ℝ) (5/12) := fun _ hs =>
    ⟨(by norm_num : (0:ℝ)<884/10000).trans_le hs.1,
      hs.2.trans (by norm_num [lanfordDepth32High])⟩
  have hWide : fullOldBand⊆Icc (883/10000:ℝ) (5/12) := Icc_subset_Icc
    (by norm_num) (by norm_num [lanfordDepth32High])
  have hW := full_old_windows g hp hn hLo hHi
  obtain ⟨hMove,hPre,hTip⟩ := g.actual_moving_itinerary_with_tip (N:=32)
    hp hn isCompact_Icc hSub hc D.width_pos D.match_local D.local_prefix
    (fun j hj s hs => hW j hj s (hWide hs)) (-1) (by norm_num)
  obtain ⟨L,M,ht⟩ := hTip D.tipBound D.local_tip
  obtain ⟨C,hC,hJets⟩ := g.actual_return_jets_of_windows hp hn hc D.width_pos
    (u:=883/10000) (v:=5/12) (by norm_num) (by norm_num) le_rfl
    hW D.match_local hB hBudget D.local_tip
  obtain ⟨hAC,hMono,_⟩ := g.trialAmplitude_extended hp hn hc
  refine ⟨by simpa only [F,flipReturn,limitMap,neg_one_mul] using hMove 32 le_rfl,C,hC,L,M,?_⟩
  filter_upwards [hJets,hPre,ht] with n hj hP hT s hs
  have hS : s∈Icc (0:ℝ) (5/12) := Ioc_subset_Icc_self (hSub hs)
  have ha : A (883/10000)<A s := hMono (by norm_num [Set.mem_Icc]) hS
    ((by norm_num : (883/10000:ℝ)<884/10000).trans_le hs.1)
  have hb : A s<A (5/12) := hMono hS (by norm_num [Set.mem_Icc])
    (hs.2.trans_lt (by norm_num [lanfordDepth32High]))
  have hi : A s∈interior (Icc (A (883/10000)) (A (5/12))) := by
    rw [interior_Icc]; exact ⟨ha,hb⟩
  obtain ⟨P,hLift,hJ⟩ := hj (A s) hi
  refine ⟨?_,by simpa only [F,flipReturn,neg_one_mul] using hT s hs,?_,
    by simpa only [neg_one_mul] using hP s hs⟩
  · intro x hx
    let R := fun y => P (A s,y)
    have hEq : R=ᶠ[𝓝 x] F n s := by
      filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy
      exact hLift.agrees.self_of_nhds hy
    have hSmooth : ContDiff ℝ shapeSmoothOrder R :=
      hLift.smooth.comp (contDiff_const.prodMk contDiff_id)
    have hJet := hJ.map 2 (by decide) x (Ioo_subset_Icc_self hx)
    rw [show (2:ℕ)=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one,hEq.deriv.deriv_eq] at hJet
    exact ⟨(hSmooth.differentiable (by simp [shapeSmoothOrder]) x).congr_of_eventuallyEq hEq.symm,
      ((contDiff_infty_iff_deriv.mp hSmooth).2.differentiable (by simp) x).congr_of_eventuallyEq
        hEq.deriv.symm,hJet⟩
  · intro x hx
    let T := fun z : ℝ×ℝ => (A z.1,z.2)
    have hA : ContinuousOn (fun z : ℝ×ℝ => A z.1) (fullOldBand ×ˢ Icc (-1:ℝ) 1) :=
      hAC.comp continuous_fst.continuousOn (fun _ hz => Ioc_subset_Icc_self (hSub hz.1))
    have hcont := (hA.prodMk continuous_snd.continuousOn) (s,x) ⟨hs,hx⟩
    have hcomp : ContinuousWithinAt (P ∘ T) (fullOldBand ×ˢ Icc (-1:ℝ) 1) (s,x) :=
      hLift.smooth.continuous.continuousAt.comp_continuousWithinAt hcont
    apply hcomp.congr_of_eventuallyEq_of_mem _ (show (s,x)∈fullOldBand ×ˢ Icc (-1:ℝ) 1 from ⟨hs,hx⟩)
    filter_upwards [(hA (s,x) ⟨hs,hx⟩).tendsto.eventually hLift.agrees,self_mem_nhdsWithin] with z he hz
    exact (he hz.2).symm

#print axioms full_old_regularity
end
end FeigenbaumTangency.LanfordFlipBox
