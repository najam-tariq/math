import Witness.FiniteFlipHigherJets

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

set_option maxHeartbeats 800000 in
theorem moving_velocity {s x : ℝ} (hs : s∈Ioo (14/100:ℝ) (16/100))
    (hx : x∈Ioo (-1:ℝ) 1) (hx0 : x≠0)
    {ns : ℕ→ℕ} {ss xs : ℕ→ℝ}
    (hns : Tendsto ns atTop atTop) (hss : Tendsto ss atTop (𝓝[trialBand] s))
    (hxs : Tendsto xs atTop (𝓝 x)) :
    let A := g.trialAmplitude c
    let V := fun j => timeVelocity (timeReturn G g.lam (ns j)) (A (ss j))
    let W := fun t => lanfordRealCoeffDirection (slope (g.orbit 32) s t)
    Tendsto (fun w : ℝ×ℕ => slope A s w.1*V w.2 (xs w.2)-W w.1 x) (twoScale s) (𝓝 0) ∧
      Tendsto (fun w : ℝ×ℕ => slope A s w.1*deriv (V w.2) (xs w.2)-deriv (W w.1) x)
        (twoScale s) (𝓝 0) := by
  intro A V W
  let I := Icc (A (14/100)) (A (16/100))
  let F := fun j => timeReturn G g.lam (ns j)
  have hIn : ∀ᶠ t in 𝓝[>] s, t∈trialBand :=
    mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)
  obtain ⟨hA,L,hL,hLip⟩ := amplitude_local_slope g hp hn hc hLam hs
  obtain ⟨M,hM,hcap⟩ := flip_time_caps g hp hn hc D
  have hMono : StrictMonoOn A trialBand :=
    (g.trialAmplitude_extended hp hn hc).2.1.mono (Icc_subset_Icc (by norm_num) (by norm_num))
  have hI (t : ℝ) (ht : t∈trialBand) : A t∈I :=
    ⟨hMono.monotoneOn (by norm_num [trialBand]) ht ht.1,
      hMono.monotoneOn ht (by norm_num [trialBand]) ht.2⟩
  have hs' : ∀ᶠ t in 𝓝[>] s, A t∈I ∧ A s<A t ∧ slope A s t≤L := by
    filter_upwards [hIn,hLip] with t ht he
    exact ⟨hI _ ht,he⟩
  obtain ⟨B,hB⟩ := reference_chords_bounded g hp hn s
  have hBd : ∀ᶠ t in 𝓝[>] s, ‖slope (g.orbit 32) s t‖≤ max 0 B := by
    have hf : 𝓝[>] s≤𝓝[trialBand] s := le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hIn)
    filter_upwards [hB.filter_mono hf,self_mem_nhdsWithin] with t ht hlt
    exact (ht (ne_of_gt hlt)).trans (le_max_right _ _)
  let T := fun j => A (ss j)
  have hT : Tendsto T atTop (𝓝 (A s)) := hA.tendsto.comp (tendsto_nhdsWithin_iff.mp hss).1
  have hTmem : ∀ᶠ j in atTop, T j∈I :=
    (tendsto_nhdsWithin_iff.mp hss).2.mono fun _ ht => hI _ ht
  have hD : ∀ᶠ j in atTop, ∀ t∈I, LiftBudget (F j) M t := hns.eventually hcap
  have hnear : ∀ᶠ y in 𝓝 x, y∈Ioo (-1:ℝ) 1 ∧ y≠0 :=
    (show ∀ᶠ y in 𝓝 x, y∈Ioo (-1:ℝ) 1 from Ioo_mem_nhds hx.1 hx.2).and (eventually_ne_nhds hx0)
  refine lift_velocity_comparison (A:=A) (Q:=g.orbit 32) (U:=F) (T:=T) (u:=xs) (s:=s) (x:=x) (zero_le_one.trans hM)
    hL (le_max_left 0 B) (convex_Icc _ _) (abs_lt.mpr hx) hxs hA hs' hBd hT hTmem hD ?_ ?_
  · filter_upwards [hnear] with y hy
    simpa only [flipReturn,limitMap,F,T,timeReturn,A] using (actual_flip_moving_C1 g hp hn hc D (Ioo_subset_Icc_self hs) hy.1 hy.2
      hns hss (tendsto_const_nhds (x:=y))).1
  · filter_upwards [hnear] with y hy
    filter_upwards [hIn] with t ht
    simpa only [flipReturn,limitMap,F,T,timeReturn,A] using (actual_flip_moving_C1 g hp hn hc D ht hy.1 hy.2
      hns (tendsto_const_nhdsWithin ht) (tendsto_const_nhds (x:=y))).1

#print axioms moving_velocity
end
end FeigenbaumTangency.LanfordFlipBox
