import Witness.ContactTransferAlgebra
import Witness.LanfordActualFlipSlopes
import Witness.LanfordAmplitudeSlope

namespace FeigenbaumTangency.LanfordFlipBox
open Set Function Filter
open scoped Topology
noncomputable section

def timeReturn (G : ℝ→ℝ→ℝ) (lam : ℝ) (n : ℕ) (t : ℝ) :=
  finiteNormalizedTimeReturn G (n+32) (-t*((Real.sqrt lam)⁻¹)^n)

variable {p : WienerCoeffs} (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hn : lanfordWeightedNewton p=p)
    {G : ℝ→ℝ→ℝ} {c : ℝ} (hc : c<0) (D : LanfordCertifiedNegativeFamily g G c)

include hp hn hc

theorem amplitude_local_slope (hLam : g.lam≤5) {s : ℝ} (hs : s∈Ioo (14/100:ℝ) (16/100)) :
    let A := g.trialAmplitude c
    ContinuousAt A s ∧ ∃ L>0, ∀ᶠ t in 𝓝[>] s, A s<A t ∧ slope A s t≤L := by
  intro A
  let J := Icc (0:ℝ) (5/12)
  have hs0 := (by norm_num : (0:ℝ)<14/100).trans hs.1
  have hJ : J∈𝓝 s := Icc_mem_nhds hs0 (hs.2.trans (by norm_num))
  have hsj : s∈J := mem_of_mem_nhds hJ
  obtain ⟨hC,hMono,_,hPos⟩ := g.trialAmplitude_extended hp hn hc
  let B := 2*|g.seedCoord 1|/|c|
  have hAs : 0<A s := hPos s hsj hs0
  have hB : 0<B := div_pos (mul_pos (by norm_num) (abs_pos.mpr (g.seedSlope_neg hp hn).ne))
    (abs_pos.mpr hc.ne)
  have hsq (u : ℝ) (hu : u∈J) (hu0 : 0<u) : A u^2=g.κ (g.seedCoord u)/c := by
    have h := ((g.extended_seed_preparation hp hn).2 u hu).2.1 hu0
    exact Real.sq_sqrt (div_pos_of_neg_of_neg h.2 hc).le
  refine ⟨hC.continuousAt hJ,B/A s,div_pos hB hAs,?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds hJ,self_mem_nhdsWithin] with t ht hgt
  have hst : s<t := hgt
  have ham : A s<A t := hMono hsj ht hst
  have hL := g.phase_small_lipschitz hp hLam (g.trial_seed_abs_small hsj) (g.trial_seed_abs_small ht)
  have he : |g.seedCoord t-g.seedCoord s|=|g.seedCoord 1| * (t-s) := by
    rw [g.seedCoord_linear t,g.seedCoord_linear s,←mul_sub,abs_mul,abs_of_pos (sub_pos.mpr hst)]
  rw [he] at hL
  have hd : |A t^2-A s^2|≤B*(t-s) := by
    rw [hsq _ ht (hs0.trans hst),hsq _ hsj hs0,←sub_div,abs_div]
    exact (div_le_div_of_nonneg_right hL (abs_nonneg c)).trans_eq (by unfold B; ring)
  refine ⟨ham,?_⟩
  rw [slope_def_field,div_le_div_iff₀ (sub_pos.mpr hst) hAs]
  have hpos := mul_nonneg (sub_nonneg.mpr ham.le) (hAs.trans ham).le
  linarith only [hpos,(abs_le.mp hd).2]

include D

theorem flip_time_caps :
    let A := g.trialAmplitude c
    ∃ M≥1, ∀ᶠ n in atTop, ∀ t∈Icc (A (14/100)) (A (16/100)),
      LiftBudget (timeReturn G g.lam n) M t := by
  intro A
  obtain ⟨M,hM,hJet⟩ := actual_flip_jet_lifts g hp hn hc D
  have hC : ContinuousOn A trialBand :=
    (g.trialAmplitude_extended hp hn hc).1.mono (Icc_subset_Icc (by norm_num) (by norm_num))
  refine ⟨M,hM,?_⟩
  filter_upwards [hJet] with n h t ht
  obtain ⟨s,hs,rfl⟩ := intermediate_value_Icc (by norm_num : (14/100:ℝ)≤16/100) hC ht
  exact h _ hs

theorem moving_second {s x : ℝ} (hs : s∈trialBand) (hx : x∈Ioo (-1:ℝ) 1) (hx0 : x≠0)
    {ns : ℕ→ℕ} {ss xs : ℕ→ℝ}
    (hns : Tendsto ns atTop atTop) (hss : Tendsto ss atTop (𝓝[trialBand] s))
    (hxs : Tendsto xs atTop (𝓝 x)) :
    Tendsto (fun j => deriv (deriv (flipReturn g G c (ns j) (ss j))) (xs j)) atTop
      (𝓝 (deriv (deriv (limitMap g s)) x)) := by
  let F := limitMap g s
  have hF : AnalyticAt ℝ F x := lanfordRealCoeffMap_analyticAt _ (abs_lt.mpr hx).le
  let C := |deriv (deriv (deriv F)) x|+1
  have hC : 0≤C := by unfold C; positivity
  have hbound : ∀ᶠ z in 𝓝 x, |deriv (deriv (deriv F)) z|<C :=
    hF.deriv.deriv.deriv.continuousAt.abs.tendsto.eventually
      (gt_mem_nhds (lt_add_one _))
  obtain ⟨u,v,_,hI,hsub⟩ := exists_Icc_mem_subset_of_mem_nhds
    (inter_mem (Ioo_mem_nhds hx.1 hx.2) hbound)
  have hcF : CurvatureCap (deriv F) (Icc u v) C := by
    intro z hz
    have ha : AnalyticAt ℝ F z := lanfordRealCoeffMap_analyticAt _ (abs_lt.mpr (hsub hz).1).le
    exact ⟨ha.deriv.differentiableAt,ha.deriv.deriv.differentiableAt,(show
      |deriv (deriv (deriv F)) z|<C from (hsub hz).2).le⟩
  obtain ⟨M,hM,hJet⟩ := actual_flip_jet_lifts g hp hn hc D
  let H := fun j => flipReturn g G c (ns j) (ss j)
  have cap : ∀ᶠ j in atTop, CurvatureCap (deriv (H j)) (Icc u v) M := by
    filter_upwards [hns.eventually hJet,(tendsto_nhdsWithin_iff.mp hss).2] with j hj ht
    have hL : LiftBudget (timeReturn G g.lam (ns j)) M (g.trialAmplitude c (ss j)) := hj _ ht
    exact fun z hz => hL.space.1 z (hsub hz).1
  have hV : ∀ᶠ z in 𝓝 x, Tendsto (fun j => deriv (H j) z-deriv F z) atTop (𝓝 0) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2,eventually_ne_nhds hx0] with z hz hne
    have ht := (actual_flip_moving_C1 g hp hn hc D hs hz hne hns hss tendsto_const_nhds).2
    have htz : Tendsto (fun j => deriv (H j) z) atTop (𝓝 (deriv F z)) := ht
    simpa only [sub_self] using htz.sub_const (deriv F z)
  have hlim := transfer_derivative_difference (G:=fun _ => deriv F) (convex_Icc u v) hI hxs
    (zero_le_one.trans hM) hC cap (.of_forall fun _ => hcF) hV
  have hh := hlim.add_const (deriv (deriv F) x)
  simpa only [sub_add_cancel,zero_add] using hh

#print axioms amplitude_local_slope
#print axioms flip_time_caps
#print axioms moving_second
end
end FeigenbaumTangency.LanfordFlipBox
