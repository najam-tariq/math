import Witness.LanfordActualFlipUniformReadout
import Witness.LanfordActualBulkReturnJets

namespace FeigenbaumTangency.LanfordFlipBox

open Set Filter
open scoped Topology
noncomputable section

/-- Transport the local jet budget to the actual finite-depth spatial
second derivatives on the whole flip interval. The interval used for
transport is larger than the flip interval, so its endpoint amplitudes
are also covered by the smooth lifts. -/
theorem actual_flip_jet_lifts {p : WienerCoeffs} (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hn : lanfordWeightedNewton p=p)
    {G : ℝ→ℝ→ℝ} {c : ℝ} (hc : c<0) (D : LanfordCertifiedNegativeFamily g G c) :
    ∃ C≥1, ∀ᶠ n : ℕ in atTop, ∀ s∈Icc (14/100:ℝ) (16/100), ∃ H,
      OldSmoothReturnLift H
        (fun t => finiteNormalizedTimeReturn G (n+32) (-t*((Real.sqrt g.lam)⁻¹)^n)) (g.trialAmplitude c s) ∧
      OldReturnTimeBudget H (g.trialAmplitude c s) C := by
  obtain ⟨M,hM,hBudget⟩ := D.local_jets
  let A := g.trialAmplitude c
  let I := Icc (13/100:ℝ) (17/100)
  have hSub : I⊆Icc (8923/100000:ℝ) (2057/5000) := by
    apply Icc_subset_Icc <;> norm_num
  have hRef : LanfordShellReference I := @LanfordShellReference.mono _ _ lanford_full_bulk_reference hSub
  obtain ⟨C,hC,hJets⟩ := g.actual_bulk_return_jets_of_local_budget hp hn hc D.width_pos
    (u:=13/100) (v:=17/100) (by norm_num) (by norm_num) (by norm_num)
    hRef D.match_local hM hBudget D.local_tip
  have hMono := (g.trialAmplitude_extended hp hn hc).2.1
  refine ⟨C,hC,?_⟩
  filter_upwards [hJets] with n hj s hs
  have hS : s∈Icc (0:ℝ) (5/12) :=
    ⟨(by norm_num : (0:ℝ)≤14/100).trans hs.1,hs.2.trans (by norm_num)⟩
  have ha : A (13/100)<A s := hMono
    (by norm_num [Set.mem_Icc]) hS ((by norm_num : (13/100:ℝ)<14/100).trans_le hs.1)
  have hb : A s<A (17/100) := hMono
    hS (by norm_num [Set.mem_Icc]) (hs.2.trans_lt (by norm_num))
  have hA : A s∈interior (Icc (A (13/100)) (A (17/100))) := by rw [interior_Icc]; exact ⟨ha,hb⟩
  exact hj (A s) hA

theorem actual_flip_spatial_second {p : WienerCoeffs} (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hn : lanfordWeightedNewton p=p)
    {G : ℝ→ℝ→ℝ} {c : ℝ} (hc : c<0) (D : LanfordCertifiedNegativeFamily g G c) :
    ∃ C≥1, ∀ᶠ n : ℕ in atTop, ∀ s∈Icc (14/100:ℝ) (16/100), ∀ x∈Ioo (-1:ℝ) 1,
      let f := finiteNormalizedTimeReturn G (n+32) (-(g.trialAmplitude c s)*((Real.sqrt g.lam)⁻¹)^n)
      DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ (deriv f) x ∧ |deriv (deriv f) x|≤C := by
  obtain ⟨C,hC,hJets⟩ := actual_flip_jet_lifts g hp hn hc D
  let A := g.trialAmplitude c
  refine ⟨C,hC,?_⟩
  filter_upwards [hJets] with n hj s hs x hx
  obtain ⟨H,hH,hJ⟩ := hj s hs
  let f := finiteNormalizedTimeReturn G (n+32) (-(A s)*((Real.sqrt g.lam)⁻¹)^n)
  let L := fun x : ℝ => H (A s,x)
  have hEq : L=ᶠ[𝓝 x] f := by
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy
    exact hH.agrees.self_of_nhds hy
  have hSmooth : ContDiff ℝ shapeSmoothOrder L :=
    hH.smooth.comp (contDiff_const.prodMk contDiff_id)
  have hsD := hSmooth.differentiable (by simp [shapeSmoothOrder]) x
  have hd : DifferentiableAt ℝ (deriv L) x :=
    ((contDiff_infty_iff_deriv.mp hSmooth).2.differentiable (by simp)) x
  have hJet := hJ.map 2 (by decide) x (Ioo_subset_Icc_self hx)
  rw [show (2:ℕ)=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one] at hJet
  have hEq' := hEq.deriv
  exact ⟨(hsD.hasDerivAt.congr_of_eventuallyEq hEq.symm).differentiableAt,
    (hd.hasDerivAt.congr_of_eventuallyEq hEq'.symm).differentiableAt,
    hEq'.deriv_eq ▸ hJet⟩

#print axioms actual_flip_jet_lifts
#print axioms actual_flip_spatial_second
end
end FeigenbaumTangency.LanfordFlipBox
