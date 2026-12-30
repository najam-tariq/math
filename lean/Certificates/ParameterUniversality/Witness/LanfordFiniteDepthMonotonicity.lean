import Witness.LanfordLocalItinerary
import Witness.LanfordMatchedEndpointCurvature
import Witness.LanfordActualLocalCurvature
import Witness.LanfordActualSignedUniformLocal
import Witness.LanfordActualSignedCenters

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology
noncomputable section

private theorem coeffJet_ne_zero_at_endpoint {e : WienerCoeffs} (he : e 0 ≠ 0) :
    oldCoeffJetLinear e ≠ 0 := by
  intro hz
  let h := oldCoeffSmoothDirection e
  have hN : oldDirectionJetNorm 4 h=0 := by
    change ‖oldCoeffJetLinear e‖=0
    change ‖((oldCoeffJetLinear e : CompletedOldRealJets 4):OldRealFullJets 4)‖=0
    rw [hz,Submodule.coe_zero,norm_zero]
  have hh := oldDirectionJetNorm_bound 4 h 0 (by norm_num) 1 (by norm_num)
  rw [iteratedDeriv_zero,hN] at hh
  change |(oldCoeffSmoothDirection e).val 1| ≤ 0 at hh
  rw [oldCoeffSmoothDirection_eqOn e (by norm_num : (1:ℝ)∈Icc (-1:ℝ) 1),
    oldCoeffDirection_one,abs_neg,abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 10)] at hh
  have hAbs : |e 0| ≤ 0 := by linarith only [hh]
  exact he (abs_eq_zero.mp (le_antisymm hAbs (abs_nonneg _)))

/-- Matching, tip control and negative finite-depth uniqueness
for the very same calibrated signed family. Keeping these together
allows the bulk and inherited-root certificates to use that family. -/
structure LanfordCertifiedNegativeFamily {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p) (G : ℝ → ℝ → ℝ) (c : ℝ) where
  width : ℝ
  width_pos : 0 < width
  tipBound : ℝ
  match_local : ∀ ε>0, ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, |τ|≤width →
    ∀ x : ℝ, |x|≤lanfordPhaseRadius → g.K*|x|≤(1:ℝ)/2 → g.κ x=c*τ^2 →
    ∀ y∈Icc (-1:ℝ) 1, |finiteNormalizedTimeReturn G n (τ*((Real.sqrt g.lam)⁻¹)^n) y-
      lanfordRealCoeffMap (g.Γ x) y|≤ε
  local_itinerary : ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, |τ|≤width → ∀ k≤n,
    ItineraryStep (finiteNormalizedTimeReturn G k (τ*((Real.sqrt g.lam)⁻¹)^n))
  local_prefix : ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, |τ|≤width → ∀ k≤n,
    finiteNormalizedTimeReturn G k (τ*((Real.sqrt g.lam)⁻¹)^n) 1<0
  local_tip : ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, |τ|≤width →
    OldTipControl (finiteNormalizedTimeReturn G n (τ*((Real.sqrt g.lam)⁻¹)^n)) tipBound tipBound
  local_jets : ∃ M≥1, ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, |τ|≤width →
    ∃ H, OldSmoothReturnLift H (fun t => finiteNormalizedTimeReturn G n (t*((Real.sqrt g.lam)⁻¹)^n)) τ ∧
      OldReturnTimeBudget H τ M
  centers : ∀ᶠ n : ℕ in atTop,
    StrictMonoOn (fun s => lanfordScaledNegativeEndpoint G g.lam n (g.trialAmplitude c s)) lanfordTrialBracket ∧
    ∃! s : ℝ, s∈lanfordTrialBracket ∧
      minimalPeriod (G (-(g.trialAmplitude c s)*((Real.sqrt g.lam)⁻¹)^n)) (0:ℝ)=2^(n+33)

set_option maxHeartbeats 1200000 in
/-- The actual negative scaled endpoint has positive secants at
all sufficiently late finite depths on the certified trial bracket. -/
theorem exists_lanford_certified_negative_family :
    ∃ p∈Metric.ball lanfordWeightedCenter ((6:ℝ)/10000), lanfordWeightedNewton p=p ∧
      ∃ F a ψ W U q, ∃ _B : LanfordBranchSetup (p 0) (fun n => p (n+1)) F a ψ W U q,
        ∃ (g : LanfordCertifiedPhaseGraph p) (v b P : ℝ→ℝ) (Φ : ℝ→ℝ→ℝ),
          (4669201609101:ℝ)/10^12≤ g.lam ∧ g.lam≤(4669201609105:ℝ)/10^12 ∧
          PositiveVelocityFlow (v-b) (-a) 1 P Φ ∧
          ContDiff ℝ shapeSmoothOrder v ∧ IsOddField v ∧
          AnalyticQuadraticConjugateData F v b Φ ∧
          ∃ c<0, Nonempty (LanfordCertifiedNegativeFamily g (oddQuadraticConjugate F v Φ) c) := by
  obtain ⟨p,hp,hNewton,F,a,ψ,W,U,q,B,N,L,ell,e,lam,hLam,hLv,hHead,hAv,hStable,
    hN,_,hAgree,_,hLeft,hFamilies⟩ := exists_lanford_actual_signed_analytic_tangency
  have hpB := Metric.ball_subset_closedBall hp
  have hpFix : lanfordWeightedReturn p=p := by
    unfold lanfordWeightedReturn
    rw [lanfordWeightedNewton_fixed_implies_return_fixed hNewton]
    apply lp.ext
    funext n
    cases n with
    | zero => rw [lanfordWeight_zero,lanfordUnweight_zero]; ring
    | succ n => rw [lanfordWeight_tail,lanfordUnweight_tail]
  obtain ⟨g⟩ := exists_lanford_certified_phase_graph hpB hNewton hpFix
  have hFixed := B.fixed_equation_of_weighted_fixed (Metric.mem_closedBall.mp hpB) hNewton
  have hRealFix := B.normalized_return_fixed_of_equation hFixed
  obtain ⟨D,hD,hDpow⟩ := hStable (99/100) (by norm_num)
  have hS : ∃ C : ℝ, ∀ z : CompletedOldRealJets 4, L z=0 → ∀ n : ℕ,
      ‖((B.realJetLinearReturn 4)^[n]) z‖ ≤ C*((99:ℝ)/100)^n*‖z‖ := ⟨D,hDpow⟩
  have hgLam := g.lam_lower
  have hgBig : 1 < g.lam := by linarith only [hgLam]
  have hge : g.e ≠ 0 := by
    intro h
    have hh := g.left_e
    rw [h,map_zero] at hh
    exact zero_ne_one hh
  have hgHead := lanford_expanding_vector_head_ne_zero (Metric.mem_closedBall.mp hpB) hgLam hge g.right_eigen
  have hgJ := coeffJet_ne_zero_at_endpoint hgHead
  have hgAv : B.realJetLinearReturn 4 (oldCoeffJetLinear g.e)=g.lam • oldCoeffJetLinear g.e := by
    rw [B.realJetLinearReturn_intertwines_coefficient hp,g.right_eigen,map_smul]
  have hRateEq : g.lam=lam := expanding_rate_eq_of_left_kernel (E:=CompletedOldRealJets 4)
    (α:=g.lam) (β:=lam) (e:=oldCoeffJetLinear g.e) (B.realJetLinearReturn 4) L hgJ hgBig hgAv hLeft hS
  have ⟨hRateLo,hRateHi,hRate21⟩ := B.signed_expanding_rate_calibrated hp hNewton L hLeft hS
  have hAlign := B.signed_jet_direction_align hp L hgBig g.right_eigen
    (e:=g.e) (f:=oldCoeffJetLinear e) (by rwa [hRateEq]) hLv hS
  let d := (L (oldCoeffJetLinear g.e))⁻¹
  have hLd := expanding_left_evaluation_ne_zero (E:=CompletedOldRealJets 4) (α:=g.lam)
    (e:=oldCoeffJetLinear g.e) (B.realJetLinearReturn 4) L hgJ hgBig hgAv hS
  have hd : d ≠ 0 := inv_ne_zero hLd
  have hAlign' : oldCoeffJetLinear e=d • oldCoeffJetLinear g.e := by
    calc
      oldCoeffJetLinear e = (d * L (oldCoeffJetLinear g.e)) • oldCoeffJetLinear e := by
        rw [show d * L (oldCoeffJetLinear g.e)=1 from inv_mul_cancel₀ hLd,one_smul]
      _ = d • oldCoeffJetLinear g.e := by rw [←smul_smul,←hAlign]
  have hlam : 0 < lam := by linarith only [hLam]
  have hBig : (99:ℝ)/100 < lam := by linarith only [hLam]
  obtain ⟨B₄,hB₄,hB₄pow⟩ := @full_iterate_growth_of_stable (CompletedOldRealJets 4)
    (completedOldRealJetSubmodule 4).normedAddCommGroup (completedOldRealJets_normedSpace 4)
    (B.realJetLinearReturn 4) L (oldCoeffJetLinear e) lam (99/100) D hlam
    ⟨by norm_num,hBig.le⟩ (by linarith only [hD]) hLv hAv hDpow
  obtain ⟨B₃,hB₃,hB₃pow⟩ := B.real_third_jet_power_growth
    (lanford_enclosure_of_weighted_dist (Metric.mem_closedBall.mp hpB)) (by linarith only [hLam])
    (by linarith only [hB₄]) hB₄pow
  obtain ⟨_,_,_,_,_,pol,b,P,Φ,hDir,_,hFlow,hAn,hSign⟩ := hFamilies (-d) (neg_ne_zero.mpr hd)
  let v := fun x => pol.eval x
  let G := oddQuadraticConjugate F v Φ
  let c := N (familySecondTimeJet G)*d/2
  have hc : c < 0 := by
    change 0 < -d*N (familySecondTimeJet G) at hSign
    dsimp only [c]
    linarith only [hSign]
  let ρ := (g.lam-1/100)⁻¹
  have hρD : 1 < g.lam-1/100 := by linarith only [hgLam]
  have hρ : 0 ≤ ρ := inv_nonneg.mpr (zero_lt_one.trans hρD).le
  have hρ' : ρ ≤ 1 := ((inv_lt_one₀ (zero_lt_one.trans hρD)).2 hρD).le
  obtain ⟨β₀,hβ₀,hReach⟩ := B.signed_scaled_uniform_inverse_phase hp hRealFix hAn N hN L
    (oldCoeffJetLinear e) (lam:=g.lam) (e:=g.e) (Γ:=g.Γ) (inv:=g.b) (κ:=g.κ)
    hgBig (by rwa [hRateEq]) hB₃ (by rwa [hRateEq]) hLv (by rwa [hRateEq]) hS hAgree hAlign'
    (r:=lanfordPhaseRadius) (by norm_num : (0:ℝ) ≤ 446250000) g.K_nonneg hρ hρ'
    g.inverse_size g.phase_scale g.phase_quad
    (fun x hx => by simpa only [sub_add_eq_sub_sub] using g.quadratic x hx)
    g.domain g.inverse_return
  obtain ⟨β₁,hβ₁,C,hC,hLocal⟩ := B.signed_family_stays_local_at_scaled_time
    (lanford_enclosure_of_weighted_dist (Metric.mem_closedBall.mp hpB))
    hRealFix hAn hgBig hB₃ (by rwa [hRateEq])
  obtain ⟨β₂,hβ₂,K,hK,hPair⟩ := B.actual_scaled_prefix_uniform_lipschitz
    (lanford_enclosure_of_weighted_dist (Metric.mem_closedBall.mp hpB))
    hRealFix hAn hgBig hB₃ (by rwa [hRateEq])
  obtain ⟨Dtip,_,hDctl⟩ := B.small_even_perturbation_tip_control
  have hRateLo' : (4669201609101:ℝ)/10^12≤ g.lam := by rwa [hRateEq]
  have hRateHi' : g.lam≤(4669201609105:ℝ)/10^12 := by rwa [hRateEq]
  have hRate₄ : 4< g.lam := by linarith only [hRateLo']
  have hRate₅ : g.lam≤5 := by linarith only [hRateHi']
  obtain ⟨β₃,hβ₃,Budget,hB₁,hBudget⟩ := B.actual_scaled_local_time_budget
    (lanford_enclosure_of_weighted_dist (Metric.mem_closedBall.mp hpB))
    hRealFix hAn hRate₄ hRate₅ hB₃ (by linarith only [hB₄])
    (by rwa [hRateEq]) (by rwa [hRateEq])
  let β := min (min β₀ β₁) (min β₂ β₃)
  have hβ : 0<β := lt_min (lt_min hβ₀ hβ₁) (lt_min hβ₂ hβ₃)
  have ha₀ : β≤β₀ := (min_le_left _ _).trans (min_le_left _ _)
  have ha₁ : β≤β₁ := (min_le_left _ _).trans (min_le_right _ _)
  have ha₂ : β≤β₂ := (min_le_right _ _).trans (min_le_left _ _)
  have ha₃ : β≤β₃ := (min_le_right _ _).trans (min_le_right _ _)
  have hMatch (ε : ℝ) (hε : 0<ε) :
      ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, |τ|≤β →
        ∀ x : ℝ, |x|≤ lanfordPhaseRadius → g.K*|x|≤(1:ℝ)/2 → g.κ x=c*τ^2 →
        ∀ y∈Icc (-1:ℝ) 1, |finiteNormalizedTimeReturn G n (τ*((Real.sqrt g.lam)⁻¹)^n) y-
          lanfordRealCoeffMap (g.Γ x) y|≤ε := by
    filter_upwards [hReach ε hε] with n hn τ hτ
    exact hn τ (hτ.trans ha₀)
  have hSteps : ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, |τ|≤β → ∀ k≤n,
      ItineraryStep (finiteNormalizedTimeReturn G k (τ*((Real.sqrt g.lam)⁻¹)^n)) := by
    filter_upwards [hLocal] with n hn τ hτ
    obtain ⟨w,hw⟩ := hn τ (hτ.trans ha₁)
    exact fun k hk => B.itineraryStep_of_close (w k) (hw k hk).2.2.2.2 (hw k hk).1
  have hPrefix : ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, |τ|≤β → ∀ k≤ n,
      finiteNormalizedTimeReturn G k (τ*((Real.sqrt g.lam)⁻¹)^n) 1<0 := by
    filter_upwards [hLocal] with n hn τ hτ
    obtain ⟨w,hw⟩ := hn τ (hτ.trans ha₁)
    exact fun k hk => (hw k hk).2.2.1
  have hTip : ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, |τ|≤β →
      OldTipControl (finiteNormalizedTimeReturn G n (τ*((Real.sqrt g.lam)⁻¹)^n)) Dtip Dtip := by
    filter_upwards [hLocal] with n hn τ hτ
    obtain ⟨w,hw⟩ := hn τ (hτ.trans ha₁)
    have hN := hw n le_rfl
    exact (hDctl (w n) hN.2.2.2.2).congr hN.1
  have hPairs : ∀ᶠ n : ℕ in atTop, ∀ τ₁ τ₂ : ℝ, |τ₁|≤β → |τ₂|≤β → ∀ x∈lanfordOldInterval,
      |finiteNormalizedTimeReturn G n (τ₂*((Real.sqrt g.lam)⁻¹)^n) x-
        finiteNormalizedTimeReturn G n (τ₁*((Real.sqrt g.lam)⁻¹)^n) x|≤ K*|τ₂-τ₁| := by
    filter_upwards [hPair] with n hn τ₁ τ₂ hτ₁ hτ₂ x hx
    exact hn τ₁ τ₂ (hτ₁.trans ha₂) (hτ₂.trans ha₂) x hx
  have hBud : ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, |τ|≤β →
      ∃ H, OldSmoothReturnLift H (fun s => finiteNormalizedTimeReturn G n (s*((Real.sqrt g.lam)⁻¹)^n)) τ ∧
        OldReturnTimeBudget H τ Budget := by
    filter_upwards [hBudget] with n hn τ hτ
    obtain ⟨H,hH,hB,_⟩ := hn τ (hτ.trans ha₃) n le_rfl
    exact ⟨H,hH,hB⟩
  obtain ⟨M,hM,hConc⟩ := g.actual_endpoint_curvature_of_local_budget hpB hNewton hc hβ
    hMatch hB₁ hK hBud hTip hPairs
  have hMono := g.actual_negative_endpoint_mono_of_time_control hpB hNewton hRate₅ hc hβ
    hMatch hPrefix hM (Or.inr hConc)
  let I := Icc lanfordDepth32Low ((5:ℝ)/12)
  let A := g.trialAmplitude c
  let E := fun n s => lanfordScaledNegativeEndpoint G g.lam n (A s)
  have hI : IsCompact I := isCompact_Icc
  have hSub : I⊆Ioc (0:ℝ) (5/12) := fun x hx =>
    ⟨(by norm_num [lanfordDepth32Low] : 0<lanfordDepth32Low).trans_le hx.1,hx.2⟩
  have hExt : I⊆lanfordExtendedCrossing := Icc_subset_Icc_left (by norm_num [lanfordDepth32Low])
  have hMove := g.actual_moving_itinerary_with_tip_and_pairs (N:=32) hpB hNewton hI hSub hc hβ
    hMatch hPrefix (fun j hj s hs => g.extended_reference_windows hpB hNewton j hj s (hExt hs)) (-1) (by norm_num)
  obtain ⟨K',hK',hEndPair⟩ := hMove.2.2.2 Dtip K hK hTip hPairs
  have hJL : lanfordTrialBracket⊆I := Icc_subset_Icc_right (by norm_num [lanfordDepth32High])
  have hOrd : lanfordDepth32Low≤lanfordDepth32High := by norm_num [lanfordDepth32Low,lanfordDepth32High]
  have hl : lanfordDepth32Low∈lanfordTrialBracket := left_mem_Icc.mpr hOrd
  have hu : lanfordDepth32High∈lanfordTrialBracket := right_mem_Icc.mpr hOrd
  obtain ⟨_,_,_,hLow,hHigh,_,_⟩ := lanford_phase_certified_depth32_bracket hpB hNewton g
  have hL (s : ℝ) (hs : s∈I) : Tendsto (fun n => E n s) atTop (𝓝 (lanfordRealCoeffMap (g.orbit 32 s) 1)) := by
    have he := hMove.1 32 le_rfl s hs 1 (by norm_num) one_ne_zero id (fun _ => s) (fun _ => 1)
      tendsto_id (tendsto_const_nhdsWithin hs) (tendsto_const_nhdsWithin (by norm_num))
    simpa only [E,A,G,id_eq,lanfordScaledNegativeEndpoint,neg_one_mul] using he
  have hEₗ := (hL _ (hJL hl)).eventually
    (gt_mem_nhds (hLow.trans_lt (by norm_num : -(1:ℝ)/10^8<0)))
  have hEᵤ := (hL _ (hJL hu)).eventually
    (lt_mem_nhds ((by norm_num : (0:ℝ)<1/10^8).trans_le hHigh))
  have hAc := (g.trialAmplitude_spec hpB hNewton hc).1
  have hCenters : ∀ᶠ n : ℕ in atTop, StrictMonoOn (E n) lanfordTrialBracket ∧
      ∃! s : ℝ, s∈lanfordTrialBracket ∧
        minimalPeriod (G (-(A s)*((Real.sqrt g.lam)⁻¹)^n)) (0:ℝ)=2^(n+33) := by
    filter_upwards [hMono,hMove.2.1,hEndPair,hEₗ,hEᵤ] with n hm hPre hPairN hₗ hᵤ
    refine ⟨hm,?_⟩
    have hContinuity : ContinuousOn (E n) lanfordTrialBracket := by
      apply Metric.continuousOn_iff.2
      intro s hs ε hε
      have hKp : 0<K'+1 := by linarith only [hK']
      obtain ⟨δ,hδ,hD⟩ := Metric.continuousOn_iff.1 hAc s hs (ε/(K'+1)) (div_pos hε hKp)
      refine ⟨δ,hδ,fun y hy hyδ => ?_⟩
      have hY : |A y-A s|<ε/(K'+1) := by
        simpa only [Real.dist_eq] using hD y hy hyδ
      have hDiff : |E n y-E n s|≤K'*|A y-A s| := by
        simpa only [E,A,G,lanfordScaledNegativeEndpoint,neg_one_mul] using
          hPairN s (hJL hs) y (hJL hy) 1 (by norm_num [lanfordOldInterval])
      rw [Real.dist_eq]
      refine hDiff.trans_lt ?_
      have hh := (lt_div_iff₀ hKp).1 hY
      nlinarith only [hh,abs_nonneg (A y-A s)]
    obtain ⟨s,hs,hZero⟩ := intermediate_value_Icc hOrd hContinuity
      (show (0:ℝ)∈Icc (E n lanfordDepth32Low) (E n lanfordDepth32High) from ⟨hₗ.le,hᵤ.le⟩)
    let time := fun s => -A s*((Real.sqrt g.lam)⁻¹)^n
    have hRaw (s : ℝ) (hs : s∈lanfordTrialBracket) :=
      raw_scale_ne_zero_of_finite_prefix (G:=G) (t:=time s) (n:=n+32) (by omega)
        (fun j hj => by simpa only [time,neg_one_mul] using (hPre s (hJL hs) j hj).ne)
    have hPeriod (s : ℝ) (hs : s∈lanfordTrialBracket) :
        minimalPeriod (G (time s)) (0:ℝ)=2^(n+33) ↔ E n s=0 := by
      have hs' := hRaw s hs
      change minimalPeriod (G (time s)) (0:ℝ)=2^((n+32)+1) ↔ _
      rw [exact_dyadic_center_iff_critically_normalized_endpoint hs'.1]
      exact and_iff_right hs'.2
    refine ⟨s,⟨hs,(hPeriod s hs).2 hZero⟩,?_⟩
    intro y hy
    exact hm.injOn hy.1 hs (((hPeriod y hy.1).1 hy.2).trans hZero.symm)
  exact ⟨p,hp,hNewton,F,a,ψ,W,U,q,B,g,v,b,P,Φ,hRateLo',hRateHi',hFlow,
    hDir.smooth_v,hDir.odd_v,hAn,c,hc,⟨⟨β,hβ,Dtip,hMatch,hSteps,hPrefix,hTip,⟨Budget,hB₁,hBud⟩,hCenters⟩⟩⟩

/-- The actual negative scaled endpoint has positive secants at
all sufficiently late finite depths on the certified trial bracket. -/
theorem exists_lanford_actual_negative_finite_depth_monotonicity :
    ∃ p∈Metric.ball lanfordWeightedCenter ((6:ℝ)/10000), lanfordWeightedNewton p=p ∧
      ∃ F a ψ W U q, ∃ _B : LanfordBranchSetup (p 0) (fun n => p (n+1)) F a ψ W U q,
        ∃ (g : LanfordCertifiedPhaseGraph p) (v b P : ℝ→ℝ) (Φ : ℝ→ℝ→ℝ),
          (4669201609101:ℝ)/10^12≤ g.lam ∧ g.lam≤(4669201609105:ℝ)/10^12 ∧
          PositiveVelocityFlow (v-b) (-a) 1 P Φ ∧
          AnalyticQuadraticConjugateData F v b Φ ∧
          ∃ c<0, ∀ᶠ n : ℕ in atTop,
            StrictMonoOn (fun s => lanfordScaledNegativeEndpoint
              (oddQuadraticConjugate F v Φ) g.lam n (g.trialAmplitude c s)) lanfordTrialBracket ∧
            ∃! s : ℝ, s∈lanfordTrialBracket ∧
              minimalPeriod (oddQuadraticConjugate F v Φ
                (-(g.trialAmplitude c s)*((Real.sqrt g.lam)⁻¹)^n)) (0:ℝ)=2^(n+33) := by
  obtain ⟨p,hp,hNewton,F,a,ψ,W,U,q,B,g,v,b,P,Φ,hLo,hHi,hFlow,_,_,hAn,c,hc,⟨hData⟩⟩ :=
    exists_lanford_certified_negative_family
  exact ⟨p,hp,hNewton,F,a,ψ,W,U,q,B,g,v,b,P,Φ,hLo,hHi,hFlow,hAn,c,hc,hData.centers⟩

#print axioms exists_lanford_certified_negative_family
#print axioms exists_lanford_actual_negative_finite_depth_monotonicity

end
end FeigenbaumTangency
