import Witness.LanfordDepth32FirstZero
import Witness.LanfordTightRealSlope
import Witness.LanfordStrictRealSuffix
import Witness.LanfordBroadPrefixBounds

namespace FeigenbaumTangency
open Set Function
noncomputable section
open LanfordGrid LanfordGrid.Depth32

/-- The analytic line estimate is independent of how far its rational
budgets remain small enough for the certified ball. -/
theorem lanford_depth32_prefix_with_budgets_extended (Ψ : ℝ→WienerCoeffs) {J : Set ℝ}
    (hJ : J ⊆ Icc (0:ℝ) (5/12))
    {N : ℕ} {P E : ℝ}
    (hP : ∀ n≤N, (lanfordDeepPrefixParameter n:ℝ)≤P)
    (hE : ∀ n≤N, (lanfordDeepPrefixBudget n:ℝ)≤E)
    (hPsmall : P≤(1:ℝ)/100000)
    (hSize : (6:ℝ)/100000+P*((115:ℝ)/100)+E≤(6:ℝ)/10000)
    (hInit : ∀ s∈J,
      ‖Ψ s-lanfordDeepLine (lanfordDepth32Input s)‖≤(206:ℝ)/10^35) :
    ∀ s∈J, ∀ n≤N,
      let u := (lanfordWeightedReturn^[n]) (Ψ s)
      ‖u-lanfordDeepLine (trialLambda^n*lanfordDepth32Input s)‖≤(lanfordDeepPrefixBudget n:ℝ) ∧
      u∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) ∧
      lanfordRealCoeffMap u 1≤ -(399:ℝ)/1000 := by
  intro s hs
  let u := fun n : ℕ => (lanfordWeightedReturn^[n]) (Ψ s)
  let c := fun n : ℕ => lanfordDeepLine (trialLambda^n*lanfordDepth32Input s)
  have hQ : ‖deepWeightedCenter-lanfordWeightedCenter‖≤(6:ℝ)/100000 := deepCenter_margin
  have hCenter (n : ℕ) (hn : n ≤ N) :
      Metric.closedBall (c n) (lanfordDeepPrefixBudget n:ℝ) ⊆
        Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) := by
    intro z hz
    have ht := lanford_deep_prefix_parameter_extended s (hJ hs) n
    have hMax := hP n hn
    have hr := hE n hn
    have hP0 : 0≤P := (abs_nonneg _).trans (ht.trans hMax)
    have hz' : ‖z-c n‖≤(lanfordDeepPrefixBudget n:ℝ) := by
      simpa only [Metric.mem_closedBall,dist_eq_norm] using hz
    have hc : ‖c n-deepWeightedCenter‖≤P*((115:ℝ)/100) := by
      change ‖deepWeightedCenter+(trialLambda^n*lanfordDepth32Input s) • trialVector-deepWeightedCenter‖ ≤ _
      rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
      exact mul_le_mul (ht.trans hMax) trialVector_norm (norm_nonneg _) hP0
    have h₁ := dist_triangle z (c n) deepWeightedCenter
    have h₂ := dist_triangle z deepWeightedCenter lanfordWeightedCenter
    simp only [dist_eq_norm] at h₁ h₂
    apply Metric.mem_closedBall.mpr
    rw [dist_eq_norm]
    linarith only [h₁,h₂,hz',hc,hr,hQ,hSize]
  have hErr (n : ℕ) (hn : n ≤ N) : ‖u n-c n‖≤(lanfordDeepPrefixBudget n:ℝ) := by
    induction n with
    | zero =>
      simpa only [u,c,lanfordDeepPrefixBudget,iterate_zero_apply,pow_zero,one_mul,
        Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat] using (hInit s hs)
    | succ n ih =>
      have hn' : n ≤ N := (Nat.le_succ n).trans hn
      have hT := (hP n hn').trans hPsmall
      have hstep := lanford_deep_trial_line_step (lanford_deep_prefix_parameter_extended s (hJ hs) n) hT
      have hMul : trialLambda*(trialLambda^n*lanfordDepth32Input s)=
          trialLambda^(n+1)*lanfordDepth32Input s := by rw [pow_succ]; ring
      rw [hMul] at hstep
      have hstep' : ‖lanfordWeightedReturn (c n)-c (n+1)‖≤
          lanfordDeepLineBudget (lanfordDeepPrefixParameter n:ℝ) := hstep
      have hS : LanfordForwardStep (c n) (c (n+1)) (lanfordDeepPrefixBudget n:ℝ)
          (lanfordDeepPrefixBudget (n+1):ℝ) 6 (lanfordDeepLineBudget (lanfordDeepPrefixParameter n:ℝ)) := by
        refine ⟨fun q hq => (lanfordUnweight_domain_of_weighted_dist (hCenter n hn' hq)).forwardDomain,
          ?_,hstep',?_,by norm_num⟩
        · intro q hq
          rw [(lanfordWeightedReturn_hasFDerivAt (lanfordUnweight_domain_of_weighted_dist
            (hCenter n hn' hq))).fderiv]
          exact lanfordReturn_derivative_norm_le_six (hCenter n hn' hq)
        · unfold lanfordDeepLineBudget
          rw [lanfordDeepPrefixBudget]
          push_cast
          linarith only []
      change ‖(lanfordWeightedReturn^[n+1]) (Ψ s)-c (n+1)‖≤(lanfordDeepPrefixBudget (n+1):ℝ)
      rw [Function.iterate_succ_apply']
      exact hS.map_ball (ih hn')
  intro n hn
  have huB := hCenter n hn (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hErr n hn))
  refine ⟨hErr n hn,huB,?_⟩
  rw [lanfordRealCoeffMap_endpoint]
  have hh := (lanfordUnweight_domain_of_weighted_dist huB).scale_interval.1
  change (399:ℝ)/1000 ≤ lanfordUnweight (u n) 0-1 at hh
  rw [lanfordUnweight_zero] at hh
  linarith only [hh]

theorem lanford_depth32_prefix_with_budgets (Ψ : ℝ→WienerCoeffs) {J : Set ℝ}
    (hJ : J ⊆ Icc (0:ℝ) lanfordDepth32High)
    {N : ℕ} {P E : ℝ}
    (hP : ∀ n≤N, (lanfordDeepPrefixParameter n:ℝ)≤P)
    (hE : ∀ n≤N, (lanfordDeepPrefixBudget n:ℝ)≤E)
    (hPsmall : P≤(1:ℝ)/100000)
    (hSize : (6:ℝ)/100000+P*((115:ℝ)/100)+E≤(6:ℝ)/10000)
    (hInit : ∀ s∈J,
      ‖Ψ s-lanfordDeepLine (lanfordDepth32Input s)‖≤(206:ℝ)/10^35) :
    ∀ s∈J, ∀ n≤N,
      let u := (lanfordWeightedReturn^[n]) (Ψ s)
      ‖u-lanfordDeepLine (trialLambda^n*lanfordDepth32Input s)‖≤(lanfordDeepPrefixBudget n:ℝ) ∧
      u∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) ∧
      lanfordRealCoeffMap u 1≤ -(399:ℝ)/1000 := by
  have hUpper : Icc (0:ℝ) lanfordDepth32High ⊆ Icc (0:ℝ) (5/12) :=
    Icc_subset_Icc_right (by norm_num [lanfordDepth32High])
  exact lanford_depth32_prefix_with_budgets_extended Ψ (hJ.trans hUpper) hP hE hPsmall hSize hInit

/-- The analytic prefix applies to any seed meeting the certified
initial line error, without choosing the seed by an existential proof. -/
theorem lanford_depth32_prefix_for_seed_on (Ψ : ℝ→WienerCoeffs) {J : Set ℝ}
    (hJ : J ⊆ Icc (0:ℝ) lanfordDepth32High)
    (hInit : ∀ s∈J,
      ‖Ψ s-lanfordDeepLine (lanfordDepth32Input s)‖≤(206:ℝ)/10^35) :
    ∀ s∈J, ∀ n≤8,
      let u := (lanfordWeightedReturn^[n]) (Ψ s)
      ‖u-lanfordDeepLine (trialLambda^n*lanfordDepth32Input s)‖≤(lanfordDeepPrefixBudget n:ℝ) ∧
      u∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) ∧
      lanfordRealCoeffMap u 1≤ -(399:ℝ)/1000 := by
  apply lanford_depth32_prefix_with_budgets Ψ hJ
    (P:=(39:ℝ)/10^17) (E:=(53:ℝ)/10^28) ?_ ?_ (by norm_num) (by norm_num) hInit
  · intro n hn
    have h := (Rat.cast_le (K:=ℝ)).2 (lanford_deep_prefix_parameter_le n hn)
    norm_num at h ⊢
    exact h
  · intro n hn
    have h := (Rat.cast_le (K:=ℝ)).2 (lanford_deep_prefix_budget_le n hn)
    norm_num at h ⊢
    exact h

/-- The same analytic argument extends to return sixteen with a larger,
still small, error budget, avoiding the eight early numerical steps. -/
theorem lanford_depth32_prefix_sixteen (Ψ : ℝ→WienerCoeffs) {J : Set ℝ}
    (hJ : J ⊆ Icc (0:ℝ) lanfordDepth32High)
    (hInit : ∀ s∈J, ‖Ψ s-lanfordDeepLine (lanfordDepth32Input s)‖≤(206:ℝ)/10^35) :
    ∀ s∈J, ∀ n ≤ 16,
      let u := (lanfordWeightedReturn^[n]) (Ψ s)
      ‖u-lanfordDeepLine (trialLambda^n*lanfordDepth32Input s)‖≤(lanfordDeepPrefixBudget n:ℝ) ∧
      u∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) ∧
      lanfordRealCoeffMap u 1≤ -(399:ℝ)/1000 := by
  apply lanford_depth32_prefix_with_budgets Ψ hJ
    (P:=(1:ℝ)/10^10) (E:=(11:ℝ)/10^17) ?_ ?_ (by norm_num) (by norm_num) hInit
  · intro n hn
    have hp : lanfordDeepPrefixParameter n≤(1:ℚ)/10^10 := by interval_cases n <;> decide +kernel
    have h := (Rat.cast_le (K:=ℝ)).2 hp
    norm_num at h ⊢
    exact h
  · intro n hn
    have he : lanfordDeepPrefixBudget n≤(11:ℚ)/10^17 := by interval_cases n <;> decide +kernel
    have h := (Rat.cast_le (K:=ℝ)).2 he
    norm_num at h ⊢
    exact h

theorem lanford_depth32_prefix_for_seed (Ψ : ℝ→WienerCoeffs)
    (hInit : ∀ s∈Icc lanfordDepth32Low lanfordDepth32High,
      ‖Ψ s-lanfordDeepLine (lanfordDepth32Input s)‖≤(206:ℝ)/10^35) :
    ∀ s∈Icc lanfordDepth32Low lanfordDepth32High, ∀ n≤8,
      let u := (lanfordWeightedReturn^[n]) (Ψ s)
      ‖u-lanfordDeepLine (trialLambda^n*lanfordDepth32Input s)‖≤(lanfordDeepPrefixBudget n:ℝ) ∧
      u∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) ∧
      lanfordRealCoeffMap u 1≤ -(399:ℝ)/1000 :=
  lanford_depth32_prefix_for_seed_on Ψ
    (Icc_subset_Icc_left (by norm_num [lanfordDepth32Low])) hInit

/-- The full exact midpoint tube is also reusable for differential
estimates on every segment between two seed parameters. -/
theorem lanford_depth32_middle_tube_for_seed (Ψ : ℝ→WienerCoeffs)
    (hSeed : ∀ s∈Icc lanfordDepth32Low lanfordDepth32High,
      ‖Ψ s-lanfordDeepLine (lanfordDepth32Input s)‖≤(206:ℝ)/10^35)
    {s : ℝ} (hs : s∈Icc lanfordDepth32Low lanfordDepth32High) :
    LanfordForwardTube ((lanfordWeightedReturn^[8]) (Ψ s)) Path.middle.center
      (fun k => (Path.middle.radius k:ℝ)/(unit:ℝ)) 24 := by
  let Γ := (lanfordWeightedReturn^[8]) (Ψ s)
  have hPrefix := (lanford_depth32_prefix_for_seed Ψ hSeed s hs 8 le_rfl).1
  have hErrRat := (Rat.cast_le (K:=ℝ)).2 (lanford_deep_prefix_budget_le 8 le_rfl)
  have hErr : ‖Γ-lanfordDeepLine (trialLambda^8*lanfordDepth32Input s)‖≤(53:ℝ)/10^28 :=
    hPrefix.trans (by norm_num at hErrRat ⊢; exact hErrRat)
  have hA : ‖Γ-lanfordDeepLine (trialLambda^8*lanfordDepth32Input Path.middle.amplitude)‖≤
      (Path.middle.prefixGrid:ℝ)/(unit:ℝ) := by
    rw [Path.prefixGrid_cast,if_pos rfl]
    have ht := norm_sub_le_norm_sub_add_norm_sub Γ
      (lanfordDeepLine (trialLambda^8*lanfordDepth32Input s))
      (lanfordDeepLine (trialLambda^8*lanfordDepth32Input lanfordDepth32Mid))
    change ‖Γ-lanfordDeepLine (trialLambda^8*lanfordDepth32Input lanfordDepth32Mid)‖≤_
    linarith only [ht,lanford_deep_step_eight_midpoint_line s hs,hErr]
  refine ⟨Path.middle.seed_error hA,fun j hj => ?_⟩
  by_cases hp : j<8
  · obtain ⟨n,hn⟩ := Path.middle.checked_until_eight j hp
    exact ⟨6,10*((Point.value n (Path.middle.row j)).radius:ℝ)/(unit:ℝ),hn.sound⟩
  · exact lanford_depth32_remaining_checks .middle j (Nat.le_of_not_gt hp) hj

/-- The replay's sign and iteration conclusions, for any specified
continuous seed satisfying the checked initial error bound. -/
theorem lanford_depth32_verify_given_seed (Ψ : ℝ→WienerCoeffs)
    (hΨ : ContinuousOn Ψ (Icc lanfordDepth32Low lanfordDepth32High))
    (hSeed : ∀ s∈Icc lanfordDepth32Low lanfordDepth32High,
      ‖Ψ s-lanfordDeepLine (lanfordDepth32Input s)‖≤(206:ℝ)/10^35) :
    let I := Icc lanfordDepth32Low lanfordDepth32High
    let U := fun (n : ℕ) (s : ℝ) => (lanfordWeightedReturn^[n]) (Ψ s)
    (ContinuousOn (fun s => lanfordRealCoeffMap (U 32 s) 1) I) ∧
    (∀ s∈I, ∀ n<32, lanfordRealCoeffMap (U n s) 1<0) ∧
    lanfordRealCoeffMap (U 32 lanfordDepth32Low) 1≤ -(1:ℝ)/10^8 ∧
    (1:ℝ)/10^8≤lanfordRealCoeffMap (U 32 lanfordDepth32High) 1 ∧
    (∀ s∈I, ∀ n≤32, EqOn (lanfordRealCoeffMap (U n s))
      ((normalizedRealReturn^[n]) (lanfordRealCoeffMap (Ψ s))) (Icc (-1:ℝ) 1)) ∧
    ∀ s∈I, ∀ n<32, StrictOldReturnWindow (lanfordRealCoeffMap (U n s)) ∧
      EqOn (normalizedRealReturn (lanfordRealCoeffMap (U n s)))
        (lanfordRealCoeffMap (U (n+1) s)) (Icc (-1:ℝ) 1) := by
  have hPrefix := lanford_depth32_prefix_for_seed Ψ hSeed
  have hInit (s : ℝ) (hs : s∈Icc lanfordDepth32Low lanfordDepth32High) (n : ℕ) (hn : n≤8) :
      ‖(lanfordWeightedReturn^[n]) (Ψ s)-lanfordDeepLine (trialLambda^n*lanfordDepth32Input s)‖≤
        (53:ℝ)/10^28 ∧
      (lanfordWeightedReturn^[n]) (Ψ s)∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) := by
    have he := (Rat.cast_le (K:=ℝ)).2 (lanford_deep_prefix_budget_le n hn)
    norm_num at he
    exact ⟨(hPrefix s hs n hn).1.trans (by norm_num at he ⊢; exact he),(hPrefix s hs n hn).2.1⟩
  let I := Icc lanfordDepth32Low lanfordDepth32High
  let Γ := fun s => (lanfordWeightedReturn^[8]) (Ψ s)
  let P := fun (k : ℕ) (s : ℝ) => (lanfordWeightedReturn^[k]) (Γ s)
  have hTube (s : ℝ) (hs : s∈I) (p : Path) (hP : p=.middle ∨ s=p.amplitude) :
      LanfordForwardTube (Γ s) p.center (fun k => (p.radius k:ℝ)/(unit:ℝ)) 24 := by
    have hA : ‖Γ s-lanfordDeepLine (trialLambda^8*lanfordDepth32Input p.amplitude)‖≤
        (p.prefixGrid:ℝ)/(unit:ℝ) := by
      rw [p.prefixGrid_cast]
      rcases hP with rfl | hEq
      · rw [if_pos rfl]
        change ‖Γ s-lanfordDeepLine (trialLambda^8*lanfordDepth32Input lanfordDepth32Mid)‖≤_
        have ht := norm_sub_le_norm_sub_add_norm_sub (Γ s)
          (lanfordDeepLine (trialLambda^8*lanfordDepth32Input s))
          (lanfordDeepLine (trialLambda^8*lanfordDepth32Input lanfordDepth32Mid))
        linarith only [ht,lanford_deep_step_eight_midpoint_line s hs,(hInit s hs 8 le_rfl).1]
      · rw [←hEq]
        exact (hInit s hs 8 le_rfl).1.trans (by split <;> norm_num)
    refine ⟨p.seed_error hA,fun k hk => ?_⟩
    by_cases h : k<8
    · obtain ⟨n,hn⟩ := p.checked_until_eight k h
      exact ⟨6,10*((Point.value n (p.row k)).radius:ℝ)/(unit:ℝ),hn.sound⟩
    · exact lanford_depth32_remaining_checks p k (Nat.le_of_not_gt h) hk
  let U := fun (n : ℕ) (s : ℝ) => (lanfordWeightedReturn^[n]) (Ψ s)
  have hU (k : ℕ) (s : ℝ) : U (k+8) s=P k s := by simp only [U,P,Γ,Function.iterate_add_apply]
  have hDomain (n : ℕ) (hn : n<32) (s : ℝ) (hs : s∈I) :
      LanfordForwardDomain (lanfordUnweight (U n s)) := by
    by_cases he : n≤8
    · exact (lanfordUnweight_domain_of_weighted_dist (hInit s hs n he).2).forwardDomain
    · rw [show n=n-8+8 by omega,hU]
      exact (hTube s hs .middle (Or.inl rfl)).domain (n-8) (by omega)
  have hWindow (n : ℕ) (hn : n<32) (s : ℝ) (hs : s∈I) :
      let F := lanfordRealCoeffMap (U n s)
      MapsTo (fun x => F 1*x) (Icc (-1:ℝ) 1) (Icc (-1:ℝ) 1) ∧
      MapsTo (fun x => F (F 1*x)) (Icc (-1:ℝ) 1) (Icc (-1:ℝ) 1) := by
    by_cases he : n≤8
    · have hD := lanfordUnweight_domain_of_weighted_dist (hInit s hs n he).2
      apply lanford_forward_real_window (by linarith only [hD.scale_interval.1])
        (hD.scale_interval.2.trans (by norm_num))
      rw [wiener_norm_tail_eq]
      rw [abs_of_nonneg (by linarith only [hD.constant_lower])]
      linarith only [hD.constant_upper,hD.tail_bound]
    · rw [show n=n-8+8 by omega,hU]
      exact midpoint_real_window (by omega) ((hTube s hs .middle (Or.inl rfl)).error (n-8) (by omega))
  have hCont (n : ℕ) (hn : n≤32) : ContinuousOn (U n) I := by
    induction n with
    | zero => exact hΨ
    | succ n ih =>
      intro t ht
      have hn' := Nat.lt_of_succ_le hn
      have hC := (lanfordWeightedReturn_hasStrictFDerivAt_forward (hDomain n hn' t ht)).continuousAt
      have hcc : ContinuousWithinAt (lanfordWeightedReturn ∘ U n) I t :=
        ContinuousAt.comp_continuousWithinAt (f:=U n) (x:=t) hC (ih hn'.le t ht)
      simpa only [U,Function.comp_def,Function.iterate_succ_apply'] using hcc
  let F := fun s => lanfordRealCoeffMap (U 32 s) 1
  have hCF : ContinuousOn F I := by
    have hc : Continuous (fun u : WienerCoeffs => lanfordRealCoeffMap u 1) := by
      simp only [lanfordRealCoeffMap_endpoint]
      exact continuous_const.sub ((wienerCoeffCLM 0).continuous.div_const 10)
    exact hc.continuousOn.comp (hCont 32 le_rfl) (mapsTo_univ _ _)
  have hlo : lanfordDepth32Low≤lanfordDepth32High := by norm_num [lanfordDepth32Low,lanfordDepth32High]
  refine ⟨hCF,?_,?_,?_,?_,?_⟩
  · intro s hs n hn
    by_cases he : n≤8
    · exact ((hPrefix s hs n he).2.2).trans_lt (by norm_num)
    · change lanfordRealCoeffMap (U n s) 1<0
      rw [show n=n-8+8 by omega,hU]
      exact (midpoint_earlier_endpoint (by omega) ((hTube s hs .middle (Or.inl rfl)).error (n-8)
        (by omega))).trans_lt (by norm_num)
  · change F lanfordDepth32Low≤_
    change lanfordRealCoeffMap (U (24+8) lanfordDepth32Low) 1≤_
    rw [hU]
    exact left_terminal_endpoint ((hTube _ (left_mem_Icc.mpr hlo) .left (Or.inr rfl)).error 24 le_rfl)
  · change _≤lanfordRealCoeffMap (U (24+8) lanfordDepth32High) 1
    rw [hU]
    exact right_terminal_endpoint ((hTube _ (right_mem_Icc.mpr hlo) .right (Or.inr rfl)).error 24 le_rfl)
  · intro s hs n hn
    induction n with
    | zero => exact fun x _ => rfl
    | succ n ih =>
      have hn' := Nat.lt_of_succ_le hn
      obtain ⟨h₁,h₂⟩ := hWindow n hn' s hs
      intro x hx
      have hR := lanfordWeightedReturn_real_intertwines_forward (hDomain n hn' s hs) (abs_le.mpr hx)
      have hEq := normalizedRealReturn_congr_on_old (ih hn'.le) h₁ h₂ hx
      simpa only [U,Function.iterate_succ_apply'] using hR.trans hEq
  · intro s hs n hn
    refine ⟨?_,?_⟩
    · by_cases he : n ≤ 8
      · exact lanford_strict_real_window_of_ball (hInit s hs n he).2
      · change StrictOldReturnWindow (lanfordRealCoeffMap (U n s))
        rw [show n=n-8+8 by omega,hU]
        exact midpoint_strict_real_window (by omega) ((hTube s hs .middle (Or.inl rfl)).error (n-8) (by omega))
    · intro x hx
      have hR := lanfordWeightedReturn_real_intertwines_forward (hDomain n hn s hs) (abs_le.mpr hx)
      simpa only [U,Function.iterate_succ_apply'] using hR.symm

#print axioms lanford_depth32_prefix_with_budgets_extended
#print axioms lanford_depth32_prefix_with_budgets
#print axioms lanford_depth32_prefix_sixteen
#print axioms lanford_depth32_prefix_for_seed_on
#print axioms lanford_depth32_prefix_for_seed
#print axioms lanford_depth32_middle_tube_for_seed
#print axioms lanford_depth32_verify_given_seed

end
end FeigenbaumTangency
