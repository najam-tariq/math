import Witness.LanfordUniformDepth32Suffix

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology
noncomputable section

/-- Uniform phase comparison at a common inverse depth propagates
to the entire trial interval and each fixed verified return. -/
theorem LanfordCertifiedPhaseGraph.realize_compact_depth32 {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p) (hp : p ∈ Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hNewton : lanfordWeightedNewton p=p) {G : ℝ → ℝ → ℝ} {c β C : ℝ}
    (hc : c < 0) (hβ : 0 < β)
    (hLocal : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, |τ| ≤ β →
      ∀ x : ℝ, |x| ≤ lanfordPhaseRadius → g.K*|x| ≤ (1:ℝ)/2 → g.κ x=c*τ^2 →
      ∀ y ∈ Icc (-1:ℝ) 1,
        |finiteNormalizedTimeReturn G n (τ*((Real.sqrt g.lam)⁻¹)^n) y -
          lanfordRealCoeffMap (g.Γ x) y| ≤ ε)
    (hPre : ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, |τ| ≤ β → ∀ k ≤ n,
      finiteNormalizedTimeReturn G k (τ*((Real.sqrt g.lam)⁻¹)^n) 1 < 0)
    (hLocalCtl : ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, |τ| ≤ β →
      OldTipControl (finiteNormalizedTimeReturn G n (τ*((Real.sqrt g.lam)⁻¹)^n)) C C) :
    ∀ d : ℝ, |d|=1 →
      (∀ k ≤ 32, OldParamMovingLimit lanfordTrialBracket
        (fun n s => finiteNormalizedTimeReturn G (n+k)
          (d*g.trialAmplitude c s*((Real.sqrt g.lam)⁻¹)^n))
        (fun s => lanfordRealCoeffMap (g.orbit k s))) ∧
      (∀ᶠ n : ℕ in atTop, ∀ s ∈ lanfordTrialBracket, ∀ k < n+32,
        finiteNormalizedTimeReturn G k (d*g.trialAmplitude c s*((Real.sqrt g.lam)⁻¹)^n) 1 < 0) ∧
      ∃ L M : ℝ, ∀ᶠ n : ℕ in atTop, ∀ s ∈ lanfordTrialBracket,
        OldTipControl (finiteNormalizedTimeReturn G (n+32)
          (d*g.trialAmplitude c s*((Real.sqrt g.lam)⁻¹)^n)) L M := by
  have hr : 0 < lanfordPhaseRadius := by rw [lanfordPhaseRadius_eq]; norm_num
  obtain ⟨η,hη,hηr,hMatch⟩ := inverse_phase_exists_matching_time hr g.K_nonneg hc.ne hβ g.phase_quad
  obtain ⟨m,hm⟩ := g.small_trial_predecessors hp hNewton hη
  intro d hd
  let r := (Real.sqrt g.lam)⁻¹
  have hRate := g.lam_lower
  have hlam : 0 < g.lam := by linarith only [hRate]
  have hr2 : r^2=g.lam⁻¹ := by dsimp only [r]; rw [inv_pow,Real.sq_sqrt hlam.le]
  let A := g.trialAmplitude c
  let τ := fun s => d*A s*r^m
  let X := fun s => (g.b^[m]) (g.seedCoord s)
  let Fs := fun n s => finiteNormalizedTimeReturn G n (τ s*r^n)
  have hBr := (lanford_phase_certified_depth32_bracket hp hNewton g).1
  have hA := (g.trialAmplitude_spec hp hNewton hc).2.2
  have hPhase (s : ℝ) (hs : s ∈ lanfordTrialBracket) (j : ℕ) :
      g.κ ((g.b^[j]) (g.seedCoord s))=(g.lam⁻¹)^j*g.κ (g.seedCoord s) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', g.phase_scale _ (g.inverse_iter_bound (hBr s hs).1 j).2,
        ih,pow_succ]
      ring
  have hMatched (s : ℝ) (hs : s ∈ lanfordTrialBracket) : |τ s| ≤ β ∧
      g.K*|X s| ≤ (1:ℝ)/2 ∧ g.κ (X s)=c*(τ s)^2 := by
    have hX := hm s hs
    obtain ⟨hClose,v,hv,hvβ,he⟩ := hMatch (X s) hX.1 (mul_pos_of_neg_of_neg hc hX.2)
    have hd2 : d^2=1 := by rw [←sq_abs,hd,one_pow]
    have hEq : g.κ (X s)=c*(τ s)^2 := by
      change g.κ ((g.b^[m]) (g.seedCoord s))=_
      rw [hPhase s hs m,(hA s hs).2]
      dsimp only [τ,A]
      rw [mul_pow,mul_pow,hd2,one_mul,pow_right_comm r m 2,hr2]
      ring
    have hSq : (τ s)^2=v^2 := mul_left_cancel₀ hc.ne (hEq.symm.trans he)
    have habs := (sq_eq_sq_iff_abs_eq_abs (τ s) v).1 hSq
    rw [habs]
    exact ⟨hvβ,hClose,hEq⟩
  have hUni : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ s ∈ lanfordTrialBracket, ∀ y ∈ Icc (-1:ℝ) 1,
      |Fs n s y-lanfordRealCoeffMap (g.Γ (X s)) y| ≤ ε := by
    intro ε hε
    filter_upwards [hLocal ε hε] with n hn s hs
    obtain ⟨hβ,hClose,hEq⟩ := hMatched s hs
    exact hn _ hβ _ ((hm s hs).1.trans hηr) hClose hEq
  have hF := oldParamMovingLimit_coeff_of_uniform (g.trial_predecessor_continuous hp hNewton m) hUni
  have timeMatch (n : ℕ) (s : ℝ) (hmn : m≤n) : τ s*r^(n-m)=d*A s*r^n := by
    dsimp only [τ]
    rw [mul_assoc,←pow_add,Nat.add_sub_of_le hmn]
  have hForward (k : ℕ) (hk : k≤32) :
      OldParamMovingLimit lanfordTrialBracket
        (fun n s => finiteNormalizedTimeReturn G (n+k) (d*A s*r^n))
        (fun s => lanfordRealCoeffMap (g.orbit k s)) := by
    have hF' := g.compact_depth32_suffix hp hNewton m hF k hk
    intro s hs y hy hy0 ns ss ys hns hss hys
    have hn' : Tendsto (fun j => ns j - m) atTop atTop :=
      (tendsto_sub_atTop_nat m).comp hns
    have hLim := hF' s hs y hy hy0 (fun j => ns j-m) ss ys hn' hss hys
    refine hLim.congr' ?_
    filter_upwards [hns.eventually (eventually_ge_atTop m)] with j hj
    unfold Fs finiteNormalizedTimeReturn
    rw [timeMatch (ns j) (ss j) hj,←Function.iterate_add_apply,show k+m+(ns j-m)=ns j+k by omega]
  have hPrefixEvent : ∀ᶠ n : ℕ in atTop, ∀ s ∈ lanfordTrialBracket, ∀ k ≤ n-m,
      finiteNormalizedTimeReturn G k (d*A s*r^n) 1 < 0 := by
    filter_upwards [(tendsto_sub_atTop_nat m).eventually hPre,eventually_ge_atTop m] with n hn hm' s hs k hk
    exact (timeMatch n s hm') ▸ hn (τ s) (hMatched s hs).1 k hk
  have hInverseEvent (j : ℕ) (hj : j ≤ m) :
      ∀ᶠ n : ℕ in atTop, ∀ s ∈ lanfordTrialBracket,
        ((normalizedRealReturn^[j]) (Fs n s)) 1 < 0 := by
    refine (g.compact_inverse_prefix hp hNewton m hF j hj).eventually_neg_endpoint isCompact_Icc (fun s hs => ?_)
    rw [lanfordRealCoeffMap_endpoint]
    have hd := (lanfordUnweight_domain_of_weighted_dist (g.domain _
      (g.inverse_iter_bound (hBr s hs).1 (m-j)).2)).scale_interval.1
    change (399:ℝ)/1000 ≤ lanfordUnweight _ 0-1 at hd
    rw [lanfordUnweight_zero] at hd
    linarith only [hd]
  have hAllInverse : ∀ᶠ n : ℕ in atTop, ∀ j ∈ Finset.range (m+1), ∀ s ∈ lanfordTrialBracket,
      ((normalizedRealReturn^[j]) (Fs (n-m) s)) 1 < 0 :=
    (tendsto_sub_atTop_nat m).eventually ((Filter.eventually_all_finset _).2
      (fun j hj => hInverseEvent j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))))
  have hAllForward : ∀ᶠ n : ℕ in atTop, ∀ j ∈ Finset.range 32, ∀ s ∈ lanfordTrialBracket,
      finiteNormalizedTimeReturn G (n+j) (d*A s*r^n) 1 < 0 := by
    apply (Filter.eventually_all_finset _).2
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hNeg := (lanford_phase_certified_depth32_bracket hp hNewton g).2.2.1
    exact (hForward j hj'.le).eventually_neg_endpoint isCompact_Icc (fun s hs => hNeg s hs j hj')
  refine ⟨hForward,?_,?_⟩
  · filter_upwards [hPrefixEvent,hAllInverse,hAllForward,eventually_ge_atTop m] with n hpN hiN hfN hn s hs k hk
    by_cases hkn : k < n
    · by_cases hkm : k ≤ n-m
      · exact hpN s hs k hkm
      · let j := k-(n-m)
        have hj : j < m+1 := by dsimp only [j]; omega
        have hh := hiN j (Finset.mem_range.mpr hj) s hs
        unfold Fs finiteNormalizedTimeReturn at hh
        rw [timeMatch n s hn,←Function.iterate_add_apply,show j+(n-m)=k by dsimp only [j]; omega] at hh
        exact hh
    · let j := k-n
      have hj : j < 32 := by dsimp only [j]; omega
      have hh := hfN j (Finset.mem_range.mpr hj) s hs
      rwa [show n+j=k by dsimp only [j]; omega] at hh
  · let Pre := fun j s => lanfordRealCoeffMap (g.Γ ((g.b^[m-j]) (g.seedCoord s)))
    let Mid := fun n s => (normalizedRealReturn^[m]) (Fs n s)
    have hCtl : ∀ᶠ n : ℕ in atTop, ∀ s ∈ lanfordTrialBracket, OldTipControl (Fs n s) C C := by
      filter_upwards [hLocalCtl] with n hn s hs
      exact hn (τ s) (hMatched s hs).1
    have hI : IsCompact lanfordTrialBracket := isCompact_Icc
    have hPreG (j : ℕ) (s : ℝ) (hs : s ∈ lanfordTrialBracket) :
        g.Γ ((g.b^[m-j]) (g.seedCoord s)) ∈ Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) :=
      g.domain _ (g.inverse_iter_bound (hBr s hs).1 (m-j)).2
    have hPreW (j : ℕ) (_ : j < m) (s : ℝ) (hs : s ∈ lanfordTrialBracket) : OldTipStepWindow (Pre j s) := by
      apply (lanford_strict_real_window_of_ball (hPreG j s hs)).to_tipStepWindow
      change lanfordRealCoeffMap _ 1<0
      rw [lanfordRealCoeffMap_endpoint]
      have h := (lanfordUnweight_domain_of_weighted_dist (hPreG j s hs)).scale_interval.1
      change (399:ℝ)/1000 ≤ lanfordUnweight _ 0-1 at h
      rw [lanfordUnweight_zero] at h
      linarith only [h]
    obtain ⟨L₁,M₁,hCtlMid⟩ :=
      oldTipControl_iterate_of_moving_limits (Fs:=Fs) (G:=Pre) (k:=m)
        hI hCtl (fun j hj => g.compact_inverse_prefix hp hNewton m hF j hj.le) hPreW
    have hB := lanford_phase_certified_depth32_bracket hp hNewton g
    have hStep (j : ℕ) (hj : j<32) (s : ℝ) (hs : s ∈ lanfordTrialBracket) :
        OldTipStepWindow (lanfordRealCoeffMap (g.orbit j s)) := by
      have hNeg := hB.2.2.1 s hs j hj
      obtain ⟨_,_,_,_,_,_,hW⟩ := hB
      exact (hW s hs j hj).1.to_tipStepWindow hNeg
    obtain ⟨L₂,M₂,hCtlFinal⟩ :=
      oldTipControl_iterate_of_moving_limits (Fs:=Mid) (G:=fun j s => lanfordRealCoeffMap (g.orbit j s)) (k:=32)
        hI hCtlMid (fun j hj => by
          simpa only [Mid,Function.iterate_add_apply] using
            (g.compact_depth32_suffix hp hNewton m hF j hj.le)) hStep
    refine ⟨L₂,M₂,?_⟩
    filter_upwards [(tendsto_sub_atTop_nat m).eventually hCtlFinal,eventually_ge_atTop m] with n hn hmn s hs
    have h := hn s hs
    unfold Mid Fs finiteNormalizedTimeReturn at h
    rw [timeMatch n s hmn,←Function.iterate_add_apply,←Function.iterate_add_apply,
      show 32+m+(n-m)=n+32 by omega] at h
    exact h

/-- Both signed analytic branches converge uniformly in the trial amplitude
at the final center-test endpoint. -/
theorem exists_lanford_actual_uniform_depth32_endpoint :
    ∃ p ∈ Metric.ball lanfordWeightedCenter ((6:ℝ)/10000), lanfordWeightedNewton p=p ∧
      ∃ F a ψ W U q, ∃ _B : LanfordBranchSetup (p 0) (fun n => p (n+1)) F a ψ W U q,
        ∃ (g : LanfordCertifiedPhaseGraph p) (v b P : ℝ → ℝ) (Φ : ℝ → ℝ → ℝ),
          (4669201609101:ℝ)/10^12 ≤ g.lam ∧ g.lam ≤ (4669201609105:ℝ)/10^12 ∧
          PositiveVelocityFlow (v-b) (-a) 1 P Φ ∧
          ContDiff ℝ shapeSmoothOrder v ∧ IsOddField v ∧
          AnalyticQuadraticConjugateData F v b Φ ∧
          ∃ c < 0, ContinuousOn (g.trialAmplitude c) lanfordTrialBracket ∧
            StrictMonoOn (g.trialAmplitude c) lanfordTrialBracket ∧
            (∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ d : ℝ, |d|=1 → ∀ s ∈ lanfordTrialBracket,
              |finiteNormalizedTimeReturn (oddQuadraticConjugate F v Φ) (n+32)
                (d*g.trialAmplitude c s*((Real.sqrt g.lam)⁻¹)^n) 1 -
                    lanfordRealCoeffMap (g.orbit 32 s) 1| ≤ ε) ∧
            (∀ᶠ n : ℕ in atTop, ∀ d : ℝ, |d|=1 → ∀ s ∈ lanfordTrialBracket, ∀ k < n+32,
              finiteNormalizedTimeReturn (oddQuadraticConjugate F v Φ) k
                (d*g.trialAmplitude c s*((Real.sqrt g.lam)⁻¹)^n) 1 < 0) ∧
            ∃ L M : ℝ, ∀ᶠ n : ℕ in atTop, ∀ d : ℝ, |d|=1 → ∀ s ∈ lanfordTrialBracket,
              OldTipControl (finiteNormalizedTimeReturn (oddQuadraticConjugate F v Φ) (n+32)
                (d*g.trialAmplitude c s*((Real.sqrt g.lam)⁻¹)^n)) L M := by
  obtain ⟨p,hp,hNewton,F,a,ψ,W,U,q,B,g,v,b,P,Φ,hLo,hHi,hFlow,hSmooth,hOdd,hAn,c,hc,β,hβ,C,hUni,hPre,hCtl⟩ :=
    exists_lanford_actual_signed_uniform_local_phase
  have hpB := Metric.ball_subset_closedBall hp
  obtain ⟨hAc,hAm,_⟩ := g.trialAmplitude_spec hpB hNewton hc
  have hCont := (lanford_phase_certified_depth32_bracket hpB hNewton g).2.1
  have hLim := g.realize_compact_depth32 hpB hNewton hc hβ hUni hPre hCtl
  have hI : IsCompact lanfordTrialBracket := isCompact_Icc
  have hCases (d : ℝ) (hd : |d|=1) : d=1 ∨ d = -1 := by
    by_cases hd0 : 0 ≤ d
    · exact Or.inl ((abs_of_nonneg hd0).symm.trans hd)
    · exact Or.inr (neg_eq_iff_eq_neg.mp ((abs_of_neg (lt_of_not_ge hd0)).symm.trans hd))
  refine ⟨p,hp,hNewton,F,a,ψ,W,U,q,B,g,v,b,P,Φ,hLo,hHi,hFlow,hSmooth,hOdd,hAn,c,hc,hAc,hAm,?_,?_,?_⟩
  · intro ε hε
    have hLeft := ((hLim (-1) (by norm_num)).1 32 le_rfl).uniform_endpoint hI hCont ε hε
    have hRight := ((hLim 1 (by norm_num)).1 32 le_rfl).uniform_endpoint hI hCont ε hε
    filter_upwards [hLeft,hRight] with n hnL hnR d hd s hs
    rcases hCases d hd with rfl | rfl
    · exact hnR s hs
    · exact hnL s hs
  · have hLeft := (hLim (-1) (by norm_num)).2.1
    have hRight := (hLim 1 (by norm_num)).2.1
    filter_upwards [hLeft,hRight] with n hnL hnR d hd s hs k hk
    rcases hCases d hd with rfl | rfl
    · exact hnR s hs k hk
    · exact hnL s hs k hk

  · obtain ⟨L₁,M₁,hLeft⟩ := (hLim (-1) (by norm_num)).2.2
    obtain ⟨L₂,M₂,hRight⟩ := (hLim 1 (by norm_num)).2.2
    refine ⟨max L₁ L₂,max M₁ M₂,?_⟩
    filter_upwards [hLeft,hRight] with n hnL hnR d hd s hs
    rcases hCases d hd with rfl | rfl
    · exact (hnR s hs).weaken (le_max_right _ _) (le_max_right _ _)
    · exact (hnL s hs).weaken (le_max_left _ _) (le_max_left _ _)

#print axioms LanfordCertifiedPhaseGraph.realize_compact_depth32
#print axioms exists_lanford_actual_uniform_depth32_endpoint

end
end FeigenbaumTangency
