import Witness.LanfordRawShellTransfer
import Witness.LanfordUniformDepth32Suffix
import Witness.LanfordSuffixSeparation

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology
noncomputable section

/-- Reference step equations suffice to transport the moving limit
along an arbitrary finite itinerary. -/
theorem OldParamMovingLimit.iterate_along_reference
    {I : Set ℝ} {Fs : ℕ → ℝ → ℝ → ℝ} {Ref : ℕ → ℝ → ℝ → ℝ} {m : ℕ}
    (hInit : OldParamMovingLimit I Fs (Ref 0))
    (hStep : ∀ j < m, ∀ s∈I, StrictOldReturnWindow (Ref j s) ∧
      EqOn (FeigenbaumTangency.normalizedRealReturn (Ref j s)) (Ref (j+1) s) (Icc (-1:ℝ) 1)) :
    ∀ j ≤ m, OldParamMovingLimit I (fun n s => (FeigenbaumTangency.normalizedRealReturn^[j]) (Fs n s)) (Ref j) := by
  intro j hj
  induction j with
  | zero => exact hInit
  | succ j ih =>
    have hj' := (Nat.lt_of_succ_le hj)
    have h := ((ih hj'.le).normalizedRealReturn (fun s hs => (hStep j hj' s hs).1)).congr_right
      (fun s hs => (hStep j hj' s hs).2)
    simpa only [iterate_succ_apply'] using h

private theorem shell_negative_of_local_ball {p : WienerCoeffs}
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000)) :
    lanfordRealCoeffMap p 1 < 0 :=
  (LanfordGrid.Point.endpoint_negative_of_inside hp).trans_lt (by norm_num)

set_option maxHeartbeats 1200000 in
/-- A finite real itinerary on a compact trial interval gives the moving
limit and nonzero earlier normalized endpoints in the signed family. -/
theorem LanfordCertifiedPhaseGraph.actual_moving_itinerary_with_tip_and_pairs {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p) (hp : p ∈ Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hNewton : lanfordWeightedNewton p=p) {I : Set ℝ} {N : ℕ} (hI : IsCompact I)
    (hSub : I ⊆ Ioc (0:ℝ) (5/12))
    {G : ℝ → ℝ → ℝ} {c β : ℝ} (hc : c < 0) (hβ : 0 < β)
    (hLocal : ∀ ε>0, ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, |τ| ≤ β →
      ∀ x : ℝ, |x| ≤ lanfordPhaseRadius → g.K*|x| ≤ (1:ℝ)/2 → g.κ x=c*τ^2 →
      ∀ y∈Icc (-1:ℝ) 1, |finiteNormalizedTimeReturn G n (τ*((Real.sqrt g.lam)⁻¹)^n) y-
        lanfordRealCoeffMap (g.Γ x) y| ≤ ε)
    (hPrefix : ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, |τ| ≤ β → ∀ j ≤ n,
      finiteNormalizedTimeReturn G j (τ*((Real.sqrt g.lam)⁻¹)^n) 1 < 0)
    (hSteps : ∀ j < N, ∀ s∈I,
      let F := lanfordRealCoeffMap (g.orbit j s)
      F 1 < 0 ∧ StrictOldReturnWindow F ∧
      EqOn (normalizedRealReturn F) (lanfordRealCoeffMap (g.orbit (j+1) s)) (Icc (-1:ℝ) 1)) :
    ∀ d : ℝ, |d|=1 →
      (∀ j ≤ N, OldParamMovingLimit I
        (fun n s => finiteNormalizedTimeReturn G (n+j) (d*g.trialAmplitude c s*((Real.sqrt g.lam)⁻¹)^n))
        (fun s => lanfordRealCoeffMap (g.orbit j s))) ∧
      (∀ᶠ n : ℕ in atTop, ∀ s∈I, ∀ j < n+N,
        finiteNormalizedTimeReturn G j (d*g.trialAmplitude c s*((Real.sqrt g.lam)⁻¹)^n) 1 < 0) ∧
      (∀ C : ℝ, (∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, |τ| ≤ β →
        OldTipControl (finiteNormalizedTimeReturn G n (τ*((Real.sqrt g.lam)⁻¹)^n)) C C) →
        ∃ L M : ℝ, ∀ᶠ n : ℕ in atTop, ∀ s∈I,
          OldTipControl (finiteNormalizedTimeReturn G (n+N)
            (d*g.trialAmplitude c s*((Real.sqrt g.lam)⁻¹)^n)) L M) ∧
      ∀ C K : ℝ, 0≤K →
        (∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, |τ|≤β →
          OldTipControl (finiteNormalizedTimeReturn G n (τ*((Real.sqrt g.lam)⁻¹)^n)) C C) →
        (∀ᶠ n : ℕ in atTop, ∀ τ₁ τ₂ : ℝ, |τ₁|≤β → |τ₂|≤β →
          ∀ x∈lanfordOldInterval,
            |finiteNormalizedTimeReturn G n (τ₂*((Real.sqrt g.lam)⁻¹)^n) x-
              finiteNormalizedTimeReturn G n (τ₁*((Real.sqrt g.lam)⁻¹)^n) x|≤K*|τ₂-τ₁|) →
        ∃ K'≥0, ∀ᶠ n : ℕ in atTop, ∀ s∈I, ∀ t∈I, ∀ x∈lanfordOldInterval,
          |finiteNormalizedTimeReturn G (n+N) (d*g.trialAmplitude c t*((Real.sqrt g.lam)⁻¹)^n) x-
            finiteNormalizedTimeReturn G (n+N) (d*g.trialAmplitude c s*((Real.sqrt g.lam)⁻¹)^n) x|≤
              K'*|g.trialAmplitude c t-g.trialAmplitude c s| := by
  intro d hd
  let r := (Real.sqrt g.lam)⁻¹
  let q := (g.lam-1/100)⁻¹
  let A := g.trialAmplitude c
  let J := Icc (-lanfordPhaseRadius) lanfordPhaseRadius
  have hRate := g.lam_lower
  have hlam : 0 < g.lam := by linarith only [hRate]
  have hqA : 1 < g.lam-1/100 := by linarith only [hRate]
  have hq0 : 0 ≤ q := inv_nonneg.mpr (zero_lt_one.trans hqA).le
  have hq1 : q < 1 := (inv_lt_one₀ (zero_lt_one.trans hqA)).2 hqA
  have hr2 : r^2=g.lam⁻¹ := by dsimp only [r]; rw [inv_pow,Real.sq_sqrt hlam.le]
  have hr : 0 < lanfordPhaseRadius := by rw [lanfordPhaseRadius_eq]; norm_num
  have hB := (g.extended_seed_preparation hp hNewton).2
  have hDom (s : ℝ) (hs : s∈I) := hB s ⟨(hSub hs).1.le,(hSub hs).2⟩
  obtain ⟨η,hη,hηr,hMatch⟩ := inverse_phase_exists_matching_time hr g.K_nonneg hc.ne hβ g.phase_quad
  have hT : Tendsto (fun n : ℕ => q^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rwa [abs_of_nonneg hq0])
  have hUpper : Tendsto (fun n : ℕ => q^n*lanfordPhaseRadius) atTop (𝓝 0) := by
    simpa only [zero_mul] using hT.mul_const lanfordPhaseRadius
  obtain ⟨m,hm⟩ := (hUpper.eventually (gt_mem_nhds hη)).exists
  let X := fun s => (g.b^[m]) (g.seedCoord s)
  let σ := fun s => d*A s*r^m
  let Fs := fun n s => finiteNormalizedTimeReturn G n (σ s*r^n)
  have hIn (s : ℝ) (hs : s∈I) (k : ℕ) : |(g.b^[k]) (g.seedCoord s)| ≤ lanfordPhaseRadius :=
    (g.inverse_iter_bound (hDom s hs).1 k).2
  have hX (s : ℝ) (hs : s∈I) : |X s| ≤ η ∧ X s < 0 := by
    have hStart := hDom s hs
    exact ⟨(g.inverse_iter_bound hStart.1 m).1.trans
      ((mul_le_mul_of_nonneg_left hStart.1 (pow_nonneg hq0 m)).trans hm.le),
      ((g.negative_predecessors hStart.1 (hStart.2.1 (hSub hs).1).1).1 m).2⟩
  have hXcont : ContinuousOn (fun s => g.Γ (X s)) I := by
    have hbMap : MapsTo g.b J J := fun y hy => abs_le.mp ((g.inverse_iter_bound (abs_le.mpr hy) 1).2)
    have hLin : Continuous g.seedCoord := by
      unfold LanfordCertifiedPhaseGraph.seedCoord lanfordDepth32Input
      exact (((continuous_const.mul continuous_id).div_const _).neg).mul_const _
    exact g.continuousOn.comp ((g.inverse_continuous.iterate hbMap m).comp hLin.continuousOn
      (fun s hs => abs_le.mp (hDom s hs).1)) (fun s hs => by
      simpa only [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] using hIn s hs m)
  have hσ (s : ℝ) (hs : s∈I) : |σ s| ≤ β ∧ g.K*|X s|≤(1:ℝ)/2 ∧ g.κ (X s)=c*(σ s)^2 := by
    obtain ⟨hClose,v,_,hvβ,hv⟩ := hMatch (X s) (hX s hs).1
      (mul_pos_of_neg_of_neg hc (hX s hs).2)
    have hPhase (k : ℕ) : g.κ ((g.b^[k]) (g.seedCoord s))=(g.lam⁻¹)^k*g.κ (g.seedCoord s) := by
      induction k with
      | zero => simp
      | succ k ih => rw [iterate_succ_apply',g.phase_scale _ (hIn s hs k),ih,pow_succ]; ring
    have hd2 : d^2=1 := by rw [←sq_abs,hd,one_pow]
    have hA : g.κ (g.seedCoord s)=c*(A s)^2 := by
      have hk := ((hDom s hs).2.1 (hSub hs).1).2
      dsimp only [A,LanfordCertifiedPhaseGraph.trialAmplitude]
      rw [Real.sq_sqrt ((div_pos_of_neg_of_neg hk hc).le)]
      field_simp [hc.ne]
    have he : g.κ (X s)=c*(σ s)^2 := by
      change g.κ ((g.b^[m]) (g.seedCoord s))=_
      rw [hPhase,hA]
      dsimp only [σ]
      rw [mul_pow,mul_pow,hd2,one_mul,pow_right_comm r m 2,hr2]
      ring
    have hSq : (σ s)^2=v^2 := mul_left_cancel₀ hc.ne (he.symm.trans hv)
    have habs := (sq_eq_sq_iff_abs_eq_abs (σ s) v).1 hSq
    rw [habs]
    exact ⟨hvβ,hClose,he⟩
  have hStartUni : ∀ ε>0, ∀ᶠ n : ℕ in atTop, ∀ s∈I, ∀ y∈Icc (-1:ℝ) 1,
      |Fs n s y-lanfordRealCoeffMap (g.Γ (X s)) y| ≤ ε := by
    intro ε hε
    filter_upwards [hLocal ε hε] with n hn s hs
    obtain ⟨hβ,hClose,he⟩ := hσ s hs
    exact hn (σ s) hβ (X s) ((hX s hs).1.trans hηr) hClose he
  have hStart := oldParamMovingLimit_coeff_of_uniform hXcont hStartUni
  let Rev := fun j s => lanfordRealCoeffMap (g.Γ ((g.b^[m-j]) (g.seedCoord s)))
  have hBack (j : ℕ) (hj : j < m) (s : ℝ) (hs : s∈I) :
      StrictOldReturnWindow (Rev j s) ∧ EqOn (normalizedRealReturn (Rev j s)) (Rev (j+1) s)
        (Icc (-1:ℝ) 1) := by
    have hp₁ := g.domain _ (hIn s hs (m-j))
    refine ⟨lanford_strict_real_window_of_ball hp₁,fun z hz => ?_⟩
    have hR := lanfordWeightedReturn_real_intertwines_forward
      (lanfordUnweight_domain_of_weighted_dist hp₁).forwardDomain (abs_le.mpr hz)
    have hNext : m-j=m-(j+1)+1 := by omega
    have hId : lanfordWeightedReturn (g.Γ ((g.b^[m-j]) (g.seedCoord s)))=
        g.Γ ((g.b^[m-(j+1)]) (g.seedCoord s)) := by
      rw [hNext,iterate_succ_apply']
      exact g.inverse_return _ (hIn s hs _)
    rw [hId] at hR
    exact hR.symm
  have hBacks := OldParamMovingLimit.iterate_along_reference
    (Ref:=Rev) (by simpa only [Rev,Nat.sub_zero,X] using hStart) hBack
  let Mid := fun n s => (normalizedRealReturn^[m]) (Fs n s)
  have hMid : OldParamMovingLimit I Mid (fun s => lanfordRealCoeffMap (g.orbit 0 s)) := by
    simpa only [Mid,Rev,Nat.sub_self,iterate_zero_apply,LanfordCertifiedPhaseGraph.orbit,LanfordCertifiedPhaseGraph.seed]
      using hBacks m le_rfl
  have hFor := OldParamMovingLimit.iterate_along_reference (m:=N)
    (Ref:=fun j s => lanfordRealCoeffMap (g.orbit j s))
    hMid (fun j hj s hs => (hSteps j hj s hs).2)
  have hTime (n : ℕ) (s : ℝ) (hn : m ≤ n) : σ s*r^(n-m)=d*A s*r^n := by
    dsimp only [σ]
    rw [mul_assoc,←pow_add,Nat.add_sub_of_le hn]
  let τ := fun n s => d*A s*r^n
  have hShift (j : ℕ) (hj : j ≤ N) :
      OldParamMovingLimit I (fun n s => finiteNormalizedTimeReturn G (n+j) (τ n s))
        (fun s => lanfordRealCoeffMap (g.orbit j s)) := by
    intro s hs y hy hy₀ ns ss ys hn hss hys
    have h := hFor j hj s hs y hy hy₀ (fun k => ns k-m) ss ys ((tendsto_sub_atTop_nat m).comp hn) hss hys
    refine h.congr' ?_
    filter_upwards [hn.eventually (eventually_ge_atTop m)] with k hk
    unfold τ Mid Fs finiteNormalizedTimeReturn
    rw [hTime (ns k) (ss k) hk,←iterate_add_apply,←iterate_add_apply,show j+m+(ns k-m)=ns k+j by omega]
  have hLo : ∀ᶠ n : ℕ in atTop, ∀ s∈I, ∀ j ≤ n-m, finiteNormalizedTimeReturn G j (τ n s) 1 < 0 := by
    filter_upwards [(tendsto_sub_atTop_nat m).eventually hPrefix,eventually_ge_atTop m] with n hn hmn s hs j hj
    have h := hn (σ s) (hσ s hs).1 j hj
    change finiteNormalizedTimeReturn G j (σ s*r^(n-m)) 1<0 at h
    rw [hTime n s hmn] at h
    exact h
  have hInv (j : ℕ) (hj : j ≤ m) : ∀ᶠ n : ℕ in atTop, ∀ s∈I,
      ((normalizedRealReturn^[j]) (Fs n s)) 1 < 0 :=
    (hBacks j hj).eventually_neg_endpoint hI
      (fun s hs => shell_negative_of_local_ball (g.domain _ (hIn s hs (m-j))))
  have hAllInv : ∀ᶠ n : ℕ in atTop, ∀ j∈Finset.range (m+1), ∀ s∈I,
      ((normalizedRealReturn^[j]) (Fs (n-m) s)) 1 < 0 :=
    (tendsto_sub_atTop_nat m).eventually ((Filter.eventually_all_finset _).2
      (fun j hj => hInv j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))))
  have hAllFor : ∀ᶠ n : ℕ in atTop, ∀ j∈Finset.range N, ∀ s∈I,
      finiteNormalizedTimeReturn G (n+j) (τ n s) 1 < 0 := by
    apply (Filter.eventually_all_finset _).2
    intro j hj
    have hj' := Finset.mem_range.mp hj
    exact (hShift j hj'.le).eventually_neg_endpoint hI (fun s hs => (hSteps j hj' s hs).1)
  have hPre : ∀ᶠ n : ℕ in atTop, ∀ s∈I, ∀ j < n+N, finiteNormalizedTimeReturn G j (τ n s) 1 < 0 := by
    filter_upwards [hLo,hAllInv,hAllFor,eventually_ge_atTop m] with n hlo hinv hfor hn s hs k hk
    by_cases hkn : k < n
    · by_cases hkm : k ≤ n-m
      · exact hlo s hs k hkm
      · let j := k-(n-m)
        have hj : j < m+1 := by dsimp only [j]; omega
        have hh := hinv j (Finset.mem_range.mpr hj) s hs
        unfold Fs finiteNormalizedTimeReturn at hh
        rw [hTime n s hn,←Function.iterate_add_apply,show j+(n-m)=k by dsimp only [j]; omega] at hh
        exact hh
    · let j := k-n
      have hj : j < N := by dsimp only [j]; omega
      have hh := hfor j (Finset.mem_range.mpr hj) s hs
      rwa [show n+j=k by dsimp only [j]; omega] at hh
  have hPreWin (j : ℕ) (_ : j < m) (s : ℝ) (hs : s∈I) : OldTipStepWindow (Rev j s) := by
    have hDom' := g.domain _ (hIn s hs (m-j))
    exact (lanford_strict_real_window_of_ball hDom').to_tipStepWindow (shell_negative_of_local_ball hDom')
  have hWin (j : ℕ) (hj : j < N) (s : ℝ) (hs : s∈I) :
      OldTipStepWindow (lanfordRealCoeffMap (g.orbit j s)) :=
    (hSteps j hj s hs).2.1.to_tipStepWindow (hSteps j hj s hs).1
  refine ⟨hShift,hPre,?_,?_⟩
  · intro C hLocalCtl
    have hCtl : ∀ᶠ n : ℕ in atTop, ∀ s∈I, OldTipControl (Fs n s) C C := by
      filter_upwards [hLocalCtl] with n hn s hs
      exact hn (σ s) (hσ s hs).1
    obtain ⟨L₁,M₁,hCtlMid⟩ := oldTipControl_iterate_of_moving_limits (Fs:=Fs) (G:=Rev) (k:=m)
      hI hCtl (fun j hj => hBacks j hj.le) hPreWin
    obtain ⟨L₂,M₂,hCtlFinal⟩ := oldTipControl_iterate_of_moving_limits
      (Fs:=Mid) (G:=fun j s => lanfordRealCoeffMap (g.orbit j s)) (k:=N)
      hI hCtlMid (fun j hj => hFor j hj.le) hWin
    refine ⟨L₂,M₂,?_⟩
    filter_upwards [(tendsto_sub_atTop_nat m).eventually hCtlFinal,eventually_ge_atTop m] with n hn hmn s hs
    have h := hn s hs
    unfold Mid Fs finiteNormalizedTimeReturn at h
    rw [hTime n s hmn,←iterate_add_apply,←iterate_add_apply,
      show N+m+(n-m)=n+N by omega] at h
    exact h
  · intro C K hK hLocalCtl hLocalPair
    have hCtl : ∀ᶠ n : ℕ in atTop, ∀ s∈I, OldTipControl (Fs n s) C C := by
      filter_upwards [hLocalCtl] with n hn s hs
      exact hn (σ s) (hσ s hs).1
    have hPair : ∀ᶠ n : ℕ in atTop, ∀ s∈I, ∀ t∈I, ∀ x∈lanfordOldInterval,
        |Fs n t x-Fs n s x|≤K*|σ t-σ s| := by
      filter_upwards [hLocalPair] with n hn s hs t ht x hx
      exact hn (σ s) (σ t) (hσ s hs).1 (hσ t ht).1 x hx
    obtain ⟨L₁,M₁,K₁,hK₁,hMidPair⟩ := oldTipControl_iterate_pair_of_moving_limits
      (Fs:=Fs) (Ref:=Rev) (ρ:=σ) (k:=m) hI hK hCtl hPair (fun j hj => hBacks j hj.le) hPreWin
    obtain ⟨_,_,K₂,hK₂,hFinalPair⟩ := oldTipControl_iterate_pair_of_moving_limits
      (Fs:=Mid) (Ref:=fun j s => lanfordRealCoeffMap (g.orbit j s)) (ρ:=σ) (k:=N)
      hI hK₁ (hMidPair.mono fun _ hn => hn.1) (hMidPair.mono fun _ hn => hn.2)
      (fun j hj => hFor j hj.le) hWin
    refine ⟨K₂*r^m,mul_nonneg hK₂ (pow_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) _),?_⟩
    filter_upwards [(tendsto_sub_atTop_nat m).eventually hFinalPair,eventually_ge_atTop m] with n hn hmn s hs t ht x hx
    have hh := hn.2 s hs t ht x hx
    have he : |σ t-σ s|=r^m*|A t-A s| := by
      rw [show σ t-σ s=d*r^m*(A t-A s) by dsimp only [σ]; ring,
        abs_mul,abs_mul,hd,one_mul,abs_of_nonneg (pow_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) _)]
    have hRet (z : ℝ) : (normalizedRealReturn^[N]) (Mid (n-m) z)=
        finiteNormalizedTimeReturn G (n+N) (d*A z*r^n) := by
      unfold Mid Fs finiteNormalizedTimeReturn
      rw [hTime n z hmn,←iterate_add_apply,←iterate_add_apply,show N+m+(n-m)=n+N by omega]
    change |((normalizedRealReturn^[N]) (Mid (n-m) t)) x-
      ((normalizedRealReturn^[N]) (Mid (n-m) s)) x|≤K₂*|σ t-σ s| at hh
    rw [hRet t,hRet s,he] at hh
    simpa only [←mul_assoc] using hh

theorem LanfordCertifiedPhaseGraph.actual_moving_itinerary_with_tip {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p) (hp : p ∈ Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hNewton : lanfordWeightedNewton p=p) {I : Set ℝ} {N : ℕ} (hI : IsCompact I)
    (hSub : I ⊆ Ioc (0:ℝ) (5/12))
    {G : ℝ → ℝ → ℝ} {c β : ℝ} (hc : c < 0) (hβ : 0 < β)
    (hLocal : ∀ ε>0, ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, |τ| ≤ β →
      ∀ x : ℝ, |x| ≤ lanfordPhaseRadius → g.K*|x| ≤ (1:ℝ)/2 → g.κ x=c*τ^2 →
      ∀ y∈Icc (-1:ℝ) 1, |finiteNormalizedTimeReturn G n (τ*((Real.sqrt g.lam)⁻¹)^n) y-
        lanfordRealCoeffMap (g.Γ x) y| ≤ ε)
    (hPrefix : ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, |τ| ≤ β → ∀ j ≤ n,
      finiteNormalizedTimeReturn G j (τ*((Real.sqrt g.lam)⁻¹)^n) 1 < 0)
    (hSteps : ∀ j < N, ∀ s∈I,
      let F := lanfordRealCoeffMap (g.orbit j s)
      F 1 < 0 ∧ StrictOldReturnWindow F ∧
      EqOn (normalizedRealReturn F) (lanfordRealCoeffMap (g.orbit (j+1) s)) (Icc (-1:ℝ) 1)) :
    ∀ d : ℝ, |d|=1 →
      (∀ j ≤ N, OldParamMovingLimit I
        (fun n s => finiteNormalizedTimeReturn G (n+j) (d*g.trialAmplitude c s*((Real.sqrt g.lam)⁻¹)^n))
        (fun s => lanfordRealCoeffMap (g.orbit j s))) ∧
      (∀ᶠ n : ℕ in atTop, ∀ s∈I, ∀ j < n+N,
        finiteNormalizedTimeReturn G j (d*g.trialAmplitude c s*((Real.sqrt g.lam)⁻¹)^n) 1 < 0) ∧
      ∀ C : ℝ, (∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, |τ| ≤ β →
        OldTipControl (finiteNormalizedTimeReturn G n (τ*((Real.sqrt g.lam)⁻¹)^n)) C C) →
        ∃ L M : ℝ, ∀ᶠ n : ℕ in atTop, ∀ s∈I,
          OldTipControl (finiteNormalizedTimeReturn G (n+N)
            (d*g.trialAmplitude c s*((Real.sqrt g.lam)⁻¹)^n)) L M := by
  intro d hd
  obtain ⟨hLim,hPre,hTip,_⟩ :=
    g.actual_moving_itinerary_with_tip_and_pairs hp hNewton hI hSub hc hβ hLocal hPrefix hSteps d hd
  exact ⟨hLim,hPre,hTip⟩

/-- The moving and earlier-scale conclusions without a request for
terminal tip control. -/
theorem LanfordCertifiedPhaseGraph.actual_moving_itinerary {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p) (hp : p ∈ Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hNewton : lanfordWeightedNewton p=p) {I : Set ℝ} {N : ℕ} (hI : IsCompact I)
    (hSub : I ⊆ Ioc (0:ℝ) (5/12))
    {G : ℝ → ℝ → ℝ} {c β : ℝ} (hc : c < 0) (hβ : 0 < β)
    (hLocal : ∀ ε>0, ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, |τ| ≤ β →
      ∀ x : ℝ, |x| ≤ lanfordPhaseRadius → g.K*|x| ≤ (1:ℝ)/2 → g.κ x=c*τ^2 →
      ∀ y∈Icc (-1:ℝ) 1, |finiteNormalizedTimeReturn G n (τ*((Real.sqrt g.lam)⁻¹)^n) y-
        lanfordRealCoeffMap (g.Γ x) y| ≤ ε)
    (hPrefix : ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, |τ| ≤ β → ∀ j ≤ n,
      finiteNormalizedTimeReturn G j (τ*((Real.sqrt g.lam)⁻¹)^n) 1 < 0)
    (hSteps : ∀ j < N, ∀ s∈I,
      let F := lanfordRealCoeffMap (g.orbit j s)
      F 1 < 0 ∧ StrictOldReturnWindow F ∧
      EqOn (normalizedRealReturn F) (lanfordRealCoeffMap (g.orbit (j+1) s)) (Icc (-1:ℝ) 1)) :
    ∀ d : ℝ, |d|=1 →
      (∀ j ≤ N, OldParamMovingLimit I
        (fun n s => finiteNormalizedTimeReturn G (n+j) (d*g.trialAmplitude c s*((Real.sqrt g.lam)⁻¹)^n))
        (fun s => lanfordRealCoeffMap (g.orbit j s))) ∧
      ∀ᶠ n : ℕ in atTop, ∀ s∈I, ∀ j < n+N,
        finiteNormalizedTimeReturn G j (d*g.trialAmplitude c s*((Real.sqrt g.lam)⁻¹)^n) 1 < 0 := by
  intro d hd
  obtain ⟨hLim,hPre,_⟩ := g.actual_moving_itinerary_with_tip hp hNewton hI hSub hc hβ hLocal hPrefix hSteps d hd
  exact ⟨hLim,hPre⟩

/-- An exact coefficient reference shell, with its finite real return
windows, suffices to transport a raw-period exclusion to the signed
family. The common predecessor depth is chosen for the whole shell. -/
theorem LanfordCertifiedPhaseGraph.actual_raw_shell_exclusion {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p) (hp : p ∈ Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hNewton : lanfordWeightedNewton p=p) {I : Set ℝ} (hI : IsCompact I)
    (hSub : I ⊆ Ioc (0:ℝ) lanfordDepth32High)
    {G : ℝ → ℝ → ℝ} {c β : ℝ} (hc : c < 0) (hβ : 0 < β)
    (hLocal : ∀ ε>0, ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, |τ| ≤ β →
      ∀ x : ℝ, |x| ≤ lanfordPhaseRadius → g.K*|x| ≤ (1:ℝ)/2 → g.κ x=c*τ^2 →
      ∀ y∈Icc (-1:ℝ) 1, |finiteNormalizedTimeReturn G n (τ*((Real.sqrt g.lam)⁻¹)^n) y-
        lanfordRealCoeffMap (g.Γ x) y| ≤ ε)
    (hPrefix : ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, |τ| ≤ β → ∀ j ≤ n,
      finiteNormalizedTimeReturn G j (τ*((Real.sqrt g.lam)⁻¹)^n) 1 < 0)
    (hSteps : ∀ j < 32, ∀ s∈I,
      let F := lanfordRealCoeffMap (g.orbit j s)
      F 1 < 0 ∧ StrictOldReturnWindow F ∧
      EqOn (normalizedRealReturn F) (lanfordRealCoeffMap (g.orbit (j+1) s)) (Icc (-1:ℝ) 1))
    (hRaw : ∀ s∈I,
      let F := lanfordRealCoeffMap (g.orbit 32 s)
      F 1∈Ioo (-1:ℝ) 0 ∧ F (F 1)∈Ioo (0:ℝ) 1 ∧ (F^[4]) 0 < 0) :
    ∀ d : ℝ, |d|=1 →
      ∀ᶠ n : ℕ in atTop, ∀ s∈I,
        ¬ IsPeriodicPt (G (d*g.trialAmplitude c s*((Real.sqrt g.lam)⁻¹)^n)) (2^(n+34)) (0:ℝ) := by
  intro d hd
  have hSub' : I ⊆ Ioc (0:ℝ) (5/12) := fun s hs =>
    ⟨(hSub hs).1,(hSub hs).2.trans (by norm_num [lanfordDepth32High])⟩
  obtain ⟨hShift,hPre⟩ := g.actual_moving_itinerary hp hNewton hI hSub' hc hβ hLocal hPrefix hSteps d hd
  refine signed_raw_shell_exclusion_of_reference hI (hShift 32 le_rfl) hPre (fun s hs => ?_)
  have hh := hRaw s hs
  have hTip : lanfordRealCoeffMap (g.orbit 32 s) 0=1 := by
    change lanfordWienerSquaredEval _ ((0:ℝ)^2)=1
    simp [lanfordWienerSquaredEval]
  refine ⟨hh.1,hh.2.1,?_⟩
  exact (raw_four_eq_at_one hTip).symm ▸ hh.2.2

#print axioms OldParamMovingLimit.iterate_along_reference
#print axioms LanfordCertifiedPhaseGraph.actual_moving_itinerary_with_tip_and_pairs
#print axioms LanfordCertifiedPhaseGraph.actual_moving_itinerary_with_tip
#print axioms LanfordCertifiedPhaseGraph.actual_moving_itinerary
#print axioms LanfordCertifiedPhaseGraph.actual_raw_shell_exclusion

end
end FeigenbaumTangency
