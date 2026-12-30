import Witness.LanfordFiniteSuffixCurvature
import Witness.LanfordActualEndpointCriterion

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology NNReal
noncomputable section

private theorem curvature_reference_scale_negative {p : WienerCoeffs}
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000)) : lanfordRealCoeffMap p 1 < 0 :=
  (LanfordGrid.Point.endpoint_negative_of_inside hp).trans_lt (by norm_num)

set_option maxHeartbeats 1500000 in
/-- The small local time budget transfers through the actual backward
matching and all 32 forward returns, in the actual amplitude variable. -/
theorem LanfordCertifiedPhaseGraph.actual_endpoint_curvature_of_local_budget {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p) (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hNewton : lanfordWeightedNewton p=p) {G : ℝ→ℝ→ℝ} {c β : ℝ}
    (hc : c<0) (hβ : 0<β)
    (hLocal : ∀ ε>0, ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, |τ|≤β →
      ∀ x : ℝ, |x|≤ lanfordPhaseRadius → g.K*|x|≤(1:ℝ)/2 → g.κ x=c*τ^2 →
      ∀ y∈Icc (-1:ℝ) 1, |finiteNormalizedTimeReturn G n (τ*((Real.sqrt g.lam)⁻¹)^n) y-
        lanfordRealCoeffMap (g.Γ x) y|≤ε)
    {B D L : ℝ} (hB₁ : 1≤ B) (hL₀ : 0≤ L)
    (hBudget : ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, |τ|≤β →
      ∃ H, OldSmoothReturnLift H (fun s => finiteNormalizedTimeReturn G n (s*((Real.sqrt g.lam)⁻¹)^n)) τ ∧
        OldReturnTimeBudget H τ B)
    (hTip : ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, |τ|≤β →
      OldTipControl (finiteNormalizedTimeReturn G n (τ*((Real.sqrt g.lam)⁻¹)^n)) D D)
    (hPair : ∀ᶠ n : ℕ in atTop, ∀ τ₁ τ₂ : ℝ, |τ₁|≤β → |τ₂|≤β → ∀ x∈lanfordOldInterval,
      |finiteNormalizedTimeReturn G n (τ₂*((Real.sqrt g.lam)⁻¹)^n) x-
        finiteNormalizedTimeReturn G n (τ₁*((Real.sqrt g.lam)⁻¹)^n) x|≤ L*|τ₂-τ₁|) :
    ∃ C≥0, ∀ᶠ n : ℕ in atTop, ConcaveOn ℝ
      (Icc (g.trialAmplitude c lanfordDepth32Low) (g.trialAmplitude c (5/12)))
        (fun x => lanfordScaledNegativeEndpoint G g.lam n x-C*x^2) := by
  let I := Icc lanfordDepth32Low ((5:ℝ)/12)
  have hI : IsCompact I := isCompact_Icc
  have hSub : I⊆Ioc (0:ℝ) (5/12) := fun x hx =>
    ⟨(by norm_num [lanfordDepth32Low] : 0< lanfordDepth32Low).trans_le hx.1,hx.2⟩
  have hExt : I⊆lanfordExtendedCrossing := Icc_subset_Icc_left (by norm_num [lanfordDepth32Low])
  let N : ℕ := 32
  let d : ℝ := -1
  have hd : |d|=1 := by norm_num [d]
  have hSteps (j : ℕ) (hj : j< N) (s : ℝ) (hs : s∈I) :=
    g.extended_reference_windows hp hNewton j hj s (hExt hs)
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
  let Ref := fun j s => if j< m then Rev j s else lanfordRealCoeffMap (g.orbit (j-m) s)
  have hLim (j : ℕ) (hj : j< m+N) :
      OldParamMovingLimit I (fun n s => (normalizedRealReturn^[j]) (Fs n s)) (Ref j) := by
    by_cases h : j< m
    · simpa only [Ref,if_pos h] using hBacks j h.le
    · have hk : j-m≤ N := by omega
      have hh := hFor (j-m) hk
      have he : j-m+m=j := by omega
      change OldParamMovingLimit I
        (fun n s => (normalizedRealReturn^[j-m]) ((normalizedRealReturn^[m]) (Fs n s)))
        (fun s => lanfordRealCoeffMap (g.orbit (j-m) s)) at hh
      simpa only [Ref,if_neg h,←iterate_add_apply,he] using hh
  have hWin (j : ℕ) (hj : j< m+N) (s : ℝ) (hs : s∈I) :
      OldTipStepWindow (Ref j s) := by
    by_cases h : j< m
    · have hp₁ := g.domain _ (hIn s hs (m-j))
      simpa only [Ref,if_pos h,Rev] using
        (lanford_strict_real_window_of_ball hp₁).to_tipStepWindow (curvature_reference_scale_negative hp₁)
    · have h' : j-m< N := by omega
      have hh := hSteps (j-m) h' s hs
      simpa only [Ref,if_neg h] using hh.2.1.to_tipStepWindow hh.1
  have hTip₀ : ∀ᶠ n : ℕ in atTop, ∀ s∈I, OldTipControl (Fs n s) D D := by
    filter_upwards [hTip] with n hn s hs
    exact hn (σ s) (hσ s hs).1
  let a₀ := A lanfordDepth32Low
  let a₁ := A (5/12)
  let K := Icc a₀ a₁
  have hAC := (g.trialAmplitude_extended hp hNewton hc).1
  have hDomI : I⊆Icc (0:ℝ) (5/12) := fun s hs => Ioc_subset_Icc_self (hSub hs)
  have hImage (s : ℝ) (hs : s∈K) : ∃ y∈I, A y=s :=
    intermediate_value_Icc (by norm_num [lanfordDepth32Low]) (hAC.mono hDomI) hs
  let b₀ := d*r^m
  have hr₀ : 0≤ r := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hr₁ : r≤1 := inv_le_one_of_one_le₀
    (by rw [←Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith only [hRate]))
  have hb₀ : |b₀|≤1 := by
    dsimp only [b₀]
    rw [abs_mul,hd,one_mul,abs_of_nonneg (pow_nonneg hr₀ _)]
    exact pow_le_one₀ hr₀ hr₁
  have hSigma (s : ℝ) : σ s=b₀*A s := by dsimp only [σ,b₀]; ring
  have hPair₀ : ∀ᶠ n : ℕ in atTop, ∀ s∈I, ∀ t∈I, ∀ x∈lanfordOldInterval,
      |Fs n t x-Fs n s x|≤ L*|A t-A s| := by
    filter_upwards [hPair] with n hn s hs t ht x hx
    have hh := hn (σ s) (σ t) (hσ s hs).1 (hσ t ht).1 x hx
    have hSep : |σ t-σ s|≤|A t-A s| := by
      rw [hSigma t,hSigma s,←mul_sub,abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) hb₀
    exact hh.trans (mul_le_mul_of_nonneg_left hSep hL₀)
  obtain ⟨_,_,K₀,hK₀,hPairEnd⟩ := oldTipControl_iterate_pair_of_moving_limits
    (ρ:=A) hI hL₀ hTip₀ hPair₀ hLim hWin
  have hWinSchedule (j : Fin (m+N)) :
      ∃ b>0, ∀ᶠ n : ℕ in atTop, ∀ s∈I, ∃ L' D' : ℝ,
        let F := ((normalizedRealReturn^[j.val]) (Fs n s))
        OldTipControl F L' D' ∧ OldTipStepWindow F ∧ b≤|F 1| := by
    obtain ⟨b,hb,hm⟩ := (hLim j.val j.isLt).eventually_scale_margin hI
      (fun s hs => (hWin j.val j.isLt s hs).1.2.ne)
    obtain ⟨L',D',hCtl⟩ := oldTipControl_iterate_of_moving_limits (Fs:=Fs) (G:=Ref)
      (k:=j.val) hI hTip₀ (fun i hi => hLim i (hi.trans j.isLt)) (fun i hi => hWin i (hi.trans j.isLt))
    refine ⟨b,hb,?_⟩
    filter_upwards [hm,hCtl,(hLim j.val j.isLt).eventually_tipStepWindow hI
      (hWin j.val j.isLt)] with n hn hc hw s hs
    exact ⟨L',D',hc s hs,hw s hs,hn s hs⟩
  choose margins hMargins hAll using hWinSchedule
  have hAll' := Filter.eventually_all.2 hAll
  let U := fun n s => finiteNormalizedTimeReturn G n (b₀*s*r^n)
  have hFs (n : ℕ) (s : ℝ) : U n (A s)=Fs n s := by
    unfold U Fs
    rw [hSigma]
  have hRescale (n : ℕ)
      (hn : ∀ τ : ℝ, |τ|≤β → ∃ H : ℝ×ℝ→ℝ,
        OldSmoothReturnLift H (fun s => finiteNormalizedTimeReturn G n (s*r^n)) τ ∧
          OldReturnTimeBudget H τ B) (s : ℝ) (hs : s∈K) :
      ∃ H : ℝ×ℝ→ℝ, OldSmoothReturnLift H (U n) s ∧ OldReturnTimeBudget H s B := by
    obtain ⟨y,hy,he⟩ := hImage s hs
    have hβ' : |b₀*s|≤β := by rw [←he,←hSigma]; exact (hσ y hy).1
    obtain ⟨H,hH,hBH⟩ := hn (b₀*s) hβ'
    let P := fun z : ℝ×ℝ => H (b₀*z.1,z.2)
    refine ⟨P,⟨hH.smooth.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd),
      fun s x => (show H (b₀*s,-x)=H (b₀*s,x) from hH.even (b₀*s) x),
      fun s => (show H (b₀*s,0)=1 from hH.tip (b₀*s)),?_⟩,
      hBH.rescale hH.smooth hb₀ (zero_le_one.trans hB₁)⟩
    have hc' : ContinuousAt (fun s => b₀*s) s := continuousAt_const.mul continuousAt_id
    exact hc'.tendsto.eventually hH.agrees
  let margin := fun j => if hj : j< m+N then margins ⟨j,hj⟩ else 1
  have hMarg (j : ℕ) (hj : j< m+N) : 0< margin j := by
    simpa only [margin,dif_pos hj] using hMargins ⟨j,hj⟩
  obtain ⟨C,hC,hConcave⟩ :=
    oldReturnTimeBudget_finite_suffix_concave_uniform (l:=a₀) (h:=a₁) hB₁ margin hMarg
  have hFinal : ∀ᶠ n : ℕ in atTop, ConcaveOn ℝ K
      (fun s => ((normalizedRealReturn^[m+N]) (U n s)) 1-C*s^2) := by
    filter_upwards [hBudget,hAll',hPairEnd] with n hn hw ht
    have hCont : ContinuousOn (fun s => ((normalizedRealReturn^[m+N]) (U n s)) 1) K := by
      let L' : ℝ≥0 := ⟨K₀,hK₀⟩
      apply (show LipschitzOnWith L' (fun s => ((normalizedRealReturn^[m+N]) (U n s)) 1) K from ?_).continuousOn
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro s hs t ht'
      obtain ⟨y,hy,he⟩ := hImage s hs
      obtain ⟨z,hz,hz'⟩ := hImage t ht'
      rw [←he,←hz',Real.dist_eq,Real.dist_eq,hFs,hFs]
      exact ht.2 z hz y hy 1 (by norm_num [lanfordOldInterval])
    refine hConcave (U n) hCont (fun t ht => hRescale n hn t (interior_subset ht)) ?_
    intro j hj t ht
    obtain ⟨y,hy,he⟩ := hImage t ht
    rw [←he,hFs]
    simpa only [margin,dif_pos hj] using hw ⟨j,hj⟩ y hy
  refine ⟨C,hC,?_⟩
  filter_upwards [(tendsto_sub_atTop_nat m).eventually hFinal,eventually_ge_atTop m] with n hn hmn
  have hEq : (fun s => ((normalizedRealReturn^[m+N]) (U (n-m) s)) 1-C*s^2) =
      fun s => lanfordScaledNegativeEndpoint G g.lam n s-C*s^2 := by
    funext s
    unfold U finiteNormalizedTimeReturn lanfordScaledNegativeEndpoint
    rw [←iterate_add_apply,show m+N+(n-m)=n+32 by dsimp only [N]; omega]
    rw [show b₀*s*r^(n-m) = -s*r^n by
      calc
        _ = d*s*(r^m*r^(n-m)) := by dsimp only [b₀]; ring
        _ = _ := by rw [←pow_add,Nat.add_sub_of_le hmn]; simp only [d,neg_one_mul]]
    rfl
  exact hEq ▸ hn

#print axioms LanfordCertifiedPhaseGraph.actual_endpoint_curvature_of_local_budget

end
end FeigenbaumTangency
