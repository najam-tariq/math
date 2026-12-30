import Witness.LanfordLocalSecondVariation
import Witness.LanfordSmoothPrefixVariations
import Witness.LanfordFifthJet
import Witness.LanfordSuffixVariationStep

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology
noncomputable section

private theorem smooth_old_jet_eq {P Q : ℝ→ℝ}
    (hp : ContDiff ℝ shapeSmoothOrder P) (hq : ContDiff ℝ shapeSmoothOrder Q)
    (hEq : EqOn P Q (Icc (-1:ℝ) 1)) (j : ℕ) :
    EqOn (iteratedDeriv j P) (iteratedDeriv j Q) (Icc (-1:ℝ) 1) := by
  have hn : (j:WithTop ℕ∞)≤ shapeSmoothOrder := WithTop.coe_le_coe.mpr le_top
  have hc : IsClosed {x | iteratedDeriv j P x=iteratedDeriv j Q x} :=
    isClosed_eq (hp.continuous_iteratedDeriv j hn) (hq.continuous_iteratedDeriv j hn)
  have hh : Ioo (-1:ℝ) 1 ⊆ {x | iteratedDeriv j P x=iteratedDeriv j Q x} :=
    (hEq.mono Ioo_subset_Icc_self).iteratedDeriv_of_isOpen isOpen_Ioo j
  have h := closure_minimal hh hc
  rwa [closure_Ioo (by norm_num : (-1:ℝ)≠1)] at h

private theorem old_initial_velocity_acceleration
    {H : ℝ×ℝ→ℝ} (hH : ContDiff ℝ shapeSmoothOrder H)
    (he : ∀ t, Function.Even (fun x => H (t,x))) (hz : ∀ t, H (t,0)=0)
    (h₀ : oldRealJetDense 4 (timeJetDirection H hH he hz 1 0)=0) :
    ∃ D≥0, ∀ t∈Icc (-1:ℝ) 1,
      oldDirectionJetNorm 4 (timeJetDirection H hH he hz 1 t)≤D*|t| ∧
      oldDirectionJetNorm 4 (timeJetDirection H hH he hz 2 t)≤D := by
  let I := Icc (-1:ℝ) 1
  let w := timeJetDirection H hH he hz
  let Z := fun j t => (oldRealJetDense 4 (w j t):OldRealFullJets 4)
  have hD (x : ℝ) : HasDerivAt (Z 1) (Z 2 x) x :=
    completed_timeJet_hasDerivAt hH he hz 4 1 x
  obtain ⟨D,hB⟩ := (isCompact_Icc : IsCompact I).exists_bound_of_continuousOn
    (completed_timeJet_smooth hH he hz 4 2).continuous.continuousOn
  have hI₀ : (0:ℝ)∈I := by norm_num [I]
  have hD₀ : 0≤D := (norm_nonneg _).trans (hB 0 hI₀)
  have hZ0 : Z 1 0=0 := congrArg Subtype.val h₀
  refine ⟨D,hD₀,fun t ht => ⟨?_,hB t ht⟩⟩
  have hh := Convex.norm_image_sub_le_of_norm_deriv_le (fun x _ => (hD x).differentiableAt)
    (fun x hx => by rw [(hD x).deriv]; exact hB x hx) (convex_Icc (-1:ℝ) 1) hI₀ ht
  change ‖Z 1 t-Z 1 0‖≤D*‖t-0‖ at hh
  rwa [hZ0,sub_zero,sub_zero,Real.norm_eq_abs] at hh

private theorem scaled_initial_time_jet
    {P : ℝ×ℝ→ℝ} (hP : ContDiff ℝ shapeSmoothOrder P)
    (he : ∀ t, Function.Even (fun x => P (t,x))) (hz : ∀ t, P (t,0)=0)
    {F : ℝ→ℝ} (hF : ContDiff ℝ shapeSmoothOrder F)
    (hFe : Function.Even F) (hF₀ : F 0=1)
    (q t : ℝ) {j : ℕ} (hj : j≠0) :
    let H := fun z : ℝ×ℝ => F z.2+P (q*z.1,z.2)
    let hH : ContDiff ℝ shapeSmoothOrder H :=
      (hF.comp contDiff_snd).add (hP.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd))
    let hHe : ∀ s, Function.Even (fun x => H (s,x)) := fun s x => by
      simp only [H,hFe x,he (q*s) x]
    let hH₀ : ∀ s, H (s,0)=1 := fun s => by simp only [H,hF₀,hz,add_zero]
    oldNormalizedTimeJet H hH hHe hH₀ j t=q^j • timeJetDirection P hP he hz j (q*t) := by
  intro H hH hHe hH₀
  apply Subtype.ext
  funext x
  rw [oldNormalizedTimeJet_pos_apply _ _ _ _ hj]
  change iteratedDeriv j (fun s => F x+P (q*s,x)) t=
    q^j*iteratedDeriv j (fun s => P (s,x)) (q*t)
  let f := fun s => P (s,x)
  have hf : ContDiff ℝ (j:WithTop ℕ∞) f :=
    (hP.comp (contDiff_id.prodMk contDiff_const)).of_le (WithTop.coe_le_coe.mpr le_top)
  have hs : ContDiff ℝ (j:WithTop ℕ∞) (fun s => f (q*s)) :=
    hf.comp (contDiff_const.mul contDiff_id)
  change iteratedDeriv j ((fun _ => F x)+(fun s => f (q*s))) t = q^j*iteratedDeriv j f (q*t)
  rw [iteratedDeriv_add contDiffAt_const hs.contDiffAt,iteratedDeriv_const,if_neg hj,zero_add,
    iteratedDeriv_comp_const_mul hf q]

/-- The actual signed family has uniformly bounded second scaled-time
variation throughout its long local prefix. It also supplies a jointly
smooth lift and both lower spatial jet budgets for the remaining returns. -/
theorem LanfordBranchSetup.actual_scaled_local_time_budget
    {u : ℝ} {ν : ℕ → ℝ} {F ψ W U v b : ℝ → ℝ} {a q : ℝ} {Φ : ℝ → ℝ → ℝ}
    (B : LanfordBranchSetup u ν F a ψ W U q) (HB : LanfordCoefficientEnclosure u ν)
    (hFix : EqOn (normalizedRealReturn F) F (Icc (-1:ℝ) 1))
    (HD : AnalyticQuadraticConjugateData F v b Φ)
    {lam P P₄ : ℝ} (hLam : 4<lam) (hLam₁ : lam≤5) (hP₀ : 1≤P) (hP₄₀ : 0≤P₄)
    (hP : ∀ x : CompletedOldRealJets 3, ∀ n : ℕ,
      ‖((B.realJetLinearReturn 3)^[n]) x‖≤P*lam^n*‖x‖)
    (hP₄ : ∀ x : CompletedOldRealJets 4, ∀ n : ℕ,
      ‖((B.realJetLinearReturn 4)^[n]) x‖≤P₄*lam^n*‖x‖) :
    let G := oddQuadraticConjugate F v Φ
    ∃ β>0, ∃ C≥1, ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, |τ|≤β → ∀ k≤n,
      let qₙ := ((Real.sqrt lam)⁻¹)^n
      ∃ H : ℝ×ℝ→ℝ, OldSmoothReturnLift H (fun s => finiteNormalizedTimeReturn G k (s*qₙ)) τ ∧
        OldReturnTimeBudget H τ C ∧
        FiniteJetBound 0 (fun x => deriv (deriv (fun s => H (s,x))) τ) (Icc (-1:ℝ) 1)
          (C*(lam^k*qₙ^2)) := by
  let I := Icc (-1:ℝ) 1
  let G := oddQuadraticConjugate F v Φ
  let r := (Real.sqrt lam)⁻¹
  have hLam' : 1<lam := (by norm_num : (1:ℝ)<4).trans hLam
  have hlam : 0<lam := zero_lt_one.trans hLam'
  have hr : 0<r := inv_pos.mpr (Real.sqrt_pos.2 hlam)
  have hr₁ : r<1 := inv_lt_one_of_one_lt₀
    (by rw [←Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hLam')
  have hPow : Tendsto (fun n : ℕ => r^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rwa [abs_of_pos hr])
  have hScale (n : ℕ) : lam^n*(r^n)^2=1 := by
    have hUnit : lam*r^2=1 := by
      dsimp only [r]
      rw [inv_pow,Real.sq_sqrt hlam.le,mul_inv_cancel₀ hlam.ne']
    rw [pow_right_comm r n 2,←mul_pow,hUnit,one_pow]
  obtain ⟨P₀,hP₀s,hPe,hPtip,_,_,_,hEntry₀,hEntry,_,_⟩ := B.signed_family_uniform_quadratic_jet HD 4
  obtain ⟨D,hD,hInit⟩ := old_initial_velocity_acceleration hP₀s hPe hPtip hEntry₀
  obtain ⟨L,hL,hVar⟩ := B.real_smooth_prefix_variations HB
  obtain ⟨γ,hγ,J,hJ,hFifth⟩ := B.signed_family_top_fifth_at_scaled_time HB hFix HD hLam' hP₀ hP
  obtain ⟨α,hα,A,hA,hOrb⟩ := B.signed_family_stays_local_at_scaled_time HB hFix HD hLam' hP₀ hP
  obtain ⟨ε,hε,C,hC,hBound⟩ :=
    B.real_local_second_variation_bound HB hLam hLam₁ hP₀ hP₄₀ hJ hL hD hP hP₄
  obtain ⟨δ,hδ,hδEq⟩ := Metric.mem_nhds_iff.mp hEntry
  have hAp : 0<A+1 := by linarith only [hA]
  let β := min (min α γ) (min 1 (Real.sqrt (ε/(A+1))))
  have hβ : 0<β := lt_min (lt_min hα hγ) (lt_min one_pos (Real.sqrt_pos.2 (div_pos hε hAp)))
  have hβα : β≤α := (min_le_left _ _).trans (min_le_left _ _)
  have hβγ : β≤γ := (min_le_left _ _).trans (min_le_right _ _)
  have hβ₁ : β≤1 := (min_le_right _ _).trans (min_le_left _ _)
  have hβε : β≤Real.sqrt (ε/(A+1)) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨M,hM,hFj⟩ := exists_finite_jet_bound B.branch.smoothF 3 (isCompact_Icc (a:=(-1:ℝ)) (b:=1))
  let C' := max (M+1/100) C
  have hC' : 1≤C' := (hM.trans (le_add_of_nonneg_right (by norm_num))).trans (le_max_left _ _)
  refine ⟨β,hβ,C',hC',?_⟩
  filter_upwards [hOrb,hFifth,hPow.eventually (gt_mem_nhds hδ)] with n hn hFn hTiny
  intro τ hτ
  let qₙ := r^n
  let t := τ*qₙ
  have hq : 0<qₙ := pow_pos hr _
  have hq₁ : qₙ≤1 := pow_le_one₀ hr.le hr₁.le
  have ht : |t|≤qₙ := by
    change |τ*qₙ|≤qₙ
    rw [abs_mul,abs_of_pos hq]
    exact mul_le_of_le_one_left hq.le (hτ.trans hβ₁)
  have htI : t∈I := abs_le.mp (ht.trans hq₁)
  have hBall : t∈Metric.ball (0:ℝ) δ := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    exact ht.trans_lt hTiny
  let Pₙ := fun z : ℝ×ℝ => F z.2+P₀ (qₙ*z.1,z.2)
  let U := fun s => normalizeCriticalValue (G (s*qₙ))
  have hPₙs : ContDiff ℝ shapeSmoothOrder Pₙ := (B.branch.smoothF.comp contDiff_snd).add
    (hP₀s.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd))
  have hPₙe (s : ℝ) : Function.Even (fun x => Pₙ (s,x)) := fun x => by
    simp only [Pₙ,B.chart.evenF x,hPe (qₙ*s) x]
  have hPₙ₀ (s : ℝ) : Pₙ (s,0)=1 := by simp only [Pₙ,B.branch.critical_value,hPtip,add_zero]
  have hPₙ : OldSmoothReturnLift Pₙ U τ := by
    refine ⟨hPₙs,hPₙe,hPₙ₀,?_⟩
    have hCont : ContinuousAt (fun s : ℝ => s*qₙ) τ := continuousAt_id.mul continuousAt_const
    filter_upwards [hCont.tendsto.eventually (Metric.isOpen_ball.mem_nhds hBall)] with s hs x hx
    have he := hδEq hs hx
    change P₀ (s*qₙ,x)=normalizeCriticalValue (G (s*qₙ)) x-F x at he
    change F x+P₀ (qₙ*s,x)=normalizeCriticalValue (G (s*qₙ)) x
    rw [mul_comm qₙ s,he]
    ring
  obtain ⟨w,hw⟩ := hn τ (hτ.trans hβα)
  obtain ⟨w₅,hw₅⟩ := hFn τ (hτ.trans hβγ)
  have ht₂ : τ^2≤ε/(A+1) := by
    rw [←sq_abs τ,←Real.sq_sqrt (div_nonneg hε.le hAp.le)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hτ.trans hβε) _
  have hAτ : A*τ^2≤ε := by
    have hh := (le_div_iff₀ hAp).1 ht₂
    nlinarith only [hh,sq_nonneg τ]
  have hWmatch (k : ℕ) (hk : k≤n) : EqOn (w k).val (w₅ k).val I := by
    intro x hx
    have h1 := (hw k hk).1 hx
    have h2 := (hw₅ k hk).1 hx
    change finiteNormalizedTimeReturn G k t x=F x+(w k).val x at h1
    change finiteNormalizedTimeReturn G k t x=F x+(w₅ k).val x at h2
    linarith only [h1,h2]
  have hPrior (k : ℕ) (hk : k≤n) :
      EqOn ((normalizedRealReturn^[k]) (U τ)) (F+(w k).val) I ∧
        oldDirectionJetNorm 4 (w k)≤(1:ℝ)/100 := by
    refine ⟨(hw k hk).1,?_⟩
    change ‖oldRealJetDense 4 (w k)‖≤_
    rw [oldRealJetDense_eq_of_eqOn 4 _ _ (hWmatch k hk)]
    exact (hw₅ k hk).2.1
  obtain ⟨H,hH₀,hH,hNext⟩ := B.real_actual_smooth_prefix hPₙ w n hPrior
  let K := fun k => H (min k n)
  have hK (k : ℕ) := hH (min k n) (min_le_right _ _)
  let g : ℕ → oldSmoothEvenDirections := fun k =>
    ⟨fun x => K k (τ,x)-F x,
      ((hK k).smooth.comp (contDiff_const.prodMk contDiff_id)).sub B.branch.smoothF,
      fun x => by
        change K k (τ,-x)-F (-x)=K k (τ,x)-F x
        rw [show K k (τ,-x)=K k (τ,x) from (hK k).even τ x,B.chart.evenF x],
      by change K k (τ,0)-F 0=0
         rw [show K k (τ,0)=1 from (hK k).tip τ,B.branch.critical_value,sub_self]⟩
  have hgEq (k : ℕ) (x : ℝ) : K k (τ,x)=F x+(g k).val x := by
    change K k (τ,x)=F x+(K k (τ,x)-F x)
    ring
  have hgMatch (k : ℕ) : EqOn (g k).val (w (min k n)).val I := by
    intro x hx
    have hEq := (hK k).agrees.self_of_nhds hx
    have hW := (hw (min k n) (min_le_right _ _)).1 hx
    change K k (τ,x)=finiteNormalizedTimeReturn G (min k n) t x at hEq
    change finiteNormalizedTimeReturn G (min k n) t x=F x+(w (min k n)).val x at hW
    linarith only [hgEq k x,hEq,hW]
  have hLocalSize (k : ℕ) (hk : k≤n) : oldDirectionJetNorm 4 (g k)≤ε*(lam^k*qₙ^2) := by
    change ‖oldRealJetDense 4 (g k)‖≤_
    rw [oldRealJetDense_eq_of_eqOn 4 _ _ (hgMatch k),min_eq_left hk]
    refine ((hw k hk).2.1.trans_eq (show A*lam^k*t^2=(A*τ^2)*(lam^k*qₙ^2) from by dsimp only [t]; ring)).trans ?_
    exact mul_le_mul_of_nonneg_right hAτ (by positivity)
  have hSmall (k : ℕ) : oldDirectionJetNorm 4 (g k)≤ε := by
    have hh : g k=g (min k n) := by
      apply Subtype.ext
      change (fun x => H (min k n) (τ,x)-F x)=(fun x => H (min (min k n) n) (τ,x)-F x)
      rw [min_eq_left (min_le_right k n)]
    rw [hh]
    exact (hLocalSize _ (min_le_right _ _)).trans
      (mul_le_of_le_one_right hε.le
        ((mul_le_mul_of_nonneg_right (pow_right_mono₀ hLam'.le (min_le_right k n)) (sq_nonneg _)).trans_eq (hScale n)))
  have hgSize₀ (k : ℕ) : oldDirectionJetNorm 4 (g k)≤(1:ℝ)/100 := by
    change ‖oldRealJetDense 4 (g k)‖≤_
    rw [oldRealJetDense_eq_of_eqOn 4 _ _ (hgMatch k)]
    exact (hPrior (min k n) (min_le_right _ _)).2
  have hg₅ (k : ℕ) (x : ℝ) (hx : x∈I) :
      |iteratedDeriv 5 (F+(g k).val) x|≤J := by
    have he : EqOn (F+(g k).val) (F+(w₅ (min k n)).val) I := by
      intro y hy
      change F y+(g k).val y=F y+(w₅ (min k n)).val y
      rw [hgMatch k hy,hWmatch (min k n) (min_le_right _ _) hy]
    have hh := smooth_old_jet_eq (B.branch.smoothF.add (g k).property.1)
      (B.branch.smoothF.add (w₅ (min k n)).property.1) he 5 hx
    change iteratedDeriv 5 (F+(g k).val) x=iteratedDeriv 5 (F+(w₅ (min k n)).val) x at hh
    rw [hh]
    exact (hw₅ (min k n) (min_le_right _ _)).2.2 x hx
  have hKsteps (k : ℕ) (hk : k<n) :
      ∀ᶠ s in 𝓝 τ, ∀ x, K (k+1) (s,x)=normalizedRealReturn (fun y => K k (s,y)) x := by
    simpa only [K,min_eq_left hk.le,min_eq_left (Nat.succ_le_of_lt hk)] using hNext k hk
  let V := fun k => oldNormalizedTimeJet (K k) (hK k).smooth (hK k).even (hK k).tip 1 τ
  let Z := fun k => oldNormalizedTimeJet (K k) (hK k).smooth (hK k).even (hK k).tip 2 τ
  obtain ⟨T,f,hT,hRec⟩ := hVar K (fun j => (hK j).smooth) (fun j => (hK j).even)
    (fun j => (hK j).tip) g τ n hgEq hgSize₀ hKsteps
  have hK0 : K 0=Pₙ := by simpa only [K,Nat.zero_min] using hH₀
  have hAt0 (j : ℕ) (hj : j≠0) :
      oldNormalizedTimeJet (K 0) (hK 0).smooth (hK 0).even (hK 0).tip j τ =
        qₙ^j • timeJetDirection P₀ hP₀s hPe hPtip j (qₙ*τ) := by
    have h : oldNormalizedTimeJet Pₙ hPₙs hPₙe hPₙ₀ j τ =
        qₙ^j • timeJetDirection P₀ hP₀s hPe hPtip j (qₙ*τ) :=
      scaled_initial_time_jet hP₀s hPe hPtip B.branch.smoothF B.chart.evenF B.branch.critical_value qₙ τ hj
    have hh : oldNormalizedTimeJet (K 0) (hK 0).smooth (hK 0).even (hK 0).tip j τ =
        oldNormalizedTimeJet Pₙ hPₙs hPₙe hPₙ₀ j τ := by
      apply Subtype.ext
      funext x
      rw [oldNormalizedTimeJet_pos_apply _ _ _ _ hj,oldNormalizedTimeJet_pos_apply _ _ _ _ hj,hK0]
    exact hh.trans h
  have h₁ : oldDirectionJetNorm 4 (V 0)≤D*qₙ^2 := by
    change oldDirectionJetNorm 4 (oldNormalizedTimeJet (K 0) (hK 0).smooth (hK 0).even (hK 0).tip 1 τ)≤_
    rw [hAt0 1 (by decide),pow_one,mul_comm qₙ τ]
    change ‖oldRealFullJetLinear 4 (qₙ • timeJetDirection P₀ hP₀s hPe hPtip 1 t)‖≤_
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hq]
    exact (mul_le_mul_of_nonneg_left ((hInit t htI).1.trans
      (mul_le_mul_of_nonneg_left ht hD)) hq.le).trans_eq (by ring)
  have h₂ : oldDirectionJetNorm 4 (Z 0)≤D*qₙ^2 := by
    change oldDirectionJetNorm 4 (oldNormalizedTimeJet (K 0) (hK 0).smooth (hK 0).even (hK 0).tip 2 τ)≤_
    rw [hAt0 2 (by decide),mul_comm qₙ τ]
    change ‖oldRealFullJetLinear 4 (qₙ^2 • timeJetDirection P₀ hP₀s hPe hPtip 2 t)‖≤_
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg qₙ)]
    exact (mul_le_mul_of_nonneg_left (hInit t htI).2 (sq_nonneg qₙ)).trans_eq (mul_comm _ _)
  have hOut := hBound g V Z f T n (qₙ^2) (sq_pos_of_pos hq) (by rw [hScale]) hSmall
    hLocalSize hg₅ hT h₁ h₂ hRec
  intro k hk
  refine ⟨K k,?_,⟨?_,?_,?_⟩,?_⟩
  · simpa only [K,min_eq_left hk,finiteNormalizedTimeReturn,U] using hK k
  · have hEq : (fun x => K k (τ,x))=F+(g k).val := funext (hgEq k)
    rw [hEq]
    exact (FiniteJetBound.add B.branch.smoothF (g k).property.1 (show FiniteJetBound 3 F I M from hFj)
      ((oldDirectionJetNorm_bound 4 (g k)).weaken (by decide : 3≤4) (hgSize₀ k))).weaken
      le_rfl (le_max_left _ _)
  · have hv : oldDirectionJetNorm 4 (V k)≤C' :=
      ((hOut k hk).1.trans (mul_le_of_le_one_right hC
        ((mul_le_mul_of_nonneg_right (pow_right_mono₀ hLam'.le hk) (sq_nonneg _)).trans_eq (hScale n)))).trans
        (le_max_right _ _)
    have hh := (oldDirectionJetNorm_bound 4 (V k)).weaken (by decide : 2≤4) hv
    have he : (V k).val = fun x => deriv (fun s => K k (s,x)) τ := by
      funext x
      change (oldNormalizedTimeJet (K k) (hK k).smooth (hK k).even (hK k).tip 1 τ).val x=_
      rw [oldNormalizedTimeJet_pos_apply _ _ _ _ (by decide : (1:ℕ)≠0),iteratedDeriv_one]
    rwa [he] at hh
  · have hz : oldDirectionJetNorm 0 (Z k)≤C' :=
      ((hOut k hk).2.trans (mul_le_of_le_one_right hC
        ((mul_le_mul_of_nonneg_right (pow_right_mono₀ hLam'.le hk) (sq_nonneg _)).trans_eq (hScale n)))).trans
        (le_max_right _ _)
    have hh := (oldDirectionJetNorm_bound 0 (Z k)).weaken le_rfl hz
    have he : (Z k).val = fun x => deriv (deriv (fun s => K k (s,x))) τ := by
      funext x
      change (oldNormalizedTimeJet (K k) (hK k).smooth (hK k).even (hK k).tip 2 τ).val x=_
      rw [oldNormalizedTimeJet_pos_apply _ _ _ _ (by decide : (2:ℕ)≠0),
        show (2:ℕ)=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one]
    rwa [he] at hh
  · have hz : oldDirectionJetNorm 0 (Z k)≤C'*(lam^k*qₙ^2) :=
      (hOut k hk).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    have hh := (oldDirectionJetNorm_bound 0 (Z k)).weaken le_rfl hz
    have he : (Z k).val = fun x => deriv (deriv (fun s => K k (s,x))) τ := by
      funext x
      change (oldNormalizedTimeJet (K k) (hK k).smooth (hK k).even (hK k).tip 2 τ).val x=_
      rw [oldNormalizedTimeJet_pos_apply _ _ _ _ (by decide : (2:ℕ)≠0),
        show (2:ℕ)=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one]
    rwa [he] at hh

/-- The actual signed family has uniformly bounded second scaled-time
variation throughout its long local prefix. The bound is a spatial
supremum over the old interval, including its endpoints. -/
theorem LanfordBranchSetup.actual_scaled_local_second_variation
    {u : ℝ} {ν : ℕ → ℝ} {F ψ W U v b : ℝ → ℝ} {a q : ℝ} {Φ : ℝ → ℝ → ℝ}
    (B : LanfordBranchSetup u ν F a ψ W U q) (HB : LanfordCoefficientEnclosure u ν)
    (hFix : EqOn (normalizedRealReturn F) F (Icc (-1:ℝ) 1))
    (HD : AnalyticQuadraticConjugateData F v b Φ)
    {lam P P₄ : ℝ} (hLam : 4<lam) (hLam₁ : lam≤5) (hP₀ : 1≤P) (hP₄₀ : 0≤P₄)
    (hP : ∀ x : CompletedOldRealJets 3, ∀ n : ℕ,
      ‖((B.realJetLinearReturn 3)^[n]) x‖≤P*lam^n*‖x‖)
    (hP₄ : ∀ x : CompletedOldRealJets 4, ∀ n : ℕ,
      ‖((B.realJetLinearReturn 4)^[n]) x‖≤P₄*lam^n*‖x‖) :
    let G := oddQuadraticConjugate F v Φ
    ∃ β>0, ∃ C≥0, ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, |τ|≤β → ∀ k≤n,
      ∀ x∈Icc (-1:ℝ) 1,
        let qₙ := ((Real.sqrt lam)⁻¹)^n
        |deriv (deriv (fun s => finiteNormalizedTimeReturn G k (s*qₙ) x)) τ|≤C*(lam^k*qₙ^2) := by
  let G := oddQuadraticConjugate F v Φ
  obtain ⟨β,hβ,C,hC,hBudget⟩ := B.actual_scaled_local_time_budget HB hFix HD hLam hLam₁ hP₀ hP₄₀ hP hP₄
  refine ⟨β,hβ,C,zero_le_one.trans hC,?_⟩
  filter_upwards [hBudget] with n hn τ hτ k hk x hx
  obtain ⟨H,hH,_,hAcc⟩ := hn τ hτ k hk
  have he : (fun s => H (s,x)) =ᶠ[𝓝 τ]
      fun s => finiteNormalizedTimeReturn G k (s*((Real.sqrt lam)⁻¹)^n) x :=
    hH.agrees.mono (fun s hs => hs hx)
  have hh := hAcc 0 le_rfl x hx
  rw [iteratedDeriv_zero,he.deriv.deriv_eq] at hh
  exact hh

#print axioms LanfordBranchSetup.actual_scaled_local_time_budget
#print axioms LanfordBranchSetup.actual_scaled_local_second_variation

end
end FeigenbaumTangency
