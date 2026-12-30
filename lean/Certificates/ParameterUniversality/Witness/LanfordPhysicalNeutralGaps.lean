import Witness.FullBranchSigned
import Witness.PhysicalContactLift
import Witness.AttractingGerms
import Witness.LanfordCenterWord
import Witness.LanfordPhysicalNeutralTransport
import Witness.LanfordRawNeutralOrbit
import Witness.LanfordOldOrbitLifts
import Witness.CenterStability

namespace FeigenbaumTangency.LanfordFlipBox
open Set Filter Function
open scoped Topology
noncomputable section

/-- A marked point of the same least period for every physical multiplier. -/
def CenterBranch (f : ℝ→ℝ) (critical : ℝ) (k : ℕ) (p u z : ℝ) : Prop :=
  ∃ X : ℝ→ℝ, ContinuousOn X (Icc p u) ∧ X p=critical ∧ X u=z ∧
    ∀ q∈Icc p u, minimalPeriod (fun x => q*f x) (X q)=k

theorem aligned_center_branch_of_path {f param pt : ℝ→ℝ} {s b : ℝ} {k : ℕ}
    (hs : s<b) (hp : ContinuousOn param (Icc s b)) (hm : StrictAntiOn param (Icc s b))
    (hx : ContinuousOn pt (Icc s b))
    (hper : ∀ a∈Icc s b, minimalPeriod (fun x => param a*f x) (pt a)=k) :
    ∃ X : ℝ→ℝ, ContinuousOn X (Icc (param b) (param s)) ∧ X (param b)=pt b ∧ X (param s)=pt s ∧
      (∀ q∈Icc (param b) (param s), minimalPeriod (fun x => q*f x) (X q)=k) ∧
      ∀ r∈Icc s b, X (param r)=pt r := by
  let I := Icc s b
  let J := Icc (param b) (param s)
  let g := invFunOn param I
  have h : SurjOn param I J := intermediate_value_Icc' hs.le hp
  have hg : MapsTo g J I := h.mapsTo_invFunOn
  have hc : ContinuousOn g J := by
    let inv : J → I := fun q => ⟨g q,hg q.property⟩
    have hi : Injective (I.restrict param) :=
      fun a b e => Subtype.ext (hm.injOn a.property b.property e)
    have he := hp.restrict.isClosedEmbedding hi
    have hci : Continuous inv := by
      apply he.isInducing.continuous_iff.mpr
      have eq : (I.restrict param) ∘ inv = fun q : J => (q:ℝ) :=
        funext fun q => h.rightInvOn_invFunOn q.property
      rw [eq]
      exact continuous_subtype_val
    exact continuousOn_iff_continuous_restrict.mpr (continuous_subtype_val.comp hci)
  refine ⟨pt ∘ g,hx.comp hc hg,congrArg pt (hm.injOn.leftInvOn_invFunOn (right_mem_Icc.mpr hs.le)),
    congrArg pt (hm.injOn.leftInvOn_invFunOn (left_mem_Icc.mpr hs.le)),?_,
    fun _ hr => congrArg pt (hm.injOn.leftInvOn_invFunOn hr)⟩
  intro q hq
  have hq' := hper (g q) (hg hq)
  rw [show param (g q)=q from h.rightInvOn_invFunOn hq] at hq'
  exact hq'

theorem center_branch_of_path {f param pt : ℝ→ℝ} {s b : ℝ} {k : ℕ}
    (hs : s<b) (hp : ContinuousOn param (Icc s b)) (hm : StrictAntiOn param (Icc s b))
    (hx : ContinuousOn pt (Icc s b))
    (hper : ∀ a∈Icc s b, minimalPeriod (fun x => param a*f x) (pt a)=k) :
    CenterBranch f (pt b) k (param b) (param s) (pt s) := by
  obtain ⟨X,hc,hb,hs',hP,_⟩ := aligned_center_branch_of_path hs hp hm hx hper
  exact ⟨X,hc,hb,hs',hP⟩

#print axioms aligned_center_branch_of_path
#print axioms center_branch_of_path

private theorem scale_continuous {G : ℝ→ℝ→ℝ} {T : ℝ→ℝ} {I : Set ℝ} {k : ℕ}
    (ht : ContinuousOn T I) (hs : ∀ a∈I, ContinuousAt (fun t => realReturnScale (G t) k) (T a)) :
    ContinuousOn (fun a => realReturnScale (G (T a)) k) I := by
  intro a ha
  exact (hs a ha).comp_continuousWithinAt (f:=T) (ht a ha)

set_option maxHeartbeats 2600000 in
/-- The same literal shape has first-new critical centers with the
square-root gap law and a repelling orbit of the old period strictly
on a continuous branch from each sufficiently late center. A transverse neutral point
precedes that repelling mark. -/
theorem exists_physical_repelling_gaps :
    ∃ lam : ℝ, (4669201609101:ℝ)/10^12≤lam ∧ lam≤(4669201609105:ℝ)/10^12 ∧
      Real.sqrt lam≠lam ∧
      ∀ᶠ eps in 𝓝[>] (0:ℝ), 0<eps ∧ ∃ pStar∈Ioo (0:ℝ) 1,
        ∃ f critical cutoff, AppendixAShape f critical cutoff ∧ deriv (deriv f) critical<0 ∧
          ∃ B : ℕ→ℝ, Tendsto B atTop (𝓝 pStar) ∧
            Tendsto (gapRatio B) atTop (𝓝 (Real.sqrt lam)) ∧
            ∀ᶠ n : ℕ in atTop, B n∈Ioo (0:ℝ) pStar ∧ B n<B (n+1) ∧
              minimalPeriod (fun x => B n*f x) critical=2^(n+33) ∧
              ReadsWord (fun x => B n*f x) critical (n+32) ∧
              firstNewAfter (fun p x => p*f x) critical (2^(n+34)) (B n) (B (n+1)) ∧
              (∀ a∈Ioo (B n) (B (n+1)), PairBounds (fun x => a*f x) critical) ∧
              ∃ u∈Ioo (B n) (B (n+1)), ∃ z : ℝ,
                minimalPeriod (fun y => u*f y) z=2^(n+33) ∧
                deriv ((fun y => u*f y)^[2^(n+33)]) z< -1 ∧
                (z-critical)*(((fun y => u*f y)^[2^(n+32)]) critical-critical)<0 ∧
                ∃ X : ℝ→ℝ, ContinuousOn X (Icc (B n) (B (n+1))) ∧ X (B n)=critical ∧ X u=z ∧
                  (∀ q∈Icc (B n) (B (n+1)), minimalPeriod (fun x => q*f x) (X q)=2^(n+33)) ∧
                  ∃ v∈Ioo (B n) u, cycleSlope f (2^(n+33)) (v,X v)= -1 ∧
                    contactSlope f (2^(n+33)) v (X v)<0 ∧
                    ∀ q∈Ioo (B n) (B (n+1)), cycleSlope f (2^(n+33)) (q,X q)= -1 → q=v := by
  have hIpos : Icc ((8923:ℝ)/100000) ((2057:ℝ)/5000)⊆Ioc (0:ℝ) lanfordDepth32High :=
    fun _ hs => ⟨(by norm_num : (0:ℝ)<8923/100000).trans_le hs.1,
      hs.2.trans (by norm_num [lanfordDepth32High])⟩
  obtain ⟨p,hp,hN,F,a,ψ,W,U,q,B,g,v,b,P,hΦ,hLo,hHi,hFlow,hSmooth,hOdd,hAn,c,hc,⟨D⟩⟩ :=
    exists_lanford_certified_negative_family
  have hpB := Metric.ball_subset_closedBall hp
  let G := oddQuadraticConjugate F v hΦ
  let A := g.trialAmplitude c
  let r := (Real.sqrt g.lam)⁻¹
  let l := g.previousAmplitude lanfordDepth32High
  let T := signedTime g c
  obtain ⟨hl,hSeam,roots,hU,hPre,hRaw⟩ := D.joined_negative_profile_of_reference hpB hN hc hLo hHi isCompact_Icc hIpos lanford_full_bulk_reference
  let time := fun n => T n (roots n)
  let J := Icc (0:ℝ) (5/12)
  have hTrial : lanfordTrialBracket⊆J :=
    Icc_subset_Icc (by norm_num [lanfordDepth32Low]) (by norm_num [lanfordDepth32High])
  obtain ⟨hAC,hMono,_,hApos⟩ := g.trialAmplitude_extended hpB hN hc
  obtain ⟨M,hM⟩ := (isCompact_Icc : IsCompact J).exists_bound_of_continuousOn hAC
  have hsqrt : 1<Real.sqrt g.lam := by
    rw [←Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by linarith only [hLo])
  have hr : 0<r := inv_pos.mpr (zero_lt_one.trans hsqrt)
  have hr₁ : r<1 := inv_lt_one_of_one_lt₀ hsqrt
  have hPow : Tendsto (fun n : ℕ => r^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rwa [abs_of_pos hr])
  have hR : Tendsto (fun n : ℕ => M*r^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hPow.const_mul M
  have hTime : Tendsto time atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hRaw,hR.eventually (gt_mem_nhds hε)] with n hn hNear
    rw [Real.dist_eq,sub_zero]
    change |-A (roots n)*r^n|<ε
    rw [abs_mul,abs_neg,abs_of_nonneg (pow_nonneg hr.le _)]
    exact (mul_le_mul_of_nonneg_right (by simpa only [Real.norm_eq_abs] using hM _ (hTrial hn.1))
      (pow_nonneg hr.le _)).trans_lt hNear
  have hFa : a<F a := by linarith only [B.scale_interval.2,B.anchor]
  have hq : q∈Ioo (0:ℝ) 1 :=
    ⟨(by norm_num : (0:ℝ)<53/100).trans B.repelling_domain.1,B.repelling_domain.2⟩
  obtain ⟨right,_,hCore⟩ := B.branch.shapeCore_of_repeller
    B.chart hFlow hFa B.peak hq B.repelling_fixed B.repelling_slope
  have hLeft : F (-1)= -a := by rw [B.chart.evenF]; exact B.branch.right_endpoint
  have hRight := B.branch.right_endpoint
  obtain ⟨_,_,_,hReturns⟩ := hAn.critical_returns_on_invariant_collar hFlow
    B.branch.scale_pos B.branch.scale_lt_one hCore.map_smooth.continuous hLeft hRight
    B.chart.old_mapsTo hSmooth hOdd
  have hRealize := hCore.exists_appendixA_with_all_physical_returns hFlow B.branch.scale_pos
    hRight hCore.left_outer.le (by linarith only [B.branch.scale_lt_one]) B.chart.old_mapsTo
  have hNe : Real.sqrt g.lam≠g.lam := by
    intro he
    have hLam : 1<g.lam := by linarith only [hLo]
    have hh := Real.sq_sqrt (show 0≤g.lam by linarith only [hLam])
    rw [he] at hh
    nlinarith only [hh,mul_pos (zero_lt_one.trans hLam) (sub_pos.mpr hLam)]
  refine ⟨g.lam,hLo,hHi,hNe,?_⟩
  filter_upwards [hRealize,self_mem_nhdsWithin] with eps he hε
  have heps : 0<eps := hε
  obtain ⟨pStar,hpStar,rightCut,hCut,f,cutoff,hShape,hAgree,hShapeCore,hFamily⟩ := he
  let critical := embedding P pStar eps 0
  let m := physicalParameter pStar eps
  have hTrap : ∀ᶠ t in 𝓝 (0:ℝ), MapsTo (hΦ t ∘ F)
      (Icc ((-1-a)/2) rightCut) (Icc ((-1-a)/2) rightCut) := hFamily.mono (fun _ h => h.2.1)
  obtain ⟨ρ,hρ,hSlope⟩ := strict_slope_near_zero B
    (lanford_enclosure_of_weighted_dist (Metric.mem_closedBall.mp hpB)) hAn hFlow.zero_time
  have hTrans := physical_branch_transport hρ hAn hFlow B.branch.scale_pos B.branch.scale_lt_one
    hCore.map_smooth.continuous hLeft hRight B.chart.old_mapsTo hSmooth hpStar.1 heps
    (by linarith only [B.branch.scale_pos] : (-1-a)/2< -(2:ℝ)/5) hCut.1 hShape.smooth hShapeCore hTrap
  have ho (t : ℝ) : embedding P pStar eps (oddQuadraticCoordinate v t 0)=critical := by
    have hv0 := hOdd 0
    rw [neg_zero] at hv0
    simp [critical,oddQuadraticCoordinate,show v 0=0 by linarith only [hv0]]
  have hTransfer := hTrans.mono (fun _ h => h.2)
  have hContact : ∀ᶠ t in 𝓝 (0:ℝ), PairBounds (fun z => m t*f z) critical := by
    filter_upwards [hTrans,hSlope,hFamily] with t ht hsl hFam
    exact ht.1 critical cutoff hShape hFam.1 (ho t) hsl
  have hExclude : ∀ᶠ n : ℕ in atTop, ∀ a∈Ioo (m (time n)) (m (time (n+1))),
      PairBounds (fun x => a*f x) critical := by
    obtain ⟨e,he,heq⟩ := Metric.mem_nhds_iff.mp hContact
    have hn := hTime.eventually (Metric.ball_mem_nhds _ he)
    have hs : StrictMono m := physicalParameter_strictMono hpStar.1 heps
    have hm : Continuous m := by unfold m physicalParameter; fun_prop
    filter_upwards [hn,(tendsto_add_atTop_nat 1).eventually hn] with n h1 h2 a ha
    have hlt := hs.lt_iff_lt.mp (ha.1.trans ha.2)
    obtain ⟨t,ht,rfl⟩ := intermediate_value_Ioo hlt.le hm.continuousOn ha
    exact heq ((convex_ball (0:ℝ) e).ordConnected.out h1 h2 (Ioo_subset_Icc_self ht))
  have hRet : ∀ᶠ t in 𝓝 (0:ℝ), m t∈Ioo (0:ℝ) 1 ∧
      ∀ n : ℕ, ((G t)^[n]) 0=0 ↔ ((fun y => m t*f y)^[n]) critical=critical := by
    filter_upwards [hFamily,hReturns] with t ht hrt
    exact ⟨ht.1,fun n => (hrt.2 n).2.trans (ht.2.2 n).2⟩
  have hM₀ : m 0=pStar := by simp [m,physicalParameter]
  have hT : Tendsto (fun n => m (time n)) atTop (𝓝 pStar) := by
    rw [←hM₀]
    exact (physicalParameter_hasDerivAt pStar eps).continuousAt.tendsto.comp hTime
  have hPer : ∀ᶠ n : ℕ in atTop, roots n∈lanfordTrialBracket ∧
      IsPeriodicPt (G (T n (roots n))) (2^(n+33)) 0 := by
    filter_upwards [hRaw] with n hn
    refine ⟨hn.1,?_⟩
    rw [←hn.2.1]
    exact isPeriodicPt_minimalPeriod _ _
  obtain ⟨hOrd,hGap⟩ := g.bracketed_negative_gap hpB hN hc
    (physicalParameter_hasDerivAt pStar eps) (div_pos hpStar.1 heps) roots hU hPre hPer
  obtain ⟨δ,hδ,hδEq⟩ := Metric.mem_nhds_iff.mp hRet
  have hNear : ∀ᶠ n : ℕ in atTop, time n∈Metric.ball (0:ℝ) δ :=
    hTime.eventually (Metric.ball_mem_nhds _ hδ)
  have hPos : ∀ᶠ n : ℕ in atTop, 0<G (time n) 0 := by
    have hj := hAn.jet 0 (by norm_num)
    have hC : ContinuousAt (fun t => G t 0) 0 := hj.analytic.continuousAt
    have heq : G 0 0=1 := hj.value.trans B.branch.critical_value
    exact (hC.tendsto.comp hTime).eventually (lt_mem_nhds
      (show 0<G 0 0 by rw [heq]; norm_num))
  have hNearNext := (tendsto_add_atTop_nat 1).eventually hNear
  have hQuadratic : deriv (deriv f) critical<0 :=
    hCore.regular_physical_peak hpStar.1 heps (zero_lt_one.trans hCut.1) hShape hAgree
  refine ⟨heps,pStar,hpStar,f,critical,cutoff,hShape,hQuadratic,fun n => m (time n),hT,hGap,?_⟩
  have hNxt := (tendsto_add_atTop_nat 1).eventually hRaw
  obtain ⟨η,hη,hB⟩ := Metric.mem_nhds_iff.mp hTransfer
  have hAll : ∀ᶠ n : ℕ in atTop, ∀ s∈J, T n s∈Metric.ball (0:ℝ) η := by
    filter_upwards [hR.eventually (gt_mem_nhds hη)] with n hNear s hs
    have ht : T n s∈Metric.ball (0:ℝ) η := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero]
      change |-A s*r^n|<η
      rw [abs_mul,abs_neg,abs_of_nonneg (pow_nonneg hr.le _)]
      exact (mul_le_mul_of_nonneg_right (by simpa only [Real.norm_eq_abs] using hM s hs)
        (pow_nonneg hr.le _)).trans_lt hNear
    exact ht
  filter_upwards [hRaw,hNxt,hOrd,hNear,hNearNext,full_branch_signed g hpB hN hLo hHi hc D,hAll,
    actual_reads_word g hpB hN hc D,hPos,hExclude]
    with n hn hNext hOrder hnNear hnNext hNeutral hTr hReads hpos hEx
  obtain ⟨hBr,hExact,_,_,_,hFirst⟩ := hn
  have hNeg : time n<0 := by
    have ha := hApos (roots n) (hTrial hBr) (by
      have h := hBr.1
      norm_num [lanfordDepth32Low] at h
      linarith)
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos ha) (pow_pos hr _)
  have hMlt : m (time n)<pStar :=
    (physicalParameter_strictMono hpStar.1 heps hNeg).trans_eq hM₀
  have hPhysical := hδEq hnNear
  have hMin : minimalPeriod (G (time n)) (0:ℝ)=minimalPeriod (fun x => m (time n)*f x) critical :=
    minimalPeriod_eq_minimalPeriod_iff.mpr hPhysical.2
  have hSeed := first_new_at_physical_of_time hpStar.1 heps hnNear hnNext
    (fun t ht => (hδEq ht).2 _) (hFirst Subset.rfl)
  have hWord : ReadsWord (fun x => m (time n)*f x) critical (n+32) := by
    intro j hj hj'
    have hh := (hB (hTr (roots n) (hTrial hBr))).1.2 j
    dsimp only at hh
    rw [ho] at hh
    exact hh.symm.trans (hReads (roots n) hBr hpos j hj hj')
  refine ⟨⟨hPhysical.1.1,hMlt⟩,hOrder,hMin.symm.trans hExact,hWord,hSeed,hEx,?_⟩
  obtain ⟨V,hV,hVb,hPoints,hDiff,hμ,t,ht,hneu,hreg,hunique⟩ := hNeutral (roots n) hBr hExact
  let s := (14/100:ℝ)
  let d := (884/10000:ℝ)
  have hs : s∈Ico (14/100:ℝ) (16/100) := ⟨le_rfl,by norm_num [s]⟩
  have hds : d<s := by norm_num [d,s]
  have hsJ : s∈J := ⟨(by norm_num : (0:ℝ)≤14/100).trans hs.1,
    hs.2.le.trans (by norm_num)⟩
  have hBefore : s<roots n :=
    hs.2.trans_le ((by norm_num [lanfordDepth32Low] : (16:ℝ)/100≤lanfordDepth32Low).trans hBr.1)
  have hSeamJ : l∈J := ⟨hl.1.le,hl.2.le.trans (by norm_num)⟩
  have hAfter : l<s := hl.2.trans_le ((by norm_num : (89:ℝ)/1000<14/100).le.trans hs.1)
  have hHigh : lanfordDepth32High∈J := by norm_num [J,lanfordDepth32High]
  have hLower : time n<T n s :=
    mul_lt_mul_of_pos_right (neg_lt_neg (hMono hsJ (hTrial hBr) hBefore)) (pow_pos hr n)
  have hUpper : T n s<time (n+1) := by
    have hNextA : A (roots (n+1))≤A lanfordDepth32High :=
      hMono.monotoneOn (hTrial hNext.1) hHigh hNext.1.2
    have hGapA : A (roots (n+1))*r<A s :=
      (mul_le_mul_of_nonneg_right hNextA hr.le).trans_lt
        (hSeam.symm.trans_lt (hMono hSeamJ hsJ hAfter))
    change -A s*r^n < -A (roots (n+1))*r^(n+1)
    rw [pow_succ',←mul_assoc,neg_mul (A (roots (n+1))) r]
    exact mul_lt_mul_of_pos_right (neg_lt_neg hGapA) (pow_pos hr n)
  have hFull : d<roots n := hds.trans hBefore
  let I := Icc d (roots n)
  let y := fun a => realReturnScale (G (T n a)) (n+32)*V a
  let pt := fun a => embedding P pStar eps (oddQuadraticCoordinate v (T n a) (y a))
  let par := fun a => m (T n a)
  have hSub : I⊆J := Icc_subset_Icc (by norm_num [d]) (hTrial hBr).2
  have hFar : m (time (n+1))<par d := by
    let z := roots (n+1)
    have hz := hTrial hNext.1
    have hDom := ((g.extended_seed_preparation hpB hN).2 z hz).1
    have hk := g.seedSlope_neg hpB hN
    have hz0 : 0<z := (by norm_num [lanfordDepth32Low] : (0:ℝ)<lanfordDepth32Low).trans_le hNext.1.1
    obtain ⟨hzp,hz1,hz2⟩ := g.previousAmplitude_bounds hk hDom hz0
    have hdz : d<g.previousAmplitude z := by
      have hm' := mul_le_mul_of_nonneg_right hHi hzp.le
      have hb' : lanfordDepth32Low≤z := hNext.1.1
      unfold d
      unfold lanfordDepth32Low at hb'
      linarith only [hm',hz2,hb']
    have hzJ : g.previousAmplitude z∈J := by
      refine ⟨hzp.le,?_⟩
      have hm' := mul_le_mul_of_nonneg_right hLo hzp.le
      have hb' : z≤5/12 := hz.2
      linarith only [hm',hz1,hb']
    have he := g.previousAmplitude_time hk.ne hDom c (-1) n
    simp only [neg_one_mul] at he
    apply physicalParameter_strictMono hpStar.1 heps
    change -A z*r^(n+1)< -A d*r^n
    rw [show -A z*r^(n+1)= -A (g.previousAmplitude z)*r^n from he.symm]
    exact mul_lt_mul_of_pos_right (neg_lt_neg (hMono (hSub (left_mem_Icc.mpr hFull.le)) hzJ hdz))
      (pow_pos hr n)
  have hTcont : ContinuousOn (T n) I := (hAC.mono hSub).neg.mul continuousOn_const
  have hSc : ContinuousOn (fun a => realReturnScale (G (T n a)) (n+32)) I :=
    scale_continuous (G:=G) (k:=n+32) hTcont (fun a ha => (hB (hTr a (hSub ha))).1.1 (n+32))
  have hY : ContinuousOn y I := hSc.mul hV
  have hPt : ContinuousOn pt I := by
    have hv := hSmooth.continuous.comp_continuousOn hY
    have hdv := (contDiff_infty_iff_deriv.mp hSmooth).2.continuous.comp_continuousOn hY
    have hQ : ContinuousOn (fun a => oddQuadraticCoordinate v (T n a) (y a)) I :=
      (hY.add (hTcont.mul hv)).add ((hTcont.mul hTcont).mul
        ((continuousOn_const (c:=(1/2:ℝ))).mul (hdv.mul hv)))
    exact (continuousOn_const (c:=pStar)).mul ((hFlow.primitive_smooth.continuous.comp_continuousOn hQ).div_const eps).rexp
  have hPar : ContinuousOn par I :=
    (continuousOn_const (c:=pStar)).mul (hTcont.div_const eps).rexp
  have hAnti : StrictAntiOn par I := fun _ ha _ hb hab =>
    physicalParameter_strictMono hpStar.1 heps
      (mul_lt_mul_of_pos_right (neg_lt_neg (hMono (hSub ha) (hSub hb) hab)) (pow_pos hr n))
  have hPerPt : ∀ a∈I, minimalPeriod (fun x => par a*f x) (pt a)=2^(n+33) := by
    intro a ha
    have hP := hPoints a ha
    exact ((hB (hTr a (hSub ha))).2.1 (n+33) _ hP.1).symm.trans hP.2
  have hCtr : pt (roots n)=critical := by
    have hv0 := hOdd 0
    rw [neg_zero] at hv0
    simp [pt,y,hVb,oddQuadraticCoordinate,show v 0=0 by linarith only [hv0],critical]
  have hPath := aligned_center_branch_of_path hFull hPar hAnti hPt hPerPt
  rw [hCtr] at hPath
  obtain ⟨X,hX,hXb,hXs,hXP,hAlign⟩ := hPath
  have htI : t∈Ioo s (roots n) :=
    ⟨ht.1,ht.2.trans_le ((by norm_num [lanfordDepth32Low] :
      (16:ℝ)/100≤lanfordDepth32Low).trans hBr.1)⟩
  have hIt : I∈𝓝 t := Icc_mem_nhds (hds.trans htI.1) htI.2
  have hti := mem_of_mem_nhds hIt
  have hvt : par t∈Ioo (par (roots n)) (par s) :=
    ⟨hAnti hti (right_mem_Icc.mpr hFull.le) htI.2,hAnti ⟨hds.le,hBefore.le⟩ hti htI.1⟩
  have hVc := hV.continuousAt hIt
  let M := fun q => cycleSlope f (2^(n+33)) (q,X q)
  have hpair (a : ℝ) (ha : a∈Ioo d (roots n)) :
      twiceMap (flipReturn g G c n) (a,V a)=V a ∧
      M (par a)=twiceMult (flipReturn g G c n) (a,V a) := by
    have hai : a∈I := Ioo_subset_Icc_self ha
    obtain ⟨haV,hfix,hD⟩ := hDiff a ⟨ha.1.le,ha.2⟩
    have hder := (hB (hTr a (hSub hai))).2.2 (n+32) (V a) haV (hPoints a hai).2 hD
    refine ⟨hfix,?_⟩
    unfold M
    rw [hAlign a hai]
    exact hder.2.1.deriv
  have hmatch : ∀ᶠ a in 𝓝 t, twiceMap (flipReturn g G c n) (a,V a)=V a ∧
      M (par a)=twiceMult (flipReturn g G c n) (a,V a) :=
    (eventually_mem_set.mpr (Ioo_mem_nhds (hds.trans htI.1) htI.2)).mono hpair
  have hflip : M (par t)= -1 := hmatch.self_of_nhds.2.trans hneu.2
  have hMD := marked_contact_deriv hShape.smooth hvt.1
    (hAnti (left_mem_Icc.mpr hFull.le) hti (hds.trans htI.1)) hX hXP hflip
  have hSlope' := hreg.physical_sign (M:=M) hpStar.1 heps (pow_pos hr n)
    (mem_of_superset hIt hSub) hAC hMono hVc hmatch hMD
  obtain ⟨hx,_,hZ⟩ := hDiff s ⟨hds.le,hBefore⟩
  have hEnd := (hB (hTr s hsJ)).2.2 (n+32) (V s) hx (hPoints s ⟨hds.le,hBefore.le⟩).2 hZ
  have hOpp := hEnd.2.2
  dsimp only at hOpp
  rw [ho] at hOpp
  have hpart : Icc (par (roots n)) (m (time (n+1)))⊆Icc (par (roots n)) (par d) :=
    Icc_subset_Icc_right hFar.le
  refine ⟨m (T n s),⟨physicalParameter_strictMono hpStar.1 heps hLower,
    physicalParameter_strictMono hpStar.1 heps hUpper⟩,pt s,hEnd.1,hEnd.2.1.deriv.trans_lt hμ,hOpp,
    X,hX.mono hpart,hXb,hAlign s ⟨hds.le,hBefore.le⟩,fun z hz => hXP z (hpart hz),
    par t,hvt,hflip,hSlope',?_⟩
  intro q hq he
  obtain ⟨a,ha,rfl⟩ := intermediate_value_Ioo' hFull.le hPar
    (show q∈Ioo (par (roots n)) (par d) from ⟨hq.1,hq.2.trans hFar⟩)
  have hat := hunique a ⟨ha.1.le,ha.2⟩ ((hpair a ha).2.symm.trans he)
  rw [hat]

theorem exists_physical_neutral_gaps :
    ∃ lam : ℝ, (4669201609101:ℝ)/10^12≤lam ∧ lam≤(4669201609105:ℝ)/10^12 ∧
      Real.sqrt lam≠lam ∧
      ∀ᶠ eps in 𝓝[>] (0:ℝ), 0<eps ∧ ∃ pStar∈Ioo (0:ℝ) 1,
        ∃ f critical cutoff, AppendixAShape f critical cutoff ∧ deriv (deriv f) critical<0 ∧
          ∃ B : ℕ→ℝ, Tendsto B atTop (𝓝 pStar) ∧
            Tendsto (gapRatio B) atTop (𝓝 (Real.sqrt lam)) ∧
            ∀ᶠ n : ℕ in atTop, B n∈Ioo (0:ℝ) pStar ∧ B n<B (n+1) ∧
              minimalPeriod (fun x => B n*f x) critical=2^(n+33) ∧
              ReadsWord (fun x => B n*f x) critical (n+32) ∧
              firstNewAfter (fun p x => p*f x) critical (2^(n+34)) (B n) (B (n+1)) ∧
              (∀ a∈Ioo (B n) (B (n+1)), PairBounds (fun x => a*f x) critical) ∧
              ∃ u∈Ioo (B n) (B (n+1)), ∃ z : ℝ,
                minimalPeriod (fun y => u*f y) z=2^(n+33) ∧
                HasDerivAt ((fun y => u*f y)^[2^(n+33)]) (-1) z ∧
                ∃ w∈Ioo u (B (n+1)), ∃ X : ℝ→ℝ, ContinuousOn X (Icc (B n) (B (n+1))) ∧
                  X (B n)=critical ∧ X u=z ∧
                  (∀ q∈Icc (B n) (B (n+1)), minimalPeriod (fun y => q*f y) (X q)=2^(n+33)) ∧
                  (∀ q∈Ico (B n) u, |deriv ((fun y => q*f y)^[2^(n+33)]) (X q)|<1) ∧
                  deriv ((fun y => w*f y)^[2^(n+33)]) (X w)< -1 ∧
                  (X w-critical)*(((fun y => w*f y)^[2^(n+32)]) critical-critical)<0 ∧
                  ∃ v∈Ioo (B n) w, cycleSlope f (2^(n+33)) (v,X v)= -1 ∧
                    contactSlope f (2^(n+33)) v (X v)<0 ∧
                    ∀ q∈Ioo (B n) (B (n+1)), cycleSlope f (2^(n+33)) (q,X q)= -1 → q=v := by
  obtain ⟨lam,hLo,hHi,hNe,hProfile⟩ := exists_physical_repelling_gaps
  refine ⟨lam,hLo,hHi,hNe,?_⟩
  filter_upwards [hProfile] with eps he
  obtain ⟨heps,pStar,hStar,f,c,d,hShape,hQuad,B,hT,hGap,hLate⟩ := he
  refine ⟨heps,pStar,hStar,f,c,d,hShape,hQuad,B,hT,hGap,?_⟩
  filter_upwards [hLate,(tendsto_add_atTop_nat 1).eventually hLate] with n hn hnext
  obtain ⟨hB,hOrd,hp,hWord,hfirst,hEx,w,hw,z,_,hd,hOpp,X,hX,hc,hz,hper,hcross⟩ := hn
  refine ⟨hB,hOrd,hp,hWord,hfirst,hEx,?_⟩
  have hk : 1<(2:ℕ)^(n+33) := one_lt_pow₀ (by decide) (by omega)
  have hb : B (n+1)<1 := hnext.1.2.trans hStar.2
  rw [←hz] at hd hOpp
  rw [show n+34=n+33+1 by omega,pow_succ] at hfirst
  have hs : Icc (B n) w⊆Icc (B n) (B (n+1)) := Icc_subset_Icc_right hw.2.le
  obtain ⟨v,hv,hvD,hatt⟩ := first_neutral_on_branch hShape hk hB.1 hw hb hfirst (hX.mono hs) hc
    (fun q hq => hper q (hs hq)) hd
  have hdF : Differentiable ℝ (fun x => v*f x) :=
    (hShape.smooth.differentiable (by simp [shapeSmoothOrder])).const_mul v
  have hder := (hdF.iterate (2^(n+33)) (X v)).hasDerivAt
  rw [hvD] at hder
  exact ⟨v,⟨hv.1,hv.2.trans hw.2⟩,X v,hper v (hs (Ioo_subset_Icc_self hv)),hder,
    w,⟨hv.2,hw.2⟩,X,hX,hc,rfl,hper,hatt,hd,hOpp,hcross⟩

#print axioms exists_physical_repelling_gaps
#print axioms exists_physical_neutral_gaps
end
end FeigenbaumTangency.LanfordFlipBox
