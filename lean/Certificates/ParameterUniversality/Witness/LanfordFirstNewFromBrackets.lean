import Witness.LanfordActualPhysicalCenters

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology
noncomputable section

/-- An isolated starting zero and an available later zero suffice to
take the literal least new zero. The starting point itself is excluded. -/
theorem exists_first_new_zero_le_of_isolated {f : ℝ → ℝ} {prev next : ℝ}
    (hPN : prev < next) (hc : ContinuousOn f (Icc prev next)) (hNext : f next=0)
    (hIso : ∀ᶠ t in 𝓝[≠] prev, f t ≠ 0) :
    ∃ u ≤ next, IsLeast {t | prev<t ∧ f t=0} u := by
  obtain ⟨δ,hδ,hNo⟩ := Metric.mem_nhdsWithin_iff.mp hIso
  let e := min δ (next-prev)/2
  have he : 0<e := half_pos (lt_min hδ (sub_pos.mpr hPN))
  have heδ : e<δ := (half_lt_self (lt_min hδ (sub_pos.mpr hPN))).trans_le (min_le_left _ _)
  have hEN : e < next-prev := (half_lt_self (lt_min hδ (sub_pos.mpr hPN))).trans_le (min_le_right _ _)
  let l := prev+e
  have hl : prev<l := lt_add_of_pos_right _ he
  have hlu : l≤next := by dsimp only [l]; linarith only [hEN]
  let I := Icc l next
  haveI : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let fI : I → ℝ := fun t => f t
  have hfI : Continuous fI := continuousOn_iff_continuous_restrict.mp (hc.mono (Icc_subset_Icc_left hl.le))
  let Z := fI ⁻¹' ({0}:Set ℝ)
  have hZ : IsCompact Z := (isClosed_singleton.preimage hfI).isCompact
  let W := (Subtype.val : I → ℝ) '' Z
  have hW : IsCompact W := hZ.image continuous_subtype_val
  have hWiff {t : ℝ} : t ∈ W ↔ t ∈ I ∧ f t=0 := by
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x.property,hx⟩
    · rintro ⟨hx,hf⟩
      exact ⟨⟨t,hx⟩,hf,rfl⟩
  obtain ⟨u,hu,hLeast⟩ := hW.exists_isLeast ⟨next,hWiff.2 ⟨right_mem_Icc.mpr hlu,hNext⟩⟩
  have hU := hWiff.1 hu
  refine ⟨u,hU.1.2,⟨⟨hl.trans_le hU.1.1,hU.2⟩,?_⟩⟩
  intro t ht
  by_cases htu : next < t
  · exact hU.1.2.trans htu.le
  have htl : l ≤ t := by
    by_contra! ht'
    have hball : t ∈ Metric.ball prev δ := by
      rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr ht.1)]
      dsimp only [l] at ht'
      linarith only [heδ,ht']
    exact (hNo ⟨hball,ht.1.ne'⟩) ht.2
  exact hLeast (hWiff.2 ⟨⟨htl,le_of_not_gt htu⟩,ht.2⟩)

/-- A nontrivial analytic raw-return function has no accumulating zeros
inside the connected time window, even when its nonzero sample is away
from the base point. -/
theorem analytic_ball_punctured_ne_zero_of_sample {f : ℝ → ℝ} {δ : ℝ}
    (ha : AnalyticOnNhd ℝ f (Metric.ball 0 δ))
    (hNZ : ∃ s ∈ Metric.ball (0:ℝ) δ, f s ≠ 0)
    {t : ℝ} (ht : t ∈ Metric.ball 0 δ) :
    ∀ᶠ s in 𝓝[≠] t, f s ≠ 0 := by
  by_contra h
  have hF : ∃ᶠ s in 𝓝[≠] t, f s=0 :=
    (Filter.not_eventually.mp h).mono (fun _ hn => not_ne_iff.mp hn)
  have hEq := ha.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_ball (0:ℝ) δ).isPreconnected ht hF
  obtain ⟨s,hs,hn⟩ := hNZ
  exact hn (hEq hs)

/-- Ordered candidate zeros bound a sequence chosen by the literal
first-new rule. They need not themselves be those least new zeros. -/
theorem exists_first_new_zeros_from_ordered_candidates {R : ℕ → ℝ → ℝ} {δ : ℝ}
    (hAna : ∀ n, AnalyticOnNhd ℝ (R n) (Metric.ball 0 δ))
    (hNZ : ∀ n, ∃ s ∈ Metric.ball (0:ℝ) δ, R n s ≠ 0)
    {T : ℕ → ℝ} (hOrd : StrictMono T) (hLoc : ∀ n, T n ∈ Metric.ball 0 δ)
    (hZero : ∀ n, R n (T n)=0) :
    ∃ t : ℕ → ℝ, t 0=T 0 ∧ StrictMono t ∧ (∀ n, t n ∈ Icc (T 0) (T n)) ∧
      (∀ n, R n (t n)=0) ∧
      ∀ n, IsLeast {u | t n<u ∧ R (n+1) u=0} (t (n+1)) := by
  have hI (n : ℕ) : Icc (T 0) (T n) ⊆ Metric.ball 0 δ :=
    (convex_ball (0:ℝ) δ).ordConnected.out (hLoc 0) (hLoc n)
  let S := fun n : ℕ => Icc (T 0) (T n)
  have hStep (n : ℕ) (s : S n) :
      ∃ u : S (n+1), IsLeast {x | (s:ℝ)<x ∧ R (n+1) x=0} (u:ℝ) := by
    have hs := s.property
    have hNext : (s:ℝ) < T (n+1) := hs.2.trans_lt (hOrd (Nat.lt_succ_self n))
    obtain ⟨u,hu,hleast⟩ := exists_first_new_zero_le_of_isolated hNext
      ((hAna _).continuousOn.mono ((Icc_subset_Icc_left hs.1).trans (hI _))) (hZero _)
      (analytic_ball_punctured_ne_zero_of_sample (hAna _) (hNZ _) (hI n hs))
    exact ⟨⟨u,⟨hs.1.trans hleast.1.1.le,hu⟩⟩,hleast⟩
  let step := fun n s => (hStep n s).choose
  let seq : (n : ℕ) → S n := fun n => Nat.rec ⟨T 0,⟨le_rfl,le_rfl⟩⟩ step n
  let t := fun n => (seq n).val
  have hLeast (n : ℕ) : IsLeast {u | t n<u ∧ R (n+1) u=0} (t (n+1)) :=
    (hStep n (seq n)).choose_spec
  refine ⟨t,rfl,strictMono_nat_of_lt_succ (fun n => (hLeast n).1.1),
    fun n => (seq n).property,?_ ,hLeast⟩
  intro n
  cases n with
  | zero => exact hZero 0
  | succ n => exact (hLeast n).1.2

/-- Local time and physical multipliers preserve the literal least-root
rule, since any intervening multiplier has a unique intervening time. -/
theorem first_new_at_physical_of_time {G : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    {critical pStar eps δ t u : ℝ} {m : ℕ}
    (hp : 0 < pStar) (he : 0 < eps)
    (ht : t ∈ Metric.ball 0 δ) (hu : u ∈ Metric.ball 0 δ)
    (hBridge : ∀ w ∈ Metric.ball 0 δ,
      IsPeriodicPt (G w) m 0 ↔
        IsPeriodicPt (fun x => physicalParameter pStar eps w*f x) m critical)
    (hLeast : IsLeast {w | t<w ∧ ((G w)^[m]) 0=0} u) :
    firstNewAfter (fun p x => p*f x) critical m
      (physicalParameter pStar eps t) (physicalParameter pStar eps u) := by
  let p := physicalParameter pStar eps
  have hOrder : StrictMono p := physicalParameter_strictMono hp he
  refine ⟨⟨hOrder hLeast.1.1,(hBridge u hu).1 hLeast.1.2⟩,?_⟩
  intro x hx
  by_contra! hx'
  have hxPos : 0 < x := (mul_pos hp (Real.exp_pos (t/eps))).trans hx.1
  let w := eps*Real.log (x/pStar)
  have hEq : p w=x := multiplier_inverts_log_time hp he.ne' hxPos
  have htw : t<w := hOrder.lt_iff_lt.mp (hx.1.trans_eq hEq.symm)
  have hwu : w<u := hOrder.lt_iff_lt.mp (hEq.trans_lt hx')
  have hLoc : w ∈ Metric.ball 0 δ :=
    (convex_ball (0:ℝ) δ).ordConnected.out ht hu ⟨htw.le,hwu.le⟩
  have hPhy : IsPeriodicPt (fun y => p w*f y) m critical := by
    rw [hEq]
    exact hx.2
  have hRaw : IsPeriodicPt (G w) m 0 := (hBridge w hLoc).2 hPhy
  exact (not_le_of_gt hwu) (hLeast.2 ⟨htw,hRaw⟩)

/-- The literal first-new raw-root sequence exists from one exact dyadic
seed in the physical shape. Each selected root is bounded above by a
verified exact-period candidate. This gives no lower bound relative to
that candidate and does not identify the selected sequence's limit. -/
theorem exists_lanford_physical_first_new_sequence :
    ∃ lam : ℝ, (4669201609101:ℝ)/10^12 ≤ lam ∧ lam ≤ (4669201609105:ℝ)/10^12 ∧
      ∀ᶠ eps in 𝓝[>] (0:ℝ), 0 < eps ∧
        ∃ pStar ∈ Ioo (0:ℝ) 1, ∃ (f : ℝ → ℝ) (critical cutoff : ℝ),
          AppendixAShape f critical cutoff ∧ ∃ (N : ℕ) (B C : ℕ → ℝ),
            B 0=C 0 ∧ StrictMono B ∧ StrictMono C ∧ Tendsto C atTop (𝓝 pStar) ∧
            (∀ n, B n ∈ Ioo 0 pStar ∧ B n ≤ C n ∧
              minimalPeriod (fun x => C n*f x) critical=2^(N+n+33)) ∧
            ∀ n, firstNewAfter (fun p x => p*f x) critical (2^(N+(n+1)+33)) (B n) (B (n+1)) := by
  obtain ⟨F,v,Φ,lam,A,hLo,hHi,_,hAm,hApos,hSep,⟨δ₀,hδ₀,hAna⟩,hExist⟩ :=
    exists_lanford_actual_appendixA_centers
  let G := oddQuadraticConjugate F v Φ
  let r := (Real.sqrt lam)⁻¹
  have hlam : 1 < lam := (by norm_num : (1:ℝ)<4669201609101/10^12).trans_le hLo
  have hsqrt : 1 < Real.sqrt lam := by rw [←Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hlam
  have hr : 0 < r := inv_pos.mpr (zero_lt_one.trans hsqrt)
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ hsqrt
  have hord : lanfordDepth32Low ≤ lanfordDepth32High := by norm_num [lanfordDepth32Low,lanfordDepth32High]
  have hL : lanfordDepth32Low ∈ lanfordTrialBracket := left_mem_Icc.mpr hord
  have hH : lanfordDepth32High ∈ lanfordTrialBracket := right_mem_Icc.mpr hord
  have hPow : Tendsto (fun n : ℕ => r^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rwa [abs_of_nonneg hr.le])
  have hTail : Tendsto (fun n : ℕ => A lanfordDepth32High*r^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hPow.const_mul (A lanfordDepth32High)
  refine ⟨lam,hLo,hHi,?_⟩
  filter_upwards [hExist,self_mem_nhdsWithin] with eps hPhysical he
  have heps : 0 < eps := he
  obtain ⟨pStar,hp,f,critical,cutoff,hShape,hBridge,_,_,hRoots⟩ := hPhysical
  obtain ⟨δ₁,hδ₁,hBridge₁⟩ := Metric.mem_nhds_iff.mp hBridge
  let δ := min δ₀ δ₁
  have hδ : 0 < δ := lt_min hδ₀ hδ₁
  have hSub₀ : Metric.ball (0:ℝ) δ ⊆ Metric.ball 0 δ₀ := Metric.ball_subset_ball (min_le_left _ _)
  have hSub₁ : Metric.ball (0:ℝ) δ ⊆ Metric.ball 0 δ₁ := Metric.ball_subset_ball (min_le_right _ _)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hRoots.and (hTail.eventually (gt_mem_nhds hδ)))
  have hChoose (n : ℕ) := (hN (N+n) (Nat.le_add_right N n)).1 (-1) (by norm_num)
  choose s hs _ hPer using hChoose
  let T := fun n => -A (s n)*r^(N+n)
  let p := physicalParameter pStar eps
  let C := fun n => p (T n)
  let m := fun n : ℕ => (2:ℕ)^(N+n+33)
  let R := fun n t => ((G t)^[m n]) 0
  have hCper (n : ℕ) : minimalPeriod (fun x => C n*f x) critical=m n := by
    simpa only [C,T,p,r,m,neg_one_mul] using hPer n
  have hBr (n : ℕ) : s n ∈ lanfordTrialBracket := Ioo_subset_Icc_self (hs n)
  have hAL (n : ℕ) : A lanfordDepth32Low ≤ A (s n) := hAm.monotoneOn hL (hBr n) (hs n).1.le
  have hAH (n : ℕ) : A (s n) ≤ A lanfordDepth32High := hAm.monotoneOn (hBr n) hH (hs n).2.le
  have hTneg (n : ℕ) : T n < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos (hApos _ (hBr n))) (pow_pos hr _)
  have hTloc (n : ℕ) : T n ∈ Metric.ball 0 δ := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_neg (hTneg n)]
    change -( - A (s n)*r^(N+n)) < _
    rw [neg_mul,neg_neg]
    exact (mul_le_mul_of_nonneg_right (hAH n) (pow_nonneg hr.le _)).trans_lt
      (hN (N+n) (Nat.le_add_right N n)).2
  have hTord : StrictMono T := by
    apply strictMono_nat_of_lt_succ
    intro n
    have h : A (s (n+1))*r^(N+(n+1)) < A (s n)*r^(N+n) := calc
      _ ≤ A lanfordDepth32High*r^(N+(n+1)) := mul_le_mul_of_nonneg_right (hAH (n+1)) (pow_nonneg hr.le _)
      _ = (A lanfordDepth32High*r)*r^(N+n) := by rw [show N+(n+1)=N+n+1 by omega,pow_succ']; ring
      _ < A lanfordDepth32Low*r^(N+n) := mul_lt_mul_of_pos_right hSep (pow_pos hr _)
      _ ≤ _ := mul_le_mul_of_nonneg_right (hAL n) (pow_nonneg hr.le _)
    simpa only [T,neg_mul] using neg_lt_neg h
  have hT0 : Tendsto T atTop (𝓝 0) := by
    have hU := hTail.comp (show Tendsto (fun n : ℕ => N+n) atTop atTop by
      simpa only [Nat.add_comm] using tendsto_add_atTop_nat N)
    have hV : Tendsto (fun n => -T n) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hU
      (fun n => neg_nonneg.mpr (hTneg n).le) (fun n => by
        dsimp only [T]
        rw [neg_mul,neg_neg]
        exact mul_le_mul_of_nonneg_right (hAH _) (pow_nonneg hr.le _))
    simpa only [neg_zero,neg_neg] using hV.neg
  have hCover (t : ℝ) (ht : t ∈ Metric.ball 0 δ) (j : ℕ) :
      IsPeriodicPt (G t) j 0 ↔ IsPeriodicPt (fun x => p t*f x) j critical := hBridge₁ (hSub₁ ht) j
  have hTper (n : ℕ) : minimalPeriod (G (T n)) (0:ℝ)=m n :=
    (minimalPeriod_eq_minimalPeriod_iff.mpr (hCover (T n) (hTloc n))).trans (hCper n)
  have hZero (n : ℕ) : R n (T n)=0 := by
    change IsPeriodicPt (G (T n)) (m n) (0:ℝ)
    rw [←hTper n]
    exact isPeriodicPt_minimalPeriod _ _
  have hNZ (n : ℕ) : ∃ u ∈ Metric.ball (0:ℝ) δ, R n u ≠ 0 := by
    refine ⟨T (n+1),hTloc (n+1),fun h => ?_⟩
    have hP : IsPeriodicPt (G (T (n+1))) (m n) (0:ℝ) := h
    have hMin := hP.minimalPeriod_le (by dsimp only [m]; positivity)
    rw [hTper (n+1)] at hMin
    exact (not_le_of_gt (pow_lt_pow_right₀ (by decide : (1:ℕ)<2) (by omega :
      N+n+33 < N+(n+1)+33))) hMin
  obtain ⟨t,hseed,htOrd,htB,_,htLeast⟩ :=
    exists_first_new_zeros_from_ordered_candidates (fun n => (hAna (m n)).mono hSub₀)
      hNZ hTord hTloc hZero
  have htLoc (n : ℕ) : t n ∈ Metric.ball 0 δ :=
    (convex_ball (0:ℝ) δ).ordConnected.out (hTloc 0) (hTloc n) (htB n)
  let B := fun n => p (t n)
  have hOrd : StrictMono p := physicalParameter_strictMono hp.1 heps
  have h0 : p 0=pStar := by simp [p,physicalParameter]
  have hC0 : Tendsto C atTop (𝓝 pStar) := by
    rw [←h0]
    exact (physicalParameter_hasDerivAt pStar eps).continuousAt.tendsto.comp hT0
  refine ⟨heps,pStar,hp,f,critical,cutoff,hShape,N,B,C,congrArg p hseed,hOrd.comp htOrd,hOrd.comp hTord,hC0,?_,?_⟩
  · intro n
    refine ⟨⟨mul_pos hp.1 (Real.exp_pos _),?_⟩,hOrd.monotone (htB n).2,hCper n⟩
    exact (hOrd ((htB n).2.trans_lt (hTneg n))).trans_eq h0
  · intro n
    exact first_new_at_physical_of_time hp.1 heps (htLoc n) (htLoc (n+1))
      (fun u hu => hCover u hu (m (n+1))) (htLeast n)

#print axioms exists_first_new_zero_le_of_isolated
#print axioms analytic_ball_punctured_ne_zero_of_sample
#print axioms exists_first_new_zeros_from_ordered_candidates
#print axioms first_new_at_physical_of_time
#print axioms exists_lanford_physical_first_new_sequence

end
end FeigenbaumTangency
