import Witness.LanfordTipControlTransport

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology
noncomputable section

private theorem oldTip_arguments {F : ℝ → ℝ} {L M : ℝ}
    (h : OldTipControl F L M) (hW : OldTipStepWindow F) (x : ℝ)
    (hx : x∈lanfordOldInterval) :
    F 1*x∈lanfordOldInterval ∧ F (F 1*x)∈lanfordOldInterval := by
  let a := F 1
  let I := lanfordOldInterval
  let K := Icc (0:ℝ) 1
  have ha : |a|≤1 := by rw [abs_of_neg hW.1.2]; linarith only [hW.1.1]
  have hu : |a*x|≤|a| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr hx)
  have huI : a*x∈I := abs_le.mp (hu.trans ha)
  have hAbs : |a*x|∈K := ⟨abs_nonneg _,hu.trans ha⟩
  have haAbs : |a|∈K := ⟨abs_nonneg _,ha⟩
  refine ⟨huI,?_⟩
  rw [h.eq_abs huI]
  have hMin := (hW.2.le.trans_eq (h.eq_abs (abs_le.mp ha))).trans (h.decreasing hAbs haAbs hu)
  have hMax := (h.decreasing (by norm_num [K] : (0:ℝ)∈K) hAbs (abs_nonneg _)).trans_eq h.tip
  exact ⟨(by norm_num : (-1:ℝ)≤0).trans hMin,hMax⟩

/-- A real return step preserves two-map separation in the uniform norm.
An absolute lower denominator bound and common spatial Lipschitz bound
suffice; all evaluations stay inside the actual old interval. -/
theorem OldTipControl.normalizedRealReturn_pair_bound
    {F G : ℝ → ℝ} {L M d Δ : ℝ}
    (hF : OldTipControl F L M) (hG : OldTipControl G L M)
    (hFW : OldTipStepWindow F) (hGW : OldTipStepWindow G)
    (hd : 0<d) (hFd : d≤|F 1|) (hGd : d≤|G 1|)
    (hΔ : ∀ x∈lanfordOldInterval, |G x-F x|≤Δ) :
    ∀ x∈lanfordOldInterval,
      |FeigenbaumTangency.normalizedRealReturn G x-FeigenbaumTangency.normalizedRealReturn F x|≤
        (((L^2+L+1)/d)+(1+L)/d^2)*Δ := by
  let I := lanfordOldInterval
  have h1 : (1:ℝ)∈I := by norm_num [I,lanfordOldInterval]
  have h0 : (0:ℝ)∈I := by norm_num [I,lanfordOldInterval]
  have hL := hG.lip_nonneg
  intro x hx
  let s := F 1
  let t := G 1
  let p := F (s*x)
  let q := G (t*x)
  obtain ⟨hs,hp⟩ := oldTip_arguments hF hFW x hx
  obtain ⟨ht,hq⟩ := oldTip_arguments hG hGW x hx
  have hScale : |t-s|≤Δ := hΔ 1 h1
  have hΔ₀ : 0≤Δ := (abs_nonneg _).trans hScale
  have hInput : |t*x-s*x|≤Δ := by
    rw [←sub_mul,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr hx)).trans hScale
  have hFirst : |q-p|≤(L+1)*Δ := by
    apply (abs_sub_le _ (G (s*x)) _).trans
    calc
      _ ≤ L*|t*x-s*x|+Δ := add_le_add (hG.lipschitz _ ht _ hs) (hΔ _ hs)
      _ ≤ L*Δ+Δ := add_le_add_left (mul_le_mul_of_nonneg_left hInput hL) _
      _ = _ := by ring
  have hSecond : |G q-F p|≤(L^2+L+1)*Δ := by
    apply (abs_sub_le _ (G p) _).trans
    calc
      _ ≤ L*|q-p|+Δ := add_le_add (hG.lipschitz _ hq _ hp) (hΔ _ hp)
      _ ≤ L*((L+1)*Δ)+Δ := add_le_add_left (mul_le_mul_of_nonneg_left hFirst hL) _
      _ = _ := by ring
  have hVal : |F p|≤1+L := by
    have h := hF.lipschitz p hp 0 h0
    rw [hF.tip,sub_zero] at h
    have hh := h.trans (mul_le_of_le_one_right hL (abs_le.mpr hp))
    have ht' := abs_add_le (F p-1) (1:ℝ)
    rw [sub_add_cancel,abs_one] at ht'
    linarith only [ht',hh]
  have hs₀ : s≠0 := abs_pos.mp (hd.trans_le hFd)
  have ht₀ : t≠0 := abs_pos.mp (hd.trans_le hGd)
  have hDenProd : d^2≤|t*s| := by
    rw [abs_mul,pow_two]
    exact mul_le_mul hGd hFd hd.le (abs_nonneg _)
  have hInverses : |1/t-1/s|≤Δ/d^2 := by
    rw [show 1/t-1/s=(s-t)/(t*s) by field_simp,abs_div,abs_sub_comm s t]
    exact div_le_div₀ hΔ₀ hScale (sq_pos_of_pos hd) hDenProd
  change |G q/t-F p/s|≤_
  rw [show G q/t-F p/s=(G q-F p)/t+F p*(1/t-1/s) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_mul]
  calc
    _ ≤ ((L^2+L+1)*Δ)/d+(1+L)*(Δ/d^2) := by
      apply add_le_add
      · exact div_le_div₀ (by positivity) hSecond hd hGd
      · exact mul_le_mul hVal hInverses (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- A moving limit with a nonzero limiting denominator gives a common
absolute denominator margin on a compact parameter set. -/
theorem OldParamMovingLimit.eventually_scale_margin {I : Set ℝ} {Fs : ℕ → ℝ → ℝ → ℝ}
    {Ref : ℝ → ℝ → ℝ} (h : OldParamMovingLimit I Fs Ref) (hI : IsCompact I)
    (hW : ∀ s∈I, Ref s 1≠0) :
    ∃ d>0, ∀ᶠ n in atTop, ∀ s∈I, d≤|Fs n s 1| := by
  by_contra! hBad
  have hFreq (n : ℕ) : ∃ᶠ j in atTop, ∃ s∈I, |Fs j s 1| < (1:ℝ)/(n+1) :=
    hBad _ (by positivity)
  have hFind (n : ℕ) : ∃ j≥n, ∃ s∈I, |Fs j s 1| < (1:ℝ)/(n+1) :=
    frequently_atTop.mp (hFreq n) n
  choose ns hns ss hss hAbs using hFind
  have hN : Tendsto ns atTop atTop := tendsto_atTop_mono hns tendsto_id
  obtain ⟨s,hs,ks,hks,hT⟩ := hI.tendsto_subseq hss
  have hSs : Tendsto (ss ∘ ks) atTop (𝓝[I] s) :=
    tendsto_nhdsWithin_iff.mpr ⟨hT,Eventually.of_forall (fun j => hss (ks j))⟩
  have h1 : (1:ℝ)∈Icc (-1:ℝ) 1 := by norm_num
  have hEnd := h s hs 1 h1 one_ne_zero (ns ∘ ks) (ss ∘ ks) (fun _ => 1)
    (hN.comp hks.tendsto_atTop) hSs (tendsto_const_nhdsWithin h1)
  have hDen : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hInv : Tendsto (fun n : ℕ => (1:ℝ)/(n+1)) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero.comp hDen
  have hZero : Tendsto (fun j => |Fs (ns (ks j)) (ss (ks j)) 1|) atTop (𝓝 0) :=
    squeeze_zero (fun _ => abs_nonneg _) (fun j => (hAbs (ks j)).le) (hInv.comp hks.tendsto_atTop)
  exact hW s hs (abs_eq_zero.mp (tendsto_nhds_unique hEnd.abs hZero))

/-- Separation and spatial control propagate through a fixed, compact
certified real itinerary. The bounds are uniform over all late depths. -/
theorem oldTipControl_iterate_pair_of_moving_limits
    {I : Set ℝ} {Fs : ℕ → ℝ → ℝ → ℝ} {Ref : ℕ → ℝ → ℝ → ℝ} {ρ : ℝ → ℝ}
    {k : ℕ} {L M K : ℝ} (hI : IsCompact I) (hK : 0≤K)
    (hLocal : ∀ᶠ n : ℕ in atTop, ∀ s ∈ I, OldTipControl (Fs n s) L M)
    (hPair : ∀ᶠ n : ℕ in atTop, ∀ s∈I, ∀ t∈I, ∀ x∈lanfordOldInterval,
      |Fs n t x-Fs n s x|≤K*|ρ t-ρ s|)
    (hLim : ∀ j<k, OldParamMovingLimit I (fun n s => (normalizedRealReturn^[j]) (Fs n s)) (Ref j))
    (hW : ∀ j<k, ∀ s∈I, OldTipStepWindow (Ref j s)) :
    ∃ L' M' K', 0≤K' ∧ ∀ᶠ n : ℕ in atTop,
      (∀ s∈I, OldTipControl ((normalizedRealReturn^[k]) (Fs n s)) L' M') ∧
      (∀ s∈I, ∀ t∈I, ∀ x∈lanfordOldInterval,
        |((normalizedRealReturn^[k]) (Fs n t)) x-((normalizedRealReturn^[k]) (Fs n s)) x|
          ≤K'*|ρ t-ρ s|) := by
  induction k with
  | zero =>
    refine ⟨L,M,K,hK,?_⟩
    simpa only [iterate_zero_apply] using hLocal.and hPair
  | succ k ih =>
    obtain ⟨L',M',K',hK',hCtl⟩ := ih (fun j hj => hLim j (hj.trans_le (Nat.le_succ k)))
      (fun j hj => hW j (hj.trans_le (Nat.le_succ k)))
    have hNext := hLim k (Nat.lt_succ_self _)
    have hWin := hW k (Nat.lt_succ_self _)
    obtain ⟨d,hd,hD⟩ := hNext.eventually_scale_margin hI (fun s hs => (hWin s hs).1.2.ne)
    let l := max L' 0
    let C := (l^2+l+1)/d+(1+l)/d^2
    have hl : 0≤l := le_max_right _ _
    have hC : 0≤C := by dsimp only [C]; positivity
    refine ⟨l^2,l*M',C*K',mul_nonneg hC hK',?_⟩
    filter_upwards [hCtl,hNext.eventually_tipStepWindow hI hWin,hD] with n hn hw hdn
    have h' (s : ℝ) (hs : s∈I) := (hn.1 s hs).weaken (le_max_left L' 0) le_rfl
    constructor
    · intro s hs
      rw [iterate_succ_apply']
      exact (h' s hs).normalizedRealReturn (hw s hs)
    · intro s hs t ht x hx
      rw [iterate_succ_apply',iterate_succ_apply']
      exact ((h' s hs).normalizedRealReturn_pair_bound (h' t ht) (hw s hs) (hw t ht)
        hd (hdn s hs) (hdn t ht) (hn.2 s hs t ht) x hx).trans_eq (by ring)

#print axioms OldTipControl.normalizedRealReturn_pair_bound
#print axioms OldParamMovingLimit.eventually_scale_margin
#print axioms oldTipControl_iterate_pair_of_moving_limits

end
end FeigenbaumTangency
