import Witness.LanfordActualUniformDepth32
import Witness.InvariantReturnCollar
import Mathlib.Analysis.Analytic.IsolatedZeros

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology
noncomputable section

/-- A single time interval gives analyticity of every raw critical
iterate. Forward invariance keeps all the evaluation points in the analytic chart. -/
theorem AnalyticQuadraticConjugateData.analytic_raw_critical_iterates
    {F v b : ℝ → ℝ} {Φ : ℝ → ℝ → ℝ} {a : ℝ}
    (D : AnalyticQuadraticConjugateData F v b Φ)
    (ha : 0 < a) (ha₁ : a < 1) (hFL : F (-1)= -a) (hFR : F 1= -a)
    (hMap : MapsTo F (Icc (-1:ℝ) 1) (Icc (-a) 1)) :
    ∃ δ > 0, ∀ m : ℕ,
      AnalyticOnNhd ℝ (fun t => ((oddQuadraticConjugate F v Φ t)^[m]) 0) (Metric.ball 0 δ) := by
  let G := oddQuadraticConjugate F v Φ
  obtain ⟨O,hO,hOld,hAna,_⟩ := D.open_chart
  obtain ⟨A,B,hA,hB,h0,h1,hAB⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc hO hOld
  obtain ⟨e,he,hEB⟩ := exists_Icc_collar_subset_open (by norm_num : (-1:ℝ) ≤ 1) hB h1
  let K := Icc (-1-e) (1+e)
  have hA0 : (0:ℝ) ∈ A := h0 (mem_singleton _)
  have hJoint (t x : ℝ) (ht : t ∈ A) (hx : x ∈ K) :
      AnalyticAt ℝ (fun z : ℝ×ℝ => G z.1 z.2) (t,x) := hAna (t,x) (hAB ⟨ht,hEB hx⟩)
  have hG0 : ContinuousOn (G 0) K := by
    intro x hx
    exact ((hJoint 0 x hA0 hx).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  let clip := fun x : ℝ => max (-1-e) (min (1+e) x)
  have hclip : Continuous clip := continuous_const.max (continuous_const.min continuous_id)
  have hclipK : MapsTo clip univ K := by
    intro x _
    exact ⟨le_max_left _ _,max_le (by linarith only [he]) (min_le_left _ _)⟩
  let H := G 0 ∘ clip
  have hHC : Continuous H := continuousOn_univ.mp (hG0.comp hclip.continuousOn hclipK)
  have hHE (x : ℝ) (hx : x ∈ K) : H x=G 0 x := by
    dsimp only [H,Function.comp_def,clip]
    rw [min_eq_right hx.2,max_eq_right hx.1]
  have hF (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) : H x=F x :=
    (hHE x ⟨by linarith only [hx.1,he],by linarith only [hx.2,he]⟩).trans (D.jet x hx).value
  obtain ⟨η,hη,_,hTrap⟩ := exists_invariant_old_collar ha ha₁ hHC
    ((hF (-1) (by norm_num)).trans hFL) ((hF 1 (by norm_num)).trans hFR)
    (fun x hx => by rw [hF x hx]; exact hMap hx)
  let u := min e η
  have hu : 0 < u := lt_min he hη
  let J := Icc (-1-u) (1+u)
  have hJK : J ⊆ K := fun _ hx => ⟨by linarith only [hx.1,min_le_left e η],
    by linarith only [hx.2,min_le_left e η]⟩
  have hGMap : MapsTo (G 0) J (Ioo (-1-u) (1+u)) := by
    intro x hx
    rw [←hHE x (hJK hx)]
    exact hTrap u hu (min_le_right _ _) hx
  have hStay := eventually_mapsTo_Icc_of_at_zero (fun x hx => (hJoint 0 x hA0 (hJK hx)).continuousAt) hGMap
  obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhds_iff.mp (hStay.and (hA.mem_nhds hA0))
  have hZ : (0:ℝ) ∈ J := ⟨by linarith only [hu],by linarith only [hu]⟩
  let V : Set ℝ := Metric.ball 0 δ
  have hInd (m : ℕ) :
      MapsTo (fun t => ((G t)^[m]) 0) V J ∧ AnalyticOnNhd ℝ (fun t => ((G t)^[m]) 0) V := by
    induction m with
    | zero => exact ⟨fun _ _ => hZ,fun _ _ => analyticAt_const⟩
    | succ m ih =>
      simp only [iterate_succ_apply']
      refine ⟨fun t ht => (hBall ht).1 (ih.1 ht),fun t ht => ?_⟩
      exact (hJoint t _ (hBall ht).2 (hJK (ih.1 ht))).comp
        (f:=fun s : ℝ => (s,((G s)^[m]) 0)) (x:=t) (analyticAt_id.prod (ih.2 t ht))
  exact ⟨δ,hδ,fun m => (hInd m).2⟩

/-- An analytic raw return that is nonzero at the central parameter
has isolated zeros throughout the common open time interval. -/
theorem analytic_ball_punctured_ne_zero {f : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (ha : AnalyticOnNhd ℝ f (Metric.ball 0 δ)) (h0 : f 0 ≠ 0)
    {t : ℝ} (ht : t ∈ Metric.ball 0 δ) :
    ∀ᶠ s in 𝓝[≠] t, f s ≠ 0 := by
  by_contra h
  have hF : ∃ᶠ s in 𝓝[≠] t, f s=0 :=
    (Filter.not_eventually.mp h).mono (fun _ hn => not_ne_iff.mp hn)
  have hEq := ha.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_ball (0:ℝ) δ).isPreconnected ht hF
  exact h0 (hEq (Metric.mem_ball_self hδ))

theorem finite_return_endpoint_raw_ratio {G : ℝ → ℝ → ℝ} {t : ℝ} (h0 : G t 0 ≠ 0)
    {n : ℕ} (hn : realReturnScale (G t) n ≠ 0) :
    finiteNormalizedTimeReturn G n t 1 = realReturnScale (G t) (n+1) / realReturnScale (G t) n := by
  let g := G t
  let H := normalizeCriticalValue g
  have hH0 : H 0=1 := by change g (g 0*0)/g 0=1; rw [mul_zero,div_self h0]
  have hScale (m : ℕ) : realReturnScale H m=realReturnScale g m/g 0 := by
    unfold realReturnScale
    rw [normalizeCriticalValue_iterate_eq h0,mul_zero]
  have hN : realReturnScale H n ≠ 0 := by rw [hScale]; exact div_ne_zero hn h0
  change ((normalizedRealReturn^[n]) H) 1=_
  rw [normalizedRealReturn_iterate_scale hH0 hN]
  change (H^[2^n]) (realReturnScale H n*1) / realReturnScale H n = _
  rw [mul_one,←realReturnScale_succ,hScale,hScale]
  change (realReturnScale g (n+1)/g 0)/(realReturnScale g n/g 0)=
    realReturnScale g (n+1)/realReturnScale g n
  have h0' : g 0 ≠ 0 := h0
  have hn' : realReturnScale g n ≠ 0 := hn
  field_simp [h0',hn']

theorem raw_scale_ne_zero_of_finite_prefix {G : ℝ → ℝ → ℝ} {t : ℝ}
    {n : ℕ} (hn : 0 < n) (h : ∀ k < n, finiteNormalizedTimeReturn G k t 1 ≠ 0) :
    G t 0 ≠ 0 ∧ realReturnScale (G t) n ≠ 0 := by
  have h0 : G t 0 ≠ 0 := by
    intro hz
    have hh := h 0 hn
    change G t (G t 0*1)/G t 0 ≠ 0 at hh
    exact hh (by rw [hz,div_zero])
  have hAux (k : ℕ) (hk : k ≤ n) : realReturnScale (G t) k ≠ 0 := by
    induction k with
    | zero => simpa [realReturnScale] using h0
    | succ k ih =>
      intro hz
      have hh := h k (Nat.lt_of_succ_le hk)
      rw [finite_return_endpoint_raw_ratio h0 (ih (Nat.le_of_succ_le hk)),hz,zero_div] at hh
      exact hh rfl
  exact ⟨h0,hAux n le_rfl⟩

/-- Combining the two current normalizations gives a raw iterate comparison
even when the endpoint of the displayed normalized map is zero. -/
theorem finite_return_raw_iterate_zero_iff {G : ℝ → ℝ → ℝ} {t : ℝ} (h0 : G t 0≠0)
    {n : ℕ} (hn : realReturnScale (G t) n≠0) (j : ℕ) :
    (((finiteNormalizedTimeReturn G n t)^[j]) 0=0) ↔ IsPeriodicPt (G t) (2^n*j) (0:ℝ) := by
  let F := normalizeCriticalValue (G t)
  have hF0 : F 0=1 := by change G t (G t 0*0)/G t 0=1; rw [mul_zero,div_self h0]
  have hS : realReturnScale F n=realReturnScale (G t) n/G t 0 := by
    unfold realReturnScale
    rw [normalizeCriticalValue_iterate_eq h0,mul_zero]
  have hNS : realReturnScale F n≠0 := by rw [hS]; exact div_ne_zero hn h0
  change ((((normalizedRealReturn^[n]) F)^[j]) 0=0) ↔ ((G t)^[2^n*j]) 0=0
  rw [normalizedRealReturn_raw_iterate_zero_iff hF0 hNS j]
  rw [normalizeCriticalValue_iterate_eq h0,mul_zero,div_eq_zero_iff,or_iff_left h0]

/-- A uniform endpoint window near the inherited root; the same positive
threshold works across both signs and all sufficiently large depths. -/
def SignedTrialInheritedExclusion (G : ℝ → ℝ → ℝ) (lam : ℝ) (A : ℝ → ℝ) : Prop :=
  ∃ η > 0, ∀ᶠ n : ℕ in atTop, ∀ d : ℝ, |d|=1 → ∀ s ∈ lanfordTrialBracket,
    let t := d*A s*((Real.sqrt lam)⁻¹)^n
    |finiteNormalizedTimeReturn G (n+32) t 1| < η →
    (IsPeriodicPt (G t) (2^(n+34)) (0:ℝ) ↔ IsPeriodicPt (G t) (2^(n+33)) (0:ℝ))

set_option maxHeartbeats 700000 in
theorem signed_trial_inherited_exclusion {G : ℝ → ℝ → ℝ} {lam : ℝ} {A : ℝ → ℝ} {L M : ℝ}
    (hPre : ∀ᶠ n : ℕ in atTop, ∀ d : ℝ, |d|=1 → ∀ s ∈ lanfordTrialBracket, ∀ k<n+32,
      finiteNormalizedTimeReturn G k (d*A s*((Real.sqrt lam)⁻¹)^n) 1 < 0)
    (hCtl : ∀ᶠ n : ℕ in atTop, ∀ d : ℝ, |d|=1 → ∀ s ∈ lanfordTrialBracket,
      OldTipControl (finiteNormalizedTimeReturn G (n+32) (d*A s*((Real.sqrt lam)⁻¹)^n)) L M) :
    SignedTrialInheritedExclusion G lam A := by
  have hAbs : Continuous (fun x : ℝ => |x|) := continuous_abs
  have hQ : Continuous (fun x : ℝ => M*x^2) := continuous_const.mul (continuous_id.pow 2)
  have hP : Continuous (fun x : ℝ => L*M*|x|) := hAbs.const_mul _
  have hE₁ : ∀ᶠ x : ℝ in 𝓝 0, |x|<1 :=
    (hAbs.continuousAt (x:=0)).tendsto.eventually (gt_mem_nhds (by norm_num))
  have hE₂ : ∀ᶠ x : ℝ in 𝓝 0, M*x^2<2 :=
    (hQ.continuousAt (x:=0)).tendsto.eventually (gt_mem_nhds (by simp))
  have hE₃ : ∀ᶠ x : ℝ in 𝓝 0, L*M*|x|<1 :=
    (hP.continuousAt (x:=0)).tendsto.eventually (gt_mem_nhds (by simp))
  obtain ⟨η,hη,hLocal⟩ := Metric.mem_nhds_iff.mp (hE₁.and (hE₂.and hE₃))
  refine ⟨η,hη,?_⟩
  filter_upwards [hPre,hCtl] with n hpn hcn d hd s hs
  let t := d*A s*((Real.sqrt lam)⁻¹)^n
  let F := finiteNormalizedTimeReturn G (n+32) t
  change |F 1|<η → (IsPeriodicPt (G t) (2^(n+34)) 0 ↔ IsPeriodicPt (G t) (2^(n+33)) 0)
  intro hNear
  have hF₁ : F 1 ∈ Metric.ball (0:ℝ) η := by simpa only [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] using hNear
  have ⟨h₁,h₂,h₃⟩ := hLocal hF₁
  have hR := (hcn d hd s hs).raw_four_zero_iff h₁.le h₂.le h₃
  have ⟨h0,hS⟩ := raw_scale_ne_zero_of_finite_prefix (by omega : 0<n+32)
    (fun k hk => (hpn d hd s hs k hk).ne)
  have hFour := finite_return_raw_iterate_zero_iff h0 hS 4
  have hTwo := finite_return_raw_iterate_zero_iff h0 hS 2
  have hTwoEq : (F^[2]) 0=F 1 := by
    have hTip : F 0=1 := (hcn d hd s hs).tip
    simp only [show (2:ℕ)=1+1 from rfl,iterate_succ_apply',iterate_zero_apply,hTip]
  change (F^[4]) 0=0 ↔ F 1=0 at hR
  rw [←hTwoEq] at hR
  change (F^[4]) 0=0 ↔ _ at hFour
  change (F^[2]) 0=0 ↔ _ at hTwo
  have h4 : (2:ℕ)^(n+32)*4=2^(n+34) := (pow_add (2:ℕ) (n+32) 2).symm
  have h2 : (2:ℕ)^(n+32)*2=2^(n+33) := (pow_succ (2:ℕ) (n+32)).symm
  rw [hFour,hTwo,h4,h2] at hR
  exact hR

/-- A neighborhood in the rescaled trial parameter, uniformly valid
around any prior-period zero in the certified trial bracket. -/
def SignedTrialInheritedNeighborhood (G : ℝ → ℝ → ℝ) (lam : ℝ) (A : ℝ → ℝ) : Prop :=
  ∃ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ d : ℝ, |d|=1 → ∀ u ∈ lanfordTrialBracket,
    IsPeriodicPt (G (d*A u*((Real.sqrt lam)⁻¹)^n)) (2^(n+33)) (0:ℝ) →
    ∀ s ∈ lanfordTrialBracket, |s-u|<ε →
      let t := d*A s*((Real.sqrt lam)⁻¹)^n
      (IsPeriodicPt (G t) (2^(n+34)) (0:ℝ) ↔ IsPeriodicPt (G t) (2^(n+33)) (0:ℝ))

set_option maxHeartbeats 700000 in
/-- The endpoint exclusion threshold gives a uniform trial-parameter
neighborhood by compact uniform continuity of the limiting endpoint. -/
theorem signed_trial_inherited_neighborhood {G : ℝ → ℝ → ℝ} {lam : ℝ} {A Z : ℝ → ℝ}
    (hC : ContinuousOn Z lanfordTrialBracket)
    (hEnd : ∀ e > 0, ∀ᶠ n : ℕ in atTop, ∀ d : ℝ, |d|=1 → ∀ s ∈ lanfordTrialBracket,
      |finiteNormalizedTimeReturn G (n+32) (d*A s*((Real.sqrt lam)⁻¹)^n) 1-Z s| ≤ e)
    (hPre : ∀ᶠ n : ℕ in atTop, ∀ d : ℝ, |d|=1 → ∀ s ∈ lanfordTrialBracket, ∀ k<n+32,
      finiteNormalizedTimeReturn G k (d*A s*((Real.sqrt lam)⁻¹)^n) 1 < 0)
    (hExclude : SignedTrialInheritedExclusion G lam A) :
    SignedTrialInheritedNeighborhood G lam A := by
  obtain ⟨η,hη,hEx⟩ := hExclude
  have hη4 : 0 < η/4 := by positivity
  have hI : IsCompact lanfordTrialBracket := isCompact_Icc
  obtain ⟨δ,hδ,hD⟩ := Metric.uniformContinuousOn_iff.mp (hI.uniformContinuousOn_of_continuous hC) _ hη4
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hEnd (η/4) hη4,hPre,hEx] with n hn hpn hex d hd u hu hPer s hs hClose
  let t := fun w => d*A w*((Real.sqrt lam)⁻¹)^n
  let F := fun w => finiteNormalizedTimeReturn G (n+32) (t w)
  have hPrev := hpn d hd u hu
  have ⟨h0,hS⟩ := raw_scale_ne_zero_of_finite_prefix (by omega : 0<n+32)
    (fun k hk => (hPrev k hk).ne)
  have hRaw := finite_return_raw_iterate_zero_iff h0 hS 2
  have hTwo : ((F u)^[2]) 0=F u 1 := by
    have he : F u 0=1 := by
      let H := normalizeCriticalValue (G (t u))
      have hH0 : H 0=1 := by change G (t u) (G (t u) 0*0)/G (t u) 0=1; rw [mul_zero,div_self h0]
      have hNS : realReturnScale H (n+32) ≠ 0 := by
        unfold realReturnScale
        rw [normalizeCriticalValue_iterate_eq h0,mul_zero]
        exact div_ne_zero hS h0
      change ((normalizedRealReturn^[n+32]) H) 0=1
      rw [normalizedRealReturn_iterate_scale hH0 hNS]
      change (H^[2^(n+32)]) (realReturnScale H (n+32)*0)/realReturnScale H (n+32)=1
      rw [mul_zero,show (H^[2^(n+32)]) 0=realReturnScale H (n+32) from rfl,div_self hNS]
    simp only [show (2:ℕ)=1+1 from rfl,iterate_succ_apply',iterate_zero_apply,he]
  have hTwoN : (2:ℕ)^(n+32)*2=2^(n+33) := (pow_succ (2:ℕ) (n+32)).symm
  have hU : F u 1=0 := by
    rw [←hTwo]
    have hp : IsPeriodicPt (G (t u)) (2^(n+32)*2) 0 := by rw [hTwoN]; exact hPer
    exact hRaw.mpr hp
  have hRefU : |Z u|≤η/4 := by
    have hh := hn d hd u hu
    change |F u 1-Z u|≤η/4 at hh
    rwa [hU,zero_sub,abs_neg] at hh
  have hRefD := hD s hs u hu (by simpa only [Real.dist_eq] using hClose)
  rw [Real.dist_eq] at hRefD
  have hRefS : |Z s|<η/2 := by
    have hh := abs_sub_le (Z s) (Z u) 0
    rw [sub_zero,sub_zero] at hh
    linarith only [hh,hRefD,hRefU]
  have hActualS : |F s 1|<η := by
    have hh := abs_sub_le (F s 1) (Z s) 0
    rw [sub_zero,sub_zero] at hh
    have hEval := hn d hd s hs
    change |F s 1-Z s|≤η/4 at hEval
    linarith only [hh,hEval,hRefS,hη]
  exact hex d hd s hs hActualS

/-- Opposite endpoint signs and a nonvanishing earlier normalized prefix
produce a raw center of exact dyadic period on a continuous trial arc. -/
theorem exact_center_of_signed_endpoint_bracket {G : ℝ → ℝ → ℝ} {T : ℝ → ℝ} {l u : ℝ} {n : ℕ}
    (hlu : l ≤ u) (hn : 0 < n)
    (hC : ∀ m : ℕ, ContinuousOn (fun s => ((G (T s))^[m]) 0) (Icc l u))
    (hPre : ∀ s ∈ Icc l u, ∀ k < n, finiteNormalizedTimeReturn G k (T s) 1 < 0)
    (hLow : finiteNormalizedTimeReturn G n (T l) 1 < 0)
    (hHigh : 0 < finiteNormalizedTimeReturn G n (T u) 1) :
    ∃ s ∈ Ioo l u, minimalPeriod (G (T s)) (0:ℝ)=2^(n+1) := by
  let h := fun s => finiteNormalizedTimeReturn G n (T s) 1
  have hN (s : ℝ) (hs : s ∈ Icc l u) :=
    raw_scale_ne_zero_of_finite_prefix hn (fun k hk => (hPre s hs k hk).ne)
  have hRat : EqOn h (fun s => realReturnScale (G (T s)) (n+1) /
      realReturnScale (G (T s)) n) (Icc l u) :=
    fun s hs => finite_return_endpoint_raw_ratio (hN s hs).1 (hN s hs).2
  have hc : ContinuousOn h (Icc l u) := ((hC _).div (hC _) (fun s hs => (hN s hs).2)).congr hRat
  obtain ⟨s,hs,hzero⟩ := intermediate_value_Icc hlu hc (show (0:ℝ) ∈ Icc (h l) (h u) from
    ⟨hLow.le,hHigh.le⟩)
  have hsl : l < s := lt_of_le_of_ne hs.1 (by rintro rfl; exact hLow.ne hzero)
  have hsu : s < u := lt_of_le_of_ne hs.2 (by rintro rfl; exact hHigh.ne' hzero)
  exact ⟨s,⟨hsl,hsu⟩,(exact_dyadic_center_iff_critically_normalized_endpoint (hN s hs).1 n).2
    ⟨(hN s hs).2,hzero⟩⟩

/-- On both time branches the genuine analytic family has a critical
point of least period (2^{n+33}) inside the matched bracket for
every sufficiently large depth (n). This does not select a principal
or first-new sequence of such centers. The same positive flow is retained. -/
theorem exists_lanford_actual_signed_centers_with_flow :
    ∃ (u : ℝ) (ν : ℕ → ℝ) (F : ℝ → ℝ) (a : ℝ) (ψ W U : ℝ → ℝ) (q : ℝ),
      ∃ _B : LanfordBranchSetup u ν F a ψ W U q,
      ∃ v b P : ℝ → ℝ, ∃ Φ : ℝ → ℝ → ℝ, ∃ (lam : ℝ) (A : ℝ → ℝ),
      (4669201609101:ℝ)/10^12 ≤ lam ∧ lam ≤ (4669201609105:ℝ)/10^12 ∧
      PositiveVelocityFlow (v-b) (-a) 1 P Φ ∧ ContDiff ℝ shapeSmoothOrder v ∧ IsOddField v ∧
      AnalyticQuadraticConjugateData F v b Φ ∧ ContinuousOn A lanfordTrialBracket ∧
      StrictMonoOn A lanfordTrialBracket ∧ (∀ s ∈ lanfordTrialBracket, 0 < A s) ∧
      A lanfordDepth32High*(Real.sqrt lam)⁻¹ < A lanfordDepth32Low ∧
      SignedTrialInheritedExclusion (oddQuadraticConjugate F v Φ) lam A ∧
      SignedTrialInheritedNeighborhood (oddQuadraticConjugate F v Φ) lam A ∧
      ∀ᶠ n : ℕ in atTop, ∀ d : ℝ, |d|=1 →
        ∃ s ∈ Ioo lanfordDepth32Low lanfordDepth32High,
          minimalPeriod (oddQuadraticConjugate F v Φ
            (d*A s*((Real.sqrt lam)⁻¹)^n)) (0:ℝ)=2^(n+33) := by
  obtain ⟨p,hp,hNewton,F,a,ψ,W,U,q,B,g,v,b,P,Φ,hLo,hHi,hFlow,hSmooth,hOdd,hAn,c,hc,hAc,hAm,hEnd,hPre,L,M,hCtl⟩ :=
    exists_lanford_actual_uniform_depth32_endpoint
  let A := g.trialAmplitude c
  let r := (Real.sqrt g.lam)⁻¹
  let G := oddQuadraticConjugate F v Φ
  have hPos (s : ℝ) (hs : s ∈ lanfordTrialBracket) : 0 < A s :=
    ((g.trialAmplitude_spec (Metric.ball_subset_closedBall hp) hNewton hc).2.2 s hs).1
  obtain ⟨δ,hδ,hCont⟩ := hAn.analytic_raw_critical_iterates
    B.branch.scale_pos B.branch.scale_lt_one
    (by rw [B.chart.evenF]; exact B.branch.right_endpoint) B.branch.right_endpoint B.chart.old_mapsTo
  have hRate := g.lam_lower
  have hg : 1 < g.lam := by linarith only [hRate]
  have hsqrt : 1 < Real.sqrt g.lam := by
    rw [←Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hg
  have hr0 : 0 ≤ r := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hr1 : r < 1 := (inv_lt_one₀ (zero_lt_one.trans hsqrt)).2 hsqrt
  have hPow : Tendsto (fun n : ℕ => r^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rwa [abs_of_nonneg hr0])
  have hT : Tendsto (fun n : ℕ => A lanfordDepth32High*r^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hPow.const_mul (A lanfordDepth32High)
  have horder : lanfordDepth32Low ≤ lanfordDepth32High := by norm_num [lanfordDepth32Low,lanfordDepth32High]
  have hl : lanfordDepth32Low ∈ lanfordTrialBracket := left_mem_Icc.mpr horder
  have hu : lanfordDepth32High ∈ lanfordTrialBracket := right_mem_Icc.mpr horder
  obtain ⟨_,_,_,hLow,hHigh,_,_⟩ := lanford_phase_certified_depth32_bracket (Metric.ball_subset_closedBall hp) hNewton g
  have hEx := signed_trial_inherited_exclusion hPre hCtl
  have hNb := signed_trial_inherited_neighborhood
    (lanford_phase_certified_depth32_bracket (Metric.ball_subset_closedBall hp) hNewton g).2.1 hEnd hPre hEx
  refine ⟨p 0,fun n => p (n+1),F,a,ψ,W,U,q,B,v,b,P,Φ,g.lam,A,hLo,hHi,hFlow,hSmooth,hOdd,
    hAn,hAc,hAm,hPos,g.trial_amplitude_separated (Metric.ball_subset_closedBall hp) hNewton hc,
    hEx,hNb,?_⟩
  filter_upwards [hPre,hEnd (1/10^9) (by norm_num),hT.eventually (gt_mem_nhds hδ)] with n hn hnEnd hTime d hd
  let T := fun s => d*A s*r^n
  have hMaps : MapsTo T lanfordTrialBracket (Metric.ball 0 δ) := by
    intro s hs
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    dsimp only [T]
    rw [abs_mul,abs_mul,hd,one_mul,abs_of_pos (hPos s hs),abs_of_nonneg (pow_nonneg hr0 n)]
    exact (mul_le_mul_of_nonneg_right (hAm.monotoneOn hs hu hs.2) (pow_nonneg hr0 n)).trans_lt hTime
  have hTC : ContinuousOn T lanfordTrialBracket := (hAc.const_mul d).mul_const _
  have hC (m : ℕ) : ContinuousOn (fun s => ((G (T s))^[m]) 0) lanfordTrialBracket :=
    (hCont m).continuousOn.comp hTC hMaps
  have ha := (abs_le.mp (hnEnd d hd _ hl)).2
  have hb := (abs_le.mp (hnEnd d hd _ hu)).1
  have hL : finiteNormalizedTimeReturn G (n+32) (T lanfordDepth32Low) 1 < 0 := by
    dsimp only [G,T,A,r]
    linarith only [hLow,ha]
  have hH : 0 < finiteNormalizedTimeReturn G (n+32) (T lanfordDepth32High) 1 := by
    dsimp only [G,T,A,r]
    linarith only [hHigh,hb]
  exact exact_center_of_signed_endpoint_bracket horder (by omega) hC (hn d hd) hL hH

/-- On both time branches the genuine analytic family has a critical
point of least period (2^{n+33}) inside the matched bracket for
every sufficiently large depth (n). This does not select a principal
or first-new sequence of such centers. -/
theorem exists_lanford_actual_signed_exact_centers :
    ∃ F v b : ℝ → ℝ, ∃ Φ : ℝ → ℝ → ℝ, ∃ (lam : ℝ) (A : ℝ → ℝ),
      (4669201609101:ℝ)/10^12 ≤ lam ∧ lam ≤ (4669201609105:ℝ)/10^12 ∧
      AnalyticQuadraticConjugateData F v b Φ ∧ ContinuousOn A lanfordTrialBracket ∧
      StrictMonoOn A lanfordTrialBracket ∧ (∀ s ∈ lanfordTrialBracket, 0 < A s) ∧
      ∀ᶠ n : ℕ in atTop, ∀ d : ℝ, |d|=1 →
        ∃ s ∈ Ioo lanfordDepth32Low lanfordDepth32High,
          minimalPeriod (oddQuadraticConjugate F v Φ
            (d*A s*((Real.sqrt lam)⁻¹)^n)) (0:ℝ)=2^(n+33) := by
  obtain ⟨_,_,F,_,_,_,_,_,_,v,b,_,Φ,lam,A,hLo,hHi,_,_,_,hAn,hAc,hAm,hPos,_,_,_,hCenters⟩ :=
    exists_lanford_actual_signed_centers_with_flow
  exact ⟨F,v,b,Φ,lam,A,hLo,hHi,hAn,hAc,hAm,hPos,hCenters⟩

#print axioms AnalyticQuadraticConjugateData.analytic_raw_critical_iterates
#print axioms analytic_ball_punctured_ne_zero
#print axioms finite_return_endpoint_raw_ratio
#print axioms raw_scale_ne_zero_of_finite_prefix
#print axioms finite_return_raw_iterate_zero_iff
#print axioms signed_trial_inherited_exclusion
#print axioms signed_trial_inherited_neighborhood
#print axioms exact_center_of_signed_endpoint_bracket
#print axioms exists_lanford_actual_signed_centers_with_flow
#print axioms exists_lanford_actual_signed_exact_centers

end
end FeigenbaumTangency
