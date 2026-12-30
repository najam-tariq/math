import NT.Analysis.CrackSupport.SliceRefitProfile

open Set Filter MeasureTheory
open scoped Interval Topology BigOperators

namespace MumfordShah
noncomputable section

theorem refit_subinterval_integrable {D : ℝ → ℝ} {a b s t : ℝ} (hab : a≤b)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hI : IntervalIntegrable D volume a b) :
    IntervalIntegrable D volume s t := by
  have h := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hI
  exact (h.mono_set (uIcc_subset_Icc hs ht)).intervalIntegrable

theorem fin_integral_adjacent {D : ℝ → ℝ} {n : ℕ} (c : Fin (n+1) → ℝ)
    (hI : ∀ i : Fin n, IntervalIntegrable D volume (c i.castSucc) (c i.succ)) :
    (∑ i : Fin n, ∫ x in c i.castSucc..c i.succ, D x) = ∫ x in c 0..c (Fin.last n), D x := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty,Finset.sum_empty,Fin.last_zero,intervalIntegral.integral_same]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have h' (i : Fin n) :
        IntervalIntegrable D volume (c i.castSucc.castSucc) (c i.succ.castSucc) := by
      rw [← Fin.succ_castSucc]
      exact hI i.castSucc
    have h := ih (fun i => c i.castSucc) h'
    simp only [Fin.castSucc_zero,← Fin.succ_castSucc] at h
    rw [h,Fin.succ_last]
    have hchain : ∀ i : Fin (n+1), IntervalIntegrable D volume (c 0) (c i.castSucc) := by
      intro i
      induction i using Fin.induction with
      | zero => simp
      | succ i hi =>
        rw [← Fin.succ_castSucc]
        exact hi.trans (hI i.castSucc)
    exact intervalIntegral.integral_add_adjacent_intervals (hchain (Fin.last n)) (by
      rw [← Fin.succ_last]; exact hI (Fin.last n))

theorem intervalIntegral_congr_open_real {D E : ℝ → ℝ} {a b : ℝ} (hab : a≤b)
    (he : EqOn D E (Ioo a b)) :
    (∫ t in a..b, D t) = ∫ t in a..b, E t := by
  rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hab,
    ← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ)) (a := a) (b := b))]
  exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono he)

theorem intervalIntegrable_congr_open_real {D E : ℝ → ℝ} {a b : ℝ} (hab : a≤b)
    (he : EqOn D E (Ioo a b)) (hI : IntervalIntegrable D volume a b) :
    IntervalIntegrable E volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab] at hI ⊢
  exact hI.congr ((ae_restrict_mem measurableSet_Ioo).mono he)

theorem intervalIntegrable_fin_adjacent {D : ℝ → ℝ} {n : ℕ} (c : Fin (n+1) → ℝ)
    (hI : ∀ i : Fin n, IntervalIntegrable D volume (c i.castSucc) (c i.succ)) (i : Fin (n+1)) :
    IntervalIntegrable D volume (c 0) (c i) := by
  induction i using Fin.induction with
  | zero => simp
  | succ i hi => exact hi.trans (hI i)

/-- Twist matching concerns the two traces of the actual fit, not the
unconstrained point values it was assigned on a cut or seam. -/
def FitHasTestTwist (j : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ l r : ℝ, r-l=testTwist j ∧
    Tendsto f (𝓝[Ioo (testLeft j) (testRight j)] (testLeft j)) (𝓝 l) ∧
    Tendsto f (𝓝[Ioo (testLeft j) (testRight j)] (testRight j)) (𝓝 r)

theorem open_left_trace_eq {a s b : ℝ} (has : a<s) (hsb : s≤b) (f : ℝ → ℝ)
    {l l' : ℝ} (hl : Tendsto f (𝓝[Ioo a b] a) (𝓝 l))
    (hl' : Tendsto f (𝓝[Ioo a s] a) (𝓝 l')) : l=l' := by
  haveI : NeBot (𝓝[Ioo a s] a) := mem_closure_iff_nhdsWithin_neBot.mp
    (by rw [closure_Ioo has.ne]; exact ⟨le_rfl,has.le⟩)
  exact tendsto_nhds_unique (hl.mono_left (nhdsWithin_mono _ (Ioo_subset_Ioo_right hsb))) hl'

theorem open_right_trace_eq {a s b : ℝ} (hsb : s<b) (has : a ≤ s) (f : ℝ → ℝ)
    {r r' : ℝ} (hr : Tendsto f (𝓝[Ioo a b] b) (𝓝 r))
    (hr' : Tendsto f (𝓝[Ioo s b] b) (𝓝 r')) : r=r' := by
  haveI : NeBot (𝓝[Ioo s b] b) := mem_closure_iff_nhdsWithin_neBot.mp
    (by rw [closure_Ioo hsb.ne]; exact ⟨hsb.le,le_rfl⟩)
  exact tendsto_nhds_unique (hr.mono_left (nhdsWithin_mono _ (Ioo_subset_Ioo_left has))) hr'

/-- A Neumann refit on the genuine wrap interval compares against the two
pieces on either side of the seam. The real value shift is applied before
the boundary terms cancel. -/
theorem wrap_refit_value_excess {μ a b : ℝ} (hμ : 0<μ) (j : ℕ)
    (ha : testLeft j < a) (hb : b < testRight j)
    (v : SegmentFit b (testRight j)) (w : SegmentFit (testLeft j) a)
    (hTw : v.f (testRight j) - w.f (testLeft j) = testTwist j) :
    μ^2 * ((∫ x in b..testRight j, (v.f x-(wrapRefit μ j b a).f x)^2) +
      ∫ x in testLeft j..a, (w.f x-((wrapRefit μ j b a).f (x+testPeriod j)-testTwist j))^2) ≤
        v.bulk μ baseDatum + w.bulk μ baseDatum -
          refitIntervalCost μ (liftedTrial j) (b,a+testPeriod j) := by
  let T := testPeriod j
  let A := testLeft j
  let B := testRight j
  let G := liftedTrial j
  have hAB : A+T=B := test_left_add_period j
  have hBA : B < a+T := by linarith only [hAB,ha]
  have hba : b < a+T := hb.trans hBA
  let w' := w.shift T (testTwist j)
  let w'' : SegmentFit B (a+T) := w'.reindex hAB rfl
  have hdef {l r l' r' : ℝ} (z : SegmentFit l r) (hl : l=l') (hr : r=r') :
      (z.reindex hl hr).f = z.f := by
    subst l'
    subst r'
    rfl
  have hwB : w''.f B = w.f A + testTwist j := by
    change (w'.reindex hAB rfl).f B = _
    rw [hdef]
    change w.f (B-T)+testTwist j = _
    have hsub : B-T=A := by linarith only [hAB]
    rw [hsub]
  have hmatch : v.f B = w''.f B := by rw [hwB]; linarith only [hTw]
  have hv' : v.bulk μ G.f = v.bulk μ baseDatum := by
    unfold SegmentFit.bulk
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hb.le]
    intro t ht
    have h : G.f t = baseDatum t := if_pos ht.2
    change (v.d t)^2+μ^2*(v.f t-G.f t)^2 = _
    rw [h]
  have hw' : w''.bulk μ G.f = w.bulk μ baseDatum := by
    rw [SegmentFit.reindex_bulk]
    apply w.shift_bulk ha.le
    intro x hx
    change liftedBaseDatum j (x+T) = baseDatum x + testTwist j
    by_cases he : x=A
    · rw [he,hAB]
      change liftedBaseDatum j (testRight j) = _
      rw [liftedBaseDatum,if_pos le_rfl]
      unfold A testTwist
      ring
    · have hlt : B < x+T := by
        have hax : A<x := lt_of_le_of_ne hx.1 (Ne.symm he)
        linarith only [hax,hAB]
      unfold liftedBaseDatum
      rw [if_neg (not_le_of_gt hlt),add_sub_cancel_right]
  rw [show refitIntervalCost μ G (b,a+T) = bulk μ b (a+T) G.f (neumannRefit μ b (a+T) G.f G.continuous)
    from if_pos hba,← hv',← hw']
  let u := wrapRefit μ j b a
  have hShift : (∫ x in B..a+T, (w''.f x-u.f x)^2) =
      ∫ x in A..a, (w.f x-(u.f (x+T)-testTwist j))^2 := by
    have h0 := congrArg (fun l : ℝ => ∫ x in l..a+T, (w''.f x-u.f x)^2) hAB.symm
    dsimp only at h0
    rw [h0,← intervalIntegral.integral_comp_add_right _ T]
    apply intervalIntegral.integral_congr
    intro x _
    change ((w'.reindex hAB rfl).f (x+T)-u.f (x+T))^2 = _
    rw [hdef]
    change (w.f (x+T-T)+testTwist j-u.f (x+T))^2 = _
    rw [add_sub_cancel_right]
    ring
  have h₁ := v.value_error_le_excess (μ := μ) hb.le u
  have h₂ := w''.value_error_le_excess (μ := μ) hBA.le u
  rw [hShift] at h₂
  have hE := neumannRefit_joined_excess hμ hb.le hBA.le hba G.continuous v w'' hmatch
  change _ - bulk μ b (a+T) G.f u =
    (∫ x in b..B, v.excessDensity μ u x) + ∫ x in B..a+T, w''.excessDensity μ u x at hE
  change μ^2 * ((∫ x in b..B, (v.f x-u.f x)^2) +
    ∫ x in A..a, (w.f x-(u.f (x+T)-testTwist j))^2) ≤ _ - bulk μ b (a+T) G.f u
  rw [mul_add,hE]
  exact add_le_add h₁ h₂

theorem wrap_refit_le {μ a b : ℝ} (hμ : 0<μ) (j : ℕ)
    (ha : testLeft j < a) (hb : b < testRight j)
    (v : SegmentFit b (testRight j)) (w : SegmentFit (testLeft j) a)
    (hTw : v.f (testRight j) - w.f (testLeft j) = testTwist j) :
    refitIntervalCost μ (liftedTrial j) (b,a+testPeriod j) ≤
      v.bulk μ baseDatum + w.bulk μ baseDatum := by
  have h := wrap_refit_value_excess hμ j ha hb v w hTw
  have hn : 0 ≤ μ^2 * ((∫ x in b..testRight j, (v.f x-(wrapRefit μ j b a).f x)^2) +
      ∫ x in testLeft j..a, (w.f x-((wrapRefit μ j b a).f (x+testPeriod j)-testTwist j))^2) :=
    mul_nonneg (sq_nonneg μ)
      (add_nonneg (intervalIntegral.integral_nonneg_of_forall hb.le fun _ => sq_nonneg _)
        (intervalIntegral.integral_nonneg_of_forall ha.le fun _ => sq_nonneg _))
  exact sub_nonneg.mp (hn.trans h)

/-- Compare a nonempty physical cut list with its refitted wrapped cost.
For each actual intact component, the weak fit is reconstructed from the
given derivative and its finite energy, with no extra regularity at a cut. -/
theorem refit_partition_value_excess {μ : ℝ} (hμ : 0<μ) (j n : ℕ) (c : Fin (n+1) → ℝ)
    (hc : StrictMono c) (hin : ∀ i, c i ∈ Ioo (testLeft j) (testRight j))
    (f d D : ℝ → ℝ) (hD : IntervalIntegrable D volume (testLeft j) (testRight j))
    (hd : IntervalIntegrable d volume (testLeft j) (testRight j))
    (hdd : IntervalIntegrable (fun x => (d x)^2) volume (testLeft j) (testRight j))
    (hf : ∀ x ∈ Ioo (testLeft j) (testRight j) \ range c, HasDerivAt f (d x) x)
    (hval : ∀ x ∈ Ioo (testLeft j) (testRight j) \ range c, D x = (d x)^2+μ^2*(f x-baseDatum x)^2)
    (htw : FitHasTestTwist j f) :
    let E := fun x => (f x-cutRefitValue μ j n c x)^2
    IntervalIntegrable E volume (testLeft j) (testRight j) ∧
      orderedStripCost μ j n c + μ^2*(∫ t in testLeft j..testRight j, E t) ≤
        (∫ t in testLeft j..testRight j, D t) + (2/μ)*(n+1) := by
  let a := testLeft j
  let b := testRight j
  let i₀ : Fin (n+1) := 0
  let i₁ := Fin.last n
  let E (x : ℝ) := (f x-cutRefitValue μ j n c x)^2
  let u := wrapRefit μ j (c i₁) (c i₀)
  change IntervalIntegrable E volume a b ∧ _
  have hab : a<b := test_left_lt_right j
  have open_fit (s t : ℝ) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s<t)
      (hnot : Ioo s t ⊆ Ioo a b \ range c) :
      ∃ v : SegmentFit s t, EqOn v.f f (Ioo s t) ∧
        v.bulk μ baseDatum = (∫ x in s..t, D x) ∧
        Tendsto f (𝓝[Ioo s t] s) (𝓝 (v.f s)) ∧ Tendsto f (𝓝[Ioo s t] t) (𝓝 (v.f t)) := by
    obtain ⟨v,hv,hder,hvl,hvr⟩ := SegmentFit.of_open hst (fun x hx => hf x (hnot hx))
      (refit_subinterval_integrable hab.le hs ht hd) (refit_subinterval_integrable hab.le hs ht hdd)
    refine ⟨v,hv,?_ ,hvl,hvr⟩
    apply intervalIntegral_congr_open_real hst.le
    intro x hx
    change (v.d x)^2+μ^2*(v.f x-baseDatum x)^2 = D x
    rw [hv hx,hder,hval x (hnot hx)]
  have hpre : Ioo a (c i₀) ⊆ Ioo a b \ range c := by
    intro x hx
    refine ⟨⟨hx.1,hx.2.trans (hin i₀).2⟩,?_⟩
    rintro ⟨i,rfl⟩
    exact (not_lt_of_ge (hc.monotone (Fin.zero_le i))) hx.2
  have hpost : Ioo (c i₁) b ⊆ Ioo a b \ range c := by
    intro x hx
    refine ⟨⟨(hin i₁).1.trans hx.1,hx.2⟩,?_⟩
    rintro ⟨i,rfl⟩
    exact (not_lt_of_ge (hc.monotone (Fin.le_last i))) hx.1
  obtain ⟨w,hwe,hw,hwl,_⟩ := open_fit a (c i₀) ⟨le_rfl,hab.le⟩ (Ioo_subset_Icc_self (hin i₀)) (hin i₀).1 hpre
  obtain ⟨v,hve,hv,_,hvr⟩ := open_fit (c i₁) b (Ioo_subset_Icc_self (hin i₁)) ⟨hab.le,le_rfl⟩ (hin i₁).2 hpost
  obtain ⟨l,r,hΔ,hl,hr⟩ := htw
  have hTw : v.f b - w.f a = testTwist j := by
    rw [← open_left_trace_eq (hin i₀).1 (hin i₀).2.le f hl hwl,
      ← open_right_trace_eq (hin i₁).2 (hin i₁).1.le f hr hvr]
    exact hΔ
  have hL : EqOn (fun x => (w.f x-(u.f (x+testPeriod j)-testTwist j))^2) E (Ioo a (c i₀)) := by
    intro x hx
    change (w.f x-(u.f (x+testPeriod j)-testTwist j))^2 = (f x-cutRefitValue μ j n c x)^2
    rw [hwe hx,cutRefitValue_left μ j n c hx.2]
  have hR : EqOn (fun x => (v.f x-u.f x)^2) E (Ioo (c i₁) b) := by
    intro x hx
    change (v.f x-u.f x)^2 = (f x-cutRefitValue μ j n c x)^2
    rw [hve hx,cutRefitValue_right μ j n c hc.monotone hx.1]
  have hIL := intervalIntegrable_congr_open_real (hin i₀).1.le hL
    (w.value_error_integrable (hin i₀).1.le
      ((u.continuous.comp (continuous_id.add continuous_const)).sub continuous_const))
  have hIR := intervalIntegrable_congr_open_real (hin i₁).2.le hR
    (v.value_error_integrable (hin i₁).2.le u.continuous)
  have hwrap := wrap_refit_value_excess hμ j (hin i₀).1 (hin i₁).2 v w hTw
  change μ^2 * ((∫ x in c i₁..b, (v.f x-u.f x)^2) +
    ∫ x in a..c i₀, (w.f x-(u.f (x+testPeriod j)-testTwist j))^2) ≤ _ at hwrap
  rw [intervalIntegral_congr_open_real (hin i₀).1.le hL,
    intervalIntegral_congr_open_real (hin i₁).2.le hR,hv,hw] at hwrap
  have hmiddle (i : Fin n) :
      IntervalIntegrable E volume (c i.castSucc) (c i.succ) ∧
      refitIntervalCost μ (liftedTrial j) (c i.castSucc,c i.succ) +
        μ^2*(∫ x in c i.castSucc..c i.succ, E x) ≤ ∫ x in c i.castSucc..c i.succ, D x := by
    have hlt := hc (Fin.castSucc_lt_succ (i := i))
    have hnot : Ioo (c i.castSucc) (c i.succ) ⊆ Ioo a b \ range c := by
      intro x hx
      refine ⟨⟨(hin _).1.trans hx.1,hx.2.trans (hin _).2⟩,?_⟩
      rintro ⟨k,rfl⟩
      have h₁ := (hc.lt_iff_lt).mp hx.1
      have h₂ := (hc.lt_iff_lt).mp hx.2
      simp only [Fin.lt_def,Fin.val_succ,Fin.val_castSucc] at h₁ h₂
      omega
    obtain ⟨z,hze,hz,_,_⟩ := open_fit _ _ (Ioo_subset_Icc_self (hin _)) (Ioo_subset_Icc_self (hin _)) hlt hnot
    have hz' : z.bulk μ (liftedTrial j).f = z.bulk μ baseDatum := by
      unfold SegmentFit.bulk
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hlt.le]
      intro t ht
      have he : (liftedTrial j).f t = baseDatum t := if_pos (ht.2.trans (hin i.succ).2.le)
      change (z.d t)^2+μ^2*(z.f t-(liftedTrial j).f t)^2 = _
      rw [he]
    let ui := middleRefit μ j (c i.castSucc) (c i.succ)
    have hEi : EqOn (fun x => (z.f x-ui.f x)^2) E (Ioo (c i.castSucc) (c i.succ)) := by
      intro x hx
      change (z.f x-ui.f x)^2 = (f x-cutRefitValue μ j n c x)^2
      rw [hze hx,cutRefitValue_middle μ j n c hc.monotone i hx]
    refine ⟨intervalIntegrable_congr_open_real hlt.le hEi (z.value_error_integrable hlt.le ui.continuous),?_⟩
    have hErr := z.value_error_le_excess (μ := μ) hlt.le ui
    have hExact := neumannRefit_weak_excess hμ hlt (liftedTrial j).continuous z
    change z.bulk μ (liftedTrial j).f - bulk μ (c i.castSucc) (c i.succ) (liftedTrial j).f ui =
      (∫ x in c i.castSucc..c i.succ, z.excessDensity μ ui x) at hExact
    rw [intervalIntegral_congr_open_real hlt.le hEi,← hExact,hz',hz] at hErr
    have he : refitIntervalCost μ (liftedTrial j) (c i.castSucc,c i.succ) =
        bulk μ (c i.castSucc) (c i.succ) (liftedTrial j).f ui := if_pos hlt
    linarith only [hErr,he]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hmiddle i).2)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,fin_integral_adjacent c (fun i => (hmiddle i).1)] at hsum
  have hIC := intervalIntegrable_fin_adjacent c (fun i => (hmiddle i).1) i₁
  have hIE := (hIL.trans hIC).trans hIR
  have hLE := intervalIntegral.integral_add_adjacent_intervals hIL hIC
  have hRE := intervalIntegral.integral_add_adjacent_intervals (hIL.trans hIC) hIR
  refine ⟨hIE,?_⟩
  have hI (s t : ℝ) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :=
    refit_subinterval_integrable hab.le hs ht hD
  have htotal := fin_integral_adjacent c (fun i => hI _ _ (Ioo_subset_Icc_self (hin i.castSucc)) (Ioo_subset_Icc_self (hin i.succ)))
  have hleft := intervalIntegral.integral_add_adjacent_intervals (hI _ _ ⟨le_rfl,hab.le⟩
    (Ioo_subset_Icc_self (hin i₀))) (hI _ _ (Ioo_subset_Icc_self (hin i₀)) (Ioo_subset_Icc_self (hin i₁)))
  have hright := intervalIntegral.integral_add_adjacent_intervals (hI _ _ ⟨le_rfl,hab.le⟩
    (Ioo_subset_Icc_self (hin i₁))) (hI _ _ (Ioo_subset_Icc_self (hin i₁)) ⟨hab.le,le_rfl⟩)
  unfold orderedStripCost
  change _ + _ + (2/μ)*(n+1) + μ^2*(∫ x in a..b, E x) ≤ (∫ x in a..b, D x) + (2/μ)*(n+1)
  rw [htotal] at hsum
  have hre : (∫ x in a..b, E x) = (∫ x in a..c i₀, E x) + (∫ x in c i₀..c i₁, E x) +
      (∫ x in c i₁..b, E x) := by rw [hLE,hRE]
  rw [hre]
  simp only [mul_add] at hwrap ⊢
  linarith only [hsum,hwrap,hleft,hright]


theorem refit_partition_le {μ : ℝ} (hμ : 0<μ) (j n : ℕ) (c : Fin (n+1) → ℝ)
    (hc : StrictMono c) (hin : ∀ i, c i ∈ Ioo (testLeft j) (testRight j))
    (f d D : ℝ → ℝ) (hD : IntervalIntegrable D volume (testLeft j) (testRight j))
    (hd : IntervalIntegrable d volume (testLeft j) (testRight j))
    (hdd : IntervalIntegrable (fun x => (d x)^2) volume (testLeft j) (testRight j))
    (hf : ∀ x ∈ Ioo (testLeft j) (testRight j) \ range c, HasDerivAt f (d x) x)
    (hval : ∀ x ∈ Ioo (testLeft j) (testRight j) \ range c, D x = (d x)^2+μ^2*(f x-baseDatum x)^2)
    (htw : FitHasTestTwist j f) :
    orderedStripCost μ j n c ≤
      (∫ t in testLeft j..testRight j, D t) + (2/μ)*(n+1) := by
  have h := (refit_partition_value_excess hμ j n c hc hin f d D hD hd hdd hf hval htw).2
  have h₀ : 0 ≤ μ^2*(∫ t in testLeft j..testRight j, (f t-cutRefitValue μ j n c t)^2) :=
    mul_nonneg (sq_nonneg μ) (intervalIntegral.integral_nonneg_of_forall (test_left_lt_right j).le fun _ => sq_nonneg _)
  linarith only [h,h₀]

theorem refit_uncut_value_excess {μ : ℝ} (hμ : 0<μ) (j : ℕ)
    (f d D : ℝ → ℝ)
    (hd : IntervalIntegrable d volume (testLeft j) (testRight j))
    (hdd : IntervalIntegrable (fun x => (d x)^2) volume (testLeft j) (testRight j))
    (hf : ∀ x ∈ Ioo (testLeft j) (testRight j), HasDerivAt f (d x) x)
    (hval : ∀ x ∈ Ioo (testLeft j) (testRight j), D x = (d x)^2+μ^2*(f x-baseDatum x)^2)
    (htw : FitHasTestTwist j f) :
    let E := fun t => (f t-(uncutRefit μ j).f t)^2
    IntervalIntegrable E volume (testLeft j) (testRight j) ∧
      uncutStripCost μ j + μ^2*(∫ t in testLeft j..testRight j, E t) ≤
        ∫ t in testLeft j..testRight j, D t := by
  have hlt := test_left_lt_right j
  obtain ⟨l,r,hΔ,hl,hr⟩ := htw
  obtain ⟨v,hv,hder,hvl,hvr⟩ := SegmentFit.of_open hlt hf hd hdd
  have hTw : v.f (testRight j) - v.f (testLeft j) = testTwist j := by
    rw [← open_left_trace_eq hlt le_rfl f hl hvl,
      ← open_right_trace_eq hlt le_rfl f hr hvr]
    exact hΔ
  have he : v.bulk μ baseDatum = ∫ t in testLeft j..testRight j, D t := by
    apply intervalIntegral_congr_open_real hlt.le
    intro x hx
    change (v.d x)^2+μ^2*(v.f x-baseDatum x)^2 = D x
    rw [hv hx,hder,hval x hx]
  let u := uncutRefit μ j
  have hx : EqOn (fun x => (v.f x-u.f x)^2) (fun x => (f x-u.f x)^2)
      (Ioo (testLeft j) (testRight j)) := fun x hx => by dsimp only; rw [hv hx]
  refine ⟨intervalIntegrable_congr_open_real hlt.le hx (v.value_error_integrable hlt.le u.continuous),?_⟩
  have h := v.value_error_le_excess (μ := μ) hlt.le u
  have hExact := twistedRefit_weak_excess hμ hlt baseDatum_continuous_refit v hTw
  change v.bulk μ baseDatum - uncutStripCost μ j = (∫ x in testLeft j..testRight j, v.excessDensity μ u x) at hExact
  rw [intervalIntegral_congr_open_real hlt.le hx,← hExact,he] at h
  linarith only [h]

theorem refit_uncut_le {μ : ℝ} (hμ : 0<μ) (j : ℕ)
    (f d D : ℝ → ℝ)
    (hd : IntervalIntegrable d volume (testLeft j) (testRight j))
    (hdd : IntervalIntegrable (fun x => (d x)^2) volume (testLeft j) (testRight j))
    (hf : ∀ x ∈ Ioo (testLeft j) (testRight j), HasDerivAt f (d x) x)
    (hval : ∀ x ∈ Ioo (testLeft j) (testRight j), D x = (d x)^2+μ^2*(f x-baseDatum x)^2)
    (htw : FitHasTestTwist j f) :
    uncutStripCost μ j ≤ ∫ t in testLeft j..testRight j, D t := by
  have h := (refit_uncut_value_excess hμ j f d D hd hdd hf hval htw).2
  have hz : 0 ≤ μ^2*(∫ x in testLeft j..testRight j, (f x-(uncutRefit μ j).f x)^2) :=
    mul_nonneg (sq_nonneg μ) (intervalIntegral.integral_nonneg_of_forall (test_left_lt_right j).le fun _ => sq_nonneg _)
  linarith only [h,hz]

#print axioms refit_uncut_value_excess
#print axioms refit_uncut_le
#print axioms wrap_refit_value_excess
#print axioms wrap_refit_le
#print axioms refit_partition_value_excess
#print axioms refit_partition_le

end
end MumfordShah
