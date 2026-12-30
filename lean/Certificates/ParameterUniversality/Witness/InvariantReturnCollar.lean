import Witness.AnalyticQuadraticConjugacy

namespace FeigenbaumTangency

open Set Filter Function
open scoped Topology
noncomputable section

/-- The old branch maps a sufficiently small symmetric
enlargement strictly inside itself, with no assumptions on the
outer extension other than continuity at the endpoints. -/
theorem exists_invariant_old_collar {F : ℝ → ℝ} {a : ℝ}
    (ha : 0 < a) (ha₁ : a < 1) (hFc : Continuous F)
    (hLeft : F (-1)= -a) (hRight : F 1= -a)
    (hMap : MapsTo F (Icc (-1) 1) (Icc (-a) 1)) :
    ∃ ε > 0, ε < 1 ∧ ∀ e > 0, e ≤ ε →
      MapsTo F (Icc (-1-e) (1+e)) (Ioo (-1-e) (1+e)) := by
  let A := F ⁻¹' Ioo (-1:ℝ) 1
  have hA : IsOpen A := isOpen_Ioo.preimage hFc
  have hL : (-1:ℝ)∈A := by
    change F (-1) ∈ Ioo (-1) 1
    rw [hLeft]
    exact ⟨by linarith only [ha₁],by linarith only [ha]⟩
  have hR : (1:ℝ)∈A := by
    change F 1 ∈ Ioo (-1) 1
    rw [hRight]
    exact ⟨by linarith only [ha₁],by linarith only [ha]⟩
  obtain ⟨l,hl,hLA⟩ := Metric.isOpen_iff.mp hA (-1) hL
  obtain ⟨r,hr,hRA⟩ := Metric.isOpen_iff.mp hA 1 hR
  let ε := min 1 (min l r)/2
  have hε : 0<ε := half_pos (lt_min zero_lt_one (lt_min hl hr))
  have hE (b : ℝ) (heB : min 1 (min l r) ≤ b) : ε<b :=
    (half_lt_self (lt_min zero_lt_one (lt_min hl hr))).trans_le heB
  refine ⟨ε,hε,hE 1 (min_le_left _ _),fun e he heε x hx => ?_⟩
  have hEL : e<l := heε.trans_lt (hE l ((min_le_right _ _).trans (min_le_left _ _)))
  have hER : e<r := heε.trans_lt (hE r ((min_le_right _ _).trans (min_le_right _ _)))
  by_cases hOld : x∈Icc (-1:ℝ) 1
  · have hh := hMap hOld
    exact ⟨by linarith only [ha₁,hh.1,he],by linarith only [hh.2,he]⟩
  · have hBorder : x < -1 ∨ 1 < x := by simpa only [mem_Icc,not_and_or,not_le] using hOld
    have hh : x∈A := by
      rcases hBorder with hxL|hxR
      · apply hLA
        rw [Metric.mem_ball,Real.dist_eq,abs_of_neg (sub_neg.mpr hxL)]
        linarith only [hx.1,hEL]
      · apply hRA
        rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hxR)]
        linarith only [hx.2,hER]
    have hj : F x ∈ Ioo (-1:ℝ) 1 := hh
    exact ⟨by linarith only [hj.1,he],by linarith only [hj.2,he]⟩

/-- A compact interval mapping strictly inside itself at
zero time is forward invariant for sufficiently small times. -/
theorem eventually_mapsTo_Icc_of_at_zero
    {g : ℝ → ℝ → ℝ} {l r : ℝ}
    (hG : ∀ x∈Icc l r, ContinuousAt (fun z : ℝ×ℝ => g z.1 z.2) (0,x))
    (hZero : MapsTo (g 0) (Icc l r) (Ioo l r)) :
    ∀ᶠ t in 𝓝 (0:ℝ), MapsTo (g t) (Icc l r) (Icc l r) := by
  let A := (fun z : ℝ×ℝ => g z.1 z.2) ⁻¹' Ioo l r
  have hSub : ({0}:Set ℝ) ×ˢ Icc l r ⊆ interior A := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    change t=0 at ht
    subst t
    exact mem_interior_iff_mem_nhds.mpr ((hG x hx).preimage_mem_nhds
      (isOpen_Ioo.mem_nhds (hZero hx)))
  obtain ⟨U,V,hU,_,h0,hV,hUV⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_Icc isOpen_interior hSub
  filter_upwards [hU.mem_nhds (h0 (mem_singleton _))] with t ht
  intro x hx
  have h : (t,x)∈A := interior_subset (hUV (show (t,x)∈U ×ˢ V from ⟨ht,hV hx⟩))
  exact Ioo_subset_Icc_self h

/-- A nondegenerate closed interval in an open set admits a
symmetric enlargement still contained in the open set. -/
theorem exists_Icc_collar_subset_open {l r : ℝ} (hlr : l ≤ r) {V : Set ℝ}
    (hVo : IsOpen V) (hV : Icc l r ⊆ V) :
    ∃ δ > 0, Icc (l-δ) (r+δ) ⊆ V := by
  obtain ⟨δ,hδ,hTV⟩ := isCompact_Icc.exists_thickening_subset_open hVo hV
  refine ⟨δ/2,half_pos hδ,fun x hx => hTV (Metric.mem_thickening_iff.mpr ?_)⟩
  by_cases hl : x<l
  · refine ⟨l,⟨le_rfl,hlr⟩,?_⟩
    rw [Real.dist_eq,abs_of_neg (sub_neg.mpr hl)]
    linarith only [hx.1,hδ]
  · by_cases hr : r<x
    · refine ⟨r,⟨hlr,le_rfl⟩,?_⟩
      rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hr)]
      linarith only [hx.2,hδ]
    · exact ⟨x,⟨le_of_not_gt hl,le_of_not_gt hr⟩,by simpa using hδ⟩

/-- The two iterates of a conjugacy agree as long as the
starting orbit is in an invariant domain containing the
critical point. Injectivity on that domain detects the
literal critical return equation at every iterate. -/
theorem critical_return_eq_of_invariant_conjugacy {g m h : ℝ → ℝ} {K : Set ℝ}
    (h0K : (0:ℝ)∈K) (hg : MapsTo g K K) (h0 : h 0=0) (hInj : InjOn h K)
    (hEq : EqOn (h ∘ g) (m ∘ h) K) :
    ∀ n : ℕ, h ((g^[n]) 0) = ((m^[n]) 0) ∧ (((g^[n]) 0=0) ↔ ((m^[n]) 0=0)) := by
  have hStay (n : ℕ) : (g^[n]) 0∈K := by
    induction n with
    | zero => exact h0K
    | succ n ih =>
      rw [iterate_succ_apply']
      exact hg ih
  have hIter (n : ℕ) : h ((g^[n]) 0)=(m^[n]) 0 := by
    induction n with
    | zero => exact h0
    | succ n ih =>
      rw [iterate_succ_apply',iterate_succ_apply']
      have hh : h (g ((g^[n]) 0))=m (h ((g^[n]) 0)) := hEq (hStay n)
      rw [hh,ih]
  intro n
  refine ⟨hIter n,?_⟩
  constructor
  · intro hh
    simpa only [hh,h0] using (hIter n).symm
  · intro hh
    apply hInj (hStay n) h0K
    rw [hIter n,hh,h0]

/-- Near zero time the analytic conjugate has a forward
invariant enlarged old interval. Consequently the literal
critical return equations for the conjugate and the
positive-time family agree at every iterate, with no
separate confinement premise for the orbit. -/
theorem AnalyticQuadraticConjugateData.critical_returns_on_invariant_collar
    {F v b P : ℝ → ℝ} {Φ : ℝ → ℝ → ℝ} {a : ℝ}
    (D : AnalyticQuadraticConjugateData F v b Φ)
    (H : PositiveVelocityFlow (v-b) (-a) 1 P Φ)
    (ha : 0 < a) (ha₁ : a < 1) (hFc : Continuous F)
    (hLeft : F (-1)= -a) (hRight : F 1= -a)
    (hMap : MapsTo F (Icc (-1) 1) (Icc (-a) 1))
    (hv : ContDiff ℝ shapeSmoothOrder v) (ho : IsOddField v) :
    ∃ ε > 0, ε < 1 ∧ ∀ᶠ t in 𝓝 (0:ℝ),
      let K := Icc (-1-ε) (1+ε)
      let g := oddQuadraticConjugate F v Φ t
      let m := Φ t ∘ F
      MapsTo g K K ∧ ∀ n : ℕ,
        oddQuadraticCoordinate v t ((g^[n]) 0)=(m^[n]) 0 ∧
          (((g^[n]) 0=0) ↔ ((m^[n]) 0=0)) := by
  obtain ⟨O,hOpen,hIn,hAna,hConj⟩ := D.open_chart
  obtain ⟨A,B,hA,hB,h0,hOld,hAB⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc hOpen hIn
  obtain ⟨δ,hδ,hδB⟩ := exists_Icc_collar_subset_open (by norm_num : (-1:ℝ) ≤ 1) hB hOld
  obtain ⟨ε,hε,hε1,hTrap⟩ := exists_invariant_old_collar ha ha₁ hFc hLeft hRight hMap
  let e := min δ ε
  have he : 0 < e := lt_min hδ hε
  have he1 : e < 1 := (min_le_right δ ε).trans_lt hε1
  let K := Icc (-1-e) (1+e)
  let G := oddQuadraticConjugate F v Φ
  have hKB : K ⊆ B := by
    intro x hx
    apply hδB
    have hed : e ≤ δ := min_le_left _ _
    exact ⟨by linarith only [hx.1,hed],by linarith only [hx.2,hed]⟩
  have hA0 : (0:ℝ)∈A := h0 (mem_singleton _)
  have hAt0 (x : ℝ) (hx : x∈K) : G 0 x=F x := by
    have heq := hConj (0,x) (hAB (show (0,x)∈A ×ˢ B from ⟨hA0,hKB hx⟩))
    simpa only [oddQuadraticCoordinate_zero,H.zero_time,G] using heq
  have hZ : MapsTo (G 0) K (Ioo (-1-e) (1+e)) := by
    intro x hx
    rw [hAt0 x hx]
    exact hTrap e he (min_le_right _ _) hx
  have hCont (x : ℝ) (hx : x∈K) : ContinuousAt (fun z : ℝ×ℝ => G z.1 z.2) (0,x) :=
    (hAna (0,x) (hAB (show (0,x)∈A ×ˢ B from ⟨hA0,hKB hx⟩))).continuousAt
  refine ⟨e,he,he1,?_⟩
  have hStay := eventually_mapsTo_Icc_of_at_zero hCont hZ
  filter_upwards [hA.mem_nhds hA0,hStay,oddQuadraticCoordinate_eventually_strictMonoOn hv]
    with t ht hg hMon
  let h := oddQuadraticCoordinate v t
  let m := Φ t ∘ F
  have hz : h 0=0 := by
    have hh : h 0 = -(h 0) := by
      simpa only [neg_zero] using oddQuadraticCoordinate_odd ho t 0
    linarith only [hh]
  have hK2 : K ⊆ Icc (-2:ℝ) 2 := by
    intro x hx
    exact ⟨by linarith only [hx.1,he1],by linarith only [hx.2,he1]⟩
  have h0K : (0:ℝ)∈K := ⟨by linarith only [he],by linarith only [he]⟩
  refine ⟨hg,critical_return_eq_of_invariant_conjugacy h0K hg hz (hMon.injOn.mono hK2) ?_⟩
  intro x hx
  exact hConj (t,x) (hAB (show (t,x)∈A ×ˢ B from ⟨ht,hKB hx⟩))

#print axioms exists_invariant_old_collar
#print axioms eventually_mapsTo_Icc_of_at_zero
#print axioms exists_Icc_collar_subset_open
#print axioms critical_return_eq_of_invariant_conjugacy
#print axioms AnalyticQuadraticConjugateData.critical_returns_on_invariant_collar

end
end FeigenbaumTangency
