import NT.Analysis.CrackSupport.RefitODE
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic

open Set Filter
open scoped Topology Interval

namespace MumfordShah
noncomputable section

private theorem left_min_slope_nonneg {v : ℝ → ℝ} {a b d : ℝ} (hab : a < b)
    (h : IsMinOn v (Icc a b) a) (hd : HasDerivAt v d a) : 0 ≤ d := by
  apply ge_of_tendsto ((hasDerivAt_iff_tendsto_slope_left_right.mp hd).2)
  have hn : ∀ᶠ x in 𝓝 a, x < b := Iio_mem_nhds hab
  filter_upwards [hn.filter_mono nhdsWithin_le_nhds,eventually_mem_nhdsWithin] with x hxb hax
  change a < x at hax
  rw [slope_def_module,smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hax.le)) (sub_nonneg.mpr (h ⟨hax.le,hxb.le⟩))

private theorem right_min_slope_nonpos {v : ℝ → ℝ} {a b d : ℝ} (hab : a < b)
    (h : IsMinOn v (Icc a b) b) (hd : HasDerivAt v d b) : d ≤ 0 := by
  apply le_of_tendsto ((hasDerivAt_iff_tendsto_slope_left_right.mp hd).1)
  have hn : ∀ᶠ x in 𝓝 b, a < x := Ioi_mem_nhds hab
  filter_upwards [hn.filter_mono nhdsWithin_le_nhds,eventually_mem_nhdsWithin] with x hax hxb
  change x < b at hxb
  rw [slope_def_module,smul_eq_mul]
  exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr (sub_nonpos.mpr hxb.le))
    (sub_nonneg.mpr (h ⟨hax.le,hxb.le⟩))

/-- Maximum principle for the derivative equation `-v'' + k v = k load`.
It handles both nonnegative endpoint values and the periodic value/slope
seam without assuming that the global lift has already been constructed. -/
theorem interval_ode_nonnegative {a b k : ℝ} (hab : a < b) (hk : 0<k)
    {v d load : ℝ → ℝ} (hv : ∀ x ∈ Icc a b, HasDerivAt v (d x) x)
    (hd : ∀ x ∈ Icc a b, HasDerivAt d (k*(v x-load x)) x)
    (hload : ∀ x ∈ Icc a b, 0 ≤ load x)
    (hBoundary : (0 ≤ v a ∧ 0 ≤ v b) ∨ (v a = v b ∧ d a = d b)) :
    ∀ x ∈ Icc a b, 0 ≤ v x := by
  intro x hx
  by_contra! hneg
  have hC : ContinuousOn v (Icc a b) := fun t ht => (hv t ht).continuousAt.continuousWithinAt
  obtain ⟨z,hz,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨x,hx⟩ hC
  have hzneg : v z < 0 := (hmin hx).trans_lt hneg
  have hframe : ∃ m ∈ Icc a b, m<b ∧ v m<0 ∧ IsMinOn v (Icc a b) m := by
    by_cases hzb : z = b
    · subst z
      rcases hBoundary with hz|he
      · exact (not_lt_of_ge hz.2 hzneg).elim
      · refine ⟨a,⟨le_rfl,hab.le⟩,hab,?_,?_⟩
        · rwa [he.1]
        · intro y hy
          rw [he.1]
          exact hmin hy
    · exact ⟨z,hz,lt_of_le_of_ne hz.2 hzb,hzneg,hmin⟩
  obtain ⟨m,hm,hmb,hmneg,hmmin⟩ := hframe
  have hdm : d m = 0 := by
    by_cases hma : m = a
    · subst m
      rcases hBoundary with hz|he
      · exact (not_lt_of_ge hz.1 hmneg).elim
      · have hbmin : IsMinOn v (Icc a b) b := by
          intro y hy
          rw [←he.1]
          exact hmmin hy
        exact le_antisymm (he.2 ▸ right_min_slope_nonpos hab hbmin (hv b ⟨hab.le,le_rfl⟩))
          (left_min_slope_nonneg hab hmmin (hv a ⟨le_rfl,hab.le⟩))
    · have ham : a < m := lt_of_le_of_ne hm.1 (Ne.symm hma)
      exact (hmmin.isLocalMin (Icc_mem_nhds ham hmb)).hasDerivAt_eq_zero (hv m hm)
  have hnear : ∀ᶠ t in 𝓝 m, v t < 0 := (hv m hm).continuousAt.tendsto.eventually (Iio_mem_nhds hmneg)
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhds_iff.mp hnear
  let q := m + min (δ/2) ((b-m)/2)
  have hmq : m < q := lt_add_of_pos_right _ (lt_min (by positivity) (div_pos (sub_pos.mpr hmb) (by norm_num)))
  have hqb : q < b := by
    have h := min_le_right (δ/2) ((b-m)/2)
    dsimp [q]; linarith only [h,hmb]
  have hsub : Icc m q ⊆ Icc a b := Icc_subset_Icc hm.1 hqb.le
  have hneg' (t : ℝ) (ht : t ∈ Icc m q) : v t < 0 := by
    apply hδ'
    rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1)]
    have hbnd := min_le_left (δ/2) ((b-m)/2)
    have hq : t ≤ q := ht.2
    dsimp [q] at hq
    linarith only [hbnd,hq,hδ]
  have hdAnti : StrictAntiOn d (Icc m q) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · exact fun t ht => (hd t (hsub ht)).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hti := Ioo_subset_Icc_self ht
      rw [(hd t (hsub hti)).deriv]
      exact mul_neg_of_pos_of_neg hk (sub_neg.mpr ((hneg' t hti).trans_le (hload t (hsub hti))))
  have hvAnti : StrictAntiOn v (Icc m q) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · exact hC.mono hsub
    · intro t ht
      rw [interior_Icc] at ht
      have hti := Ioo_subset_Icc_self ht
      rw [(hv t (hsub hti)).deriv,←hdm]
      exact hdAnti ⟨le_rfl,hmq.le⟩ hti ht.1
  have he := hvAnti ⟨le_rfl,hmq.le⟩ ⟨hmq.le,le_rfl⟩ hmq
  exact (not_lt_of_ge (hmmin (hsub ⟨hmq.le,le_rfl⟩))) he

/-- The actual fitted derivative lies between zero and the upper bound on
the datum slope, for either a Neumann interval or a matching-twist seam. -/
theorem fitted_slope_bounds {a b μ B : ℝ} (hab : a<b) (hμ : 0<μ) (hB : 0≤B)
    {G Gd : ℝ → ℝ} {u : Piece} (hu : Fitted μ G u a b)
    (hG : ∀ x ∈ Icc a b, HasDerivAt G (Gd x) x)
    (hGB : ∀ x ∈ Icc a b, 0 ≤ Gd x ∧ Gd x ≤ B)
    (hends : (u.d a = 0 ∧ u.d b = 0) ∨ (u.d a = u.d b ∧ u.f b-u.f a=G b-G a)) :
    ∀ x ∈ Icc a b, 0 ≤ u.d x ∧ u.d x ≤ B := by
  let d (x : ℝ) := μ^2*(u.f x-G x)
  have hv (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt u.d (d x) x := hu x (uIcc_of_le hab.le ▸ hx)
  have hd (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt d (μ^2*(u.d x-Gd x)) x :=
    ((u.derivative x).sub (hG x hx)).const_mul (μ^2)
  have hEnd : (u.d a=0 ∧ u.d b=0) ∨ (u.d a=u.d b ∧ d a=d b) := by
    rcases hends with h|h
    · exact Or.inl h
    · refine Or.inr ⟨h.1,?_⟩
      dsimp only [d]
      rw [show u.f a-G a = u.f b-G b by linarith only [h.2] ]
  have hLower := interval_ode_nonnegative hab (sq_pos_of_pos hμ) hv hd (fun x hx => (hGB x hx).1)
    (hEnd.imp (fun ⟨ha,hb⟩ => ⟨ha.ge,hb.ge⟩) id)
  have hV (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt (fun t => B-u.d t) (-d x) x := by
    simpa only [zero_sub] using (hv x hx).const_sub B
  have hD (x : ℝ) (hx : x ∈ Icc a b) :
      HasDerivAt (fun t => -d t) (μ^2*((B-u.d x)-(B-Gd x))) x := by
    convert (hd x hx).neg using 1
    ring
  have hUpper := interval_ode_nonnegative hab (sq_pos_of_pos hμ) hV hD
    (fun x hx => sub_nonneg.mpr (hGB x hx).2)
    (hEnd.imp (fun ⟨ha,hb⟩ => ⟨by simpa only [ha,sub_zero] using hB,by simpa only [hb,sub_zero] using hB⟩)
      (fun ⟨hv',hd'⟩ => ⟨congrArg (B-·) hv',congrArg Neg.neg hd'⟩))
  exact fun x hx => ⟨hLower x hx,sub_nonneg.mp (hUpper x hx)⟩

#print axioms interval_ode_nonnegative
#print axioms fitted_slope_bounds

end
end MumfordShah
