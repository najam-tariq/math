import Witness.FlipCompactSigns
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace FeigenbaumTangency.LanfordFlipBox
open Set Filter Function
open scoped Topology

private theorem strict_residual {R M : ℝ×ℝ→ℝ} {l r t : ℝ}
    (hd : ∀ x∈Icc l r, HasDerivAt (fun y => R (t,y)) (M (t,x)) x)
    (hm : ∀ x∈Icc l r, M (t,x)<1) :
    StrictAntiOn (fun x => R (t,x)-x) (Icc l r) := by
  have h (x : ℝ) (hx : x∈Icc l r) :
      HasDerivAt (fun y => R (t,y)-y) (M (t,x)-1) x := (hd x hx).sub (hasDerivAt_id x)
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun x hx => (h x hx).continuousAt.continuousWithinAt)
  intro x hx
  rw [(h x (interior_subset hx)).deriv]
  exact sub_neg.mpr (hm x (interior_subset hx))

def RectangleMark (R M : ℝ×ℝ→ℝ) (a b l r : ℝ) : Prop :=
  ∃ X : ℝ→ℝ, ContinuousOn X (Icc a b) ∧
    (∀ t∈Icc a b, X t∈Ioo l r ∧ R (t,X t)=X t ∧
      ∀ y∈Icc l r, R (t,y)=y → y=X t) ∧
    ContinuousOn (fun t => M (t,X t)) (Icc a b) ∧
    M (a,X a)< -1 ∧ -1<M (b,X b) ∧ ∃ t∈Ioo a b, M (t,X t)= -1

/-- A strict sign rectangle persists under moving convergence of the
two returns and their multiplier. The endpoint fixed points may move.
No convergence rate or uniform distance to a fitted root is required. -/
theorem neutral_rectangle_persists
    {a b l r : ℝ} (hab : a<b) (hlr : l<r)
    {R M : ℝ×ℝ→ℝ} {F D : ℕ→ℝ×ℝ→ℝ}
    (hd : ∀ t∈Icc a b, ∀ x∈Icc l r, HasDerivAt (fun y => R (t,y)) (M (t,x)) x)
    (hface : ∀ t∈Icc a b, l<R (t,l) ∧ R (t,r)<r)
    (hneg : ∀ z∈Icc a b ×ˢ Icc l r, M z<1)
    (hL : ∃ x∈Icc l r, R (a,x)=x ∧ M (a,x)< -1)
    (hR : ∃ x∈Icc l r, R (b,x)=x ∧ -1<M (b,x))
    (hreg : ∀ᶠ n in atTop, ContinuousOn (F n) (Icc a b ×ˢ Icc l r) ∧
      ContinuousOn (D n) (Icc a b ×ˢ Icc l r) ∧
      ∀ t∈Icc a b, ∀ x∈Icc l r, HasDerivAt (fun y => F n (t,y)) (D n (t,x)) x)
    (hlim : ∀ z∈Icc a b ×ˢ Icc l r, ∀ (ns : ℕ→ℕ) (zs : ℕ→ℝ×ℝ),
      Tendsto ns atTop atTop → Tendsto zs atTop (𝓝[Icc a b ×ˢ Icc l r] z) →
      Tendsto (fun j => F (ns j) (zs j)) atTop (𝓝 (R z)) ∧
      Tendsto (fun j => D (ns j) (zs j)) atTop (𝓝 (M z))) :
    ∀ᶠ n in atTop, RectangleMark (F n) (D n) a b l r := by
  let B := Icc a b ×ˢ Icc l r
  have hB : IsCompact B := isCompact_Icc.prod isCompact_Icc
  have hanti (t : ℝ) (ht : t∈Icc a b) :=
    strict_residual (hd t ht) (fun x hx => hneg (t,x) ⟨ht,hx⟩)
  have hLow (x : ℝ) (hx : x∈Icc l r) (h : R (a,x)=x) : M (a,x)< -1 := by
    obtain ⟨y,hy,he,hm⟩ := hL
    have hxy := (hanti a (left_mem_Icc.mpr hab.le)).injOn hx hy (by simp only [h,he,sub_self])
    exact hxy.symm ▸ hm
  have hUp (x : ℝ) (hx : x∈Icc l r) (h : R (b,x)=x) : -1<M (b,x) := by
    obtain ⟨y,hy,he,hm⟩ := hR
    have hxy := (hanti b (right_mem_Icc.mpr hab.le)).injOn hx hy (by simp only [h,he,sub_self])
    exact hxy.symm ▸ hm
  let ok := fun n (z : ℝ×ℝ) => D n z<1 ∧
    (z.2=l → l<F n z) ∧ (z.2=r → F n z<r) ∧
    (z.1=a → F n z=z.2 → D n z< -1) ∧ (z.1=b → F n z=z.2 → -1<D n z)
  have hOK : ∀ᶠ n in atTop, ∀ z∈B, ok n z := by
    apply compact_eventual_test hB
    rintro ⟨t,x⟩ ⟨ht,hx⟩ ns zs hns hzs
    obtain ⟨hF,hD⟩ := hlim (t,x) ⟨ht,hx⟩ ns zs hns hzs
    have hT : Tendsto (fun j => (zs j).1) atTop (𝓝 t) :=
      continuous_fst.continuousAt.tendsto.comp (tendsto_nhdsWithin_iff.mp hzs).1
    have hX : Tendsto (fun j => (zs j).2) atTop (𝓝 x) :=
      continuous_snd.continuousAt.tendsto.comp (tendsto_nhdsWithin_iff.mp hzs).1
    have hl : ∀ᶠ j in atTop, (zs j).2=l → l<F (ns j) (zs j) := by
      by_cases he : x=l
      · subst x
        exact (hF.eventually (Ioi_mem_nhds (hface t ht).1)).mono (fun _ h _ => h)
      · exact (hX.eventually_ne he).mono (fun _ h e => (h e).elim)
    have hr : ∀ᶠ j in atTop, (zs j).2=r → F (ns j) (zs j)<r := by
      by_cases he : x=r
      · subst x
        exact (hF.eventually (Iio_mem_nhds (hface t ht).2)).mono (fun _ h _ => h)
      · exact (hX.eventually_ne he).mono (fun _ h e => (h e).elim)
    have hEnd : ∀ᶠ j in atTop,
        ((zs j).1=a → F (ns j) (zs j)=(zs j).2 → D (ns j) (zs j)< -1) ∧
        ((zs j).1=b → F (ns j) (zs j)=(zs j).2 → -1<D (ns j) (zs j)) := by
      by_cases he : R (t,x)=x
      · apply Eventually.and
        · by_cases ha : t=a
          · subst t
            exact (hD.eventually (Iio_mem_nhds (hLow x hx he))).mono (fun _ h _ _ => h)
          · exact (hT.eventually_ne ha).mono (fun _ h e => (h e).elim)
        · by_cases hb : t=b
          · subst t
            exact (hD.eventually (Ioi_mem_nhds (hUp x hx he))).mono (fun _ h _ _ => h)
          · exact (hT.eventually_ne hb).mono (fun _ h e => (h e).elim)
      · filter_upwards [(hF.sub hX).eventually_ne (sub_ne_zero.mpr he)] with j hj
        exact ⟨fun _ e => (hj (sub_eq_zero.mpr e)).elim, fun _ e => (hj (sub_eq_zero.mpr e)).elim⟩
    exact (hD.eventually (Iio_mem_nhds (hneg _ ⟨ht,hx⟩))).and (hl.and (hr.and hEnd))
  filter_upwards [hreg,hOK] with n h hc
  apply marked_orbit_of_return_rectangle hab hlr h.1 h.2.1
  · intro t ht
    exact ⟨(hc (t,l) ⟨ht,left_mem_Icc.mpr hlr.le⟩).2.1 rfl,
      (hc (t,r) ⟨ht,right_mem_Icc.mpr hlr.le⟩).2.2.1 rfl⟩
  · exact fun t ht => strict_residual (h.2.2 t ht) (fun x hx => (hc (t,x) ⟨ht,hx⟩).1)
  · exact fun x hx => (hc (a,x) ⟨left_mem_Icc.mpr hab.le,Ioo_subset_Icc_self hx⟩).2.2.2.1 rfl
  · exact fun x hx => (hc (b,x) ⟨right_mem_Icc.mpr hab.le,Ioo_subset_Icc_self hx⟩).2.2.2.2 rfl

#print axioms neutral_rectangle_persists
end FeigenbaumTangency.LanfordFlipBox
