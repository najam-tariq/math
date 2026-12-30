import Witness.FlipSecantFactor

namespace FeigenbaumTangency.LanfordFlipBox
open Set Function Filter
open scoped Topology
noncomputable section

/-- A decreasing repelling fixed point above a fixed zero forces
a straddling pair. The greatest point with nonnegative residual
before a local test point has second-return derivative at most one. -/
theorem straddling_pair {g : ℝ→ℝ} {c : ℝ}
    (hg : Differentiable ℝ g) (hc : 0<c) (h0 : g 0=0) (hfix : g c=c)
    (hd : deriv g c< -1) :
    ∃ x∈Ioo (0:ℝ) c, c<g x ∧ minimalPeriod g x=2 ∧ deriv (g^[2]) x≤1 := by
  let R := g^[2]
  have hR : Differentiable ℝ R := hg.iterate 2
  have he (x : ℝ) : R x=g (g x) := rfl
  have hRc : R c=c := by rw [he,hfix,hfix]
  have hdR : 1<deriv R c := by
    change 1<deriv (g ∘ g) c
    rw [deriv_comp _ (hg _) (hg _),hfix]
    nlinarith only [hd]
  have ht : ∀ᶠ y in 𝓝[<] c, y∈Ioo (0:ℝ) c ∧ c<g y ∧ R y<y := by
    have hL := (hasDerivAt_iff_tendsto_slope_left_right.mp (hg c).hasDerivAt).1
    have hL' := (hasDerivAt_iff_tendsto_slope_left_right.mp (hR c).hasDerivAt).1
    filter_upwards [Ioo_mem_nhdsLT hc,hL.eventually (gt_mem_nhds hd),
      hL'.eventually (lt_mem_nhds hdR)] with y hy ha hb
    have hn := sub_neg.mpr hy.2
    rw [slope_def_field,hfix] at ha
    rw [slope_def_field,hRc] at hb
    exact ⟨hy,by linarith only [(div_lt_iff_of_neg hn).mp ha,hy.2],
      by linarith only [(lt_div_iff_of_neg hn).mp hb]⟩
  obtain ⟨z,hz,hgz,hRz⟩ := ht.exists
  obtain ⟨a,ha,hga⟩ := intermediate_value_Icc hz.1.le hg.continuous.continuousOn
    (show c∈Icc (g 0) (g z) from ⟨h0.trans_le hc.le,hgz.le⟩)
  have ha0 := ha.1.lt_of_ne (by intro e; rw [←e,h0] at hga; exact hc.ne hga)
  let K := Icc a z ∩ {y | y≤R y}
  have hK : IsCompact K := isCompact_Icc.inter_right (isClosed_le continuous_id hR.continuous)
  have haK : a∈K := ⟨left_mem_Icc.mpr ha.2,by
    change a≤R a
    rw [he,hga,hfix]
    exact ha.2.trans hz.2.le⟩
  obtain ⟨x,hx⟩ := hK.exists_isGreatest ⟨a,haK⟩
  have hxR : x≤R x := hx.1.2
  have hxz := hx.1.1.2.lt_of_ne (by intro e; rw [e] at hxR; exact hRz.not_ge hxR)
  have hstrict (y : ℝ) (hy : y∈Ioc x z) : R y<y :=
    lt_of_not_ge fun h => hy.1.not_ge (hx.2 ⟨⟨hx.1.1.1.trans hy.1.le,hy.2⟩,h⟩)
  have hRx : R x=x := by
    refine le_antisymm ?_ hxR
    apply le_of_tendsto_of_tendsto
      (hR.continuous.continuousWithinAt (x:=x) (s:=Ioi x)).tendsto
      (continuousWithinAt_id (s:=Ioi x) (x:=x)).tendsto
    filter_upwards [Ioo_mem_nhdsGT hxz] with y hy
    exact (hstrict y (Ioo_subset_Ioc_self hy)).le
  have hcx : c<g x := by
    by_contra! hle
    obtain ⟨y,hy,hyc⟩ := intermediate_value_Icc hxz.le hg.continuous.continuousOn
      (show c∈Icc (g x) (g z) from ⟨hle,hgz.le⟩)
    have hRy : R y=c := by rw [he,hyc,hfix]
    have hyx := hx.2 (show y∈K from ⟨⟨hx.1.1.1.trans hy.1,hy.2⟩,(hy.2.trans hz.2.le).trans_eq hRy.symm⟩)
    have hxy := hy.1.antisymm hyx
    rw [←hxy,hRx] at hRy
    exact (hxz.trans hz.2).ne hRy
  have hper : IsPeriodicPt g 2 x := hRx
  have hmin : minimalPeriod g x=2 := by
    have hpos := hper.minimalPeriod_pos (by decide : 0<2)
    have hle := hper.minimalPeriod_le (by decide : 0<2)
    by_contra hn
    have h1 := isPeriodicPt_minimalPeriod g x
    rw [show minimalPeriod g x=1 by omega] at h1
    exact ((hxz.trans hz.2).trans hcx).ne' h1
  refine ⟨x,⟨ha0.trans_le hx.1.1.1,hxz.trans hz.2⟩,hcx,hmin,?_⟩
  apply le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp (hR x).hasDerivAt).2
  filter_upwards [Ioo_mem_nhdsGT hxz] with y hy
  rw [slope_def_field,hRx]
  exact (div_le_iff₀ (sub_pos.mpr hy.1)).mpr (by
    rw [one_mul]
    exact sub_le_sub (hstrict y (Ioo_subset_Ioc_self hy)).le le_rfl)

#print axioms straddling_pair
end
end FeigenbaumTangency.LanfordFlipBox
