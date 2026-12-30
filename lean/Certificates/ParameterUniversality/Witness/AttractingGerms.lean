import Witness.FlipMultiplierCriterion

namespace FeigenbaumTangency.LanfordFlipBox
open Set Function Filter
open scoped Topology
noncomputable section

def cycleSlope (f : ℝ→ℝ) (m : ℕ) (z : ℝ×ℝ) :=
  deriv ((fun x => z.1*f x)^[m]) z.2

structure StableMark (f : ℝ→ℝ) (m : ℕ) (a x : ℝ) : Prop where
  period : minimalPeriod (fun y => a*f y) x=m
  stable : |cycleSlope f m (a,x)|<1

variable {f : ℝ→ℝ} {m : ℕ} {a x : ℝ}

theorem StableMark.fixed (h : StableMark f m a x) : physicalCycleReturn f m (a,x)=x := by
  rw [←h.period]
  exact iterate_minimalPeriod

theorem cycleSlope_eq (hf : ContDiff ℝ shapeSmoothOrder f) (m : ℕ) :
    cycleSlope f m=planePartial (0,1) (physicalCycleReturn f m) := by
  funext z
  simpa only [iteratedDeriv_one,iterate_one] using
    spaceSlice_iteratedDeriv_eq_planePartial (physicalCycleReturn_smooth hf m) 1 z.1 z.2

theorem cycleSlope_continuous (hf : ContDiff ℝ shapeSmoothOrder f) (m : ℕ) :
    Continuous (cycleSlope f m) := by
  rw [cycleSlope_eq hf]
  exact (planePartial_smooth (physicalCycleReturn_smooth hf m) (0,1)).continuous

/-- The full local graph, not just existence for each nearby parameter.
A return multiplier different from one suffices for local uniqueness. -/
theorem cycle_germ (hf : ContDiff ℝ shapeSmoothOrder f)
    (hfix : physicalCycleReturn f m (a,x)=x) (hne : cycleSlope f m (a,x)≠1) :
    ∃ Y : ℝ→ℝ, Y a=x ∧ (∀ᶠ q in 𝓝 a, ContinuousAt Y q ∧ physicalCycleReturn f m (q,Y q)=Y q) ∧
      ∀ᶠ z in 𝓝 ((a,x):ℝ×ℝ), physicalCycleReturn f m z=z.2 → Y z.1=z.2 := by
  let R := physicalCycleReturn f m
  let H := fun z : ℝ×ℝ => R z-z.2
  let z := (a,x)
  have hR := physicalCycleReturn_smooth hf m
  have hH : ContDiffAt ℝ 1 H z :=
    ((hR.sub contDiff_snd).of_le (by simp [shapeSmoothOrder])).contDiffAt
  have h0 : H z=0 := sub_eq_zero.mpr hfix
  let d := cycleSlope f m z-1
  have hd : d≠0 := sub_ne_zero.mpr hne
  let L := fderiv ℝ H z ∘L ContinuousLinearMap.inr ℝ ℝ ℝ
  have hL1 : L 1=d := by
    have h := (hR.differentiable (by simp [shapeSmoothOrder]) z).hasFDerivAt.sub
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    unfold d
    rw [cycleSlope_eq hf]
    exact DFunLike.congr_fun h.fderiv (0,1)
  have hL (r : ℝ) : L r=r*d := by
    simpa only [smul_eq_mul,mul_one,hL1] using L.map_smul r 1
  let J := d⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have hLJ : L ∘L J=ContinuousLinearMap.id ℝ ℝ := by
    apply ContinuousLinearMap.ext
    intro r
    change L (d⁻¹*r)=r
    rw [hL]; field_simp
  have hJL : J ∘L L=ContinuousLinearMap.id ℝ ℝ := by
    apply ContinuousLinearMap.ext
    intro r
    change d⁻¹*L r=r
    rw [hL]; field_simp
  have hi := ContinuousLinearMap.IsInvertible.of_inverse hLJ hJL
  have hp : (1 : WithTop ℕ∞)≠0 := by decide
  let Y := hH.implicitFunction hp hi
  refine ⟨Y,hH.implicitFunction_apply_self hp hi,?_,?_⟩
  · filter_upwards [(hH.contDiffAt_implicitFunction hp hi).eventually (by simp),
      hH.eventually_apply_implicitFunction hp hi] with q hq he
    exact ⟨hq.continuousAt,sub_eq_zero.mp (he.trans h0)⟩
  · filter_upwards [hH.eventually_apply_eq_iff_implicitFunction hp hi] with v hv he
    exact hv.mp ((sub_eq_zero.mpr he).trans h0.symm)

theorem stable_germ (hf : ContDiff ℝ shapeSmoothOrder f) (hm : 0 < m)
    (h : StableMark f m a x) :
    ∃ Y : ℝ→ℝ, Y a=x ∧ (∀ᶠ q in 𝓝 a, ContinuousAt Y q ∧ StableMark f m q (Y q)) ∧
      ∀ᶠ z in 𝓝 ((a,x):ℝ×ℝ), physicalCycleReturn f m z=z.2 → Y z.1=z.2 := by
  obtain ⟨Y,he,hnear,hu⟩ := cycle_germ hf h.fixed (abs_lt.mp h.stable).2.ne
  have hc : Tendsto (fun q => (q,Y q)) (𝓝 a) (𝓝 (a,x)) := by
    rw [←he]
    exact continuousAt_id.prodMk hnear.self_of_nhds.1
  have hs (j : ℕ) (hj : j∈Finset.Ioo 0 m) :
      ∀ᶠ z in 𝓝 ((a,x):ℝ×ℝ), physicalCycleReturn f j z-z.2≠0 := by
    apply ((physicalCycleReturn_smooth hf j).continuous.sub continuous_snd).continuousAt.eventually_ne
    intro e
    have hh : IsPeriodicPt (fun y => a*f y) j x := sub_eq_zero.mp e
    have hl := hh.minimalPeriod_le (Finset.mem_Ioo.mp hj).1
    rw [h.period] at hl
    exact (Finset.mem_Ioo.mp hj).2.not_ge hl
  refine ⟨Y,he,?_,hu⟩
  have hD := (cycleSlope_continuous hf m).abs.continuousAt.tendsto.comp hc
  filter_upwards [hnear,hc.eventually ((Filter.eventually_all_finset _).2 hs),
    hD.eventually (gt_mem_nhds h.stable)] with q hq hshort hst
  have hp : IsPeriodicPt (fun y => q*f y) m (Y q) := hq.2
  refine ⟨hq.1,le_antisymm (hp.minimalPeriod_le hm) ?_,hst⟩
  by_contra! ht
  exact hshort _ (Finset.mem_Ioo.mpr ⟨hp.minimalPeriod_pos hm,ht⟩)
    (sub_eq_zero.mpr (isPeriodicPt_minimalPeriod _ _))

#print axioms cycle_germ
#print axioms stable_germ
#print axioms cycleSlope_continuous
end
end FeigenbaumTangency.LanfordFlipBox
