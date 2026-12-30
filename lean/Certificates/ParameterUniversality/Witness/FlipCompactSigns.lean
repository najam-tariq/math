import Witness.FlipNeutralRectangle
import Witness.LanfordActualSmoothPrefix

namespace FeigenbaumTangency.LanfordFlipBox
open Set Filter Function
open scoped Topology

/-- A strict condition survives uniformly on a compact parameter set
if it survives on every convergent sequence with increasing depths. -/
theorem compact_eventual_test {X : Type*} [MetricSpace X] {B : Set X} (hB : IsCompact B)
    {P : ℕ → X → Prop}
    (h : ∀ z∈B, ∀ (ns : ℕ→ℕ) (zs : ℕ→X),
      Tendsto ns atTop atTop → Tendsto zs atTop (𝓝[B] z) →
      ∀ᶠ j in atTop, P (ns j) (zs j)) :
    ∀ᶠ n in atTop, ∀ z∈B, P n z := by
  by_contra bad
  have hf : ∃ᶠ n in atTop, ∃ z∈B, ¬P n z :=
    (Filter.not_eventually.mp bad).mono fun n hn => by push Not at hn; exact hn
  obtain ⟨ns,hns,hbad⟩ := extraction_of_frequently_atTop hf
  choose zs hz hfail using hbad
  obtain ⟨z,hzB,ks,hks,hlim⟩ := hB.tendsto_subseq hz
  have hw : Tendsto (zs ∘ ks) atTop (𝓝[B] z) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim,Eventually.of_forall (fun j => hz (ks j))⟩
  obtain ⟨j,hj⟩ := (h z hzB (ns ∘ ks) (zs ∘ ks)
    (hns.tendsto_atTop.comp hks.tendsto_atTop) hw).exists
  exact hfail (ks j) hj

/-- Local smooth extensions of the normalized returns control joint
continuity of the actual values and slopes on the open old interval. -/
theorem smooth_lift_value_slope_continuous {P : ℝ×ℝ→ℝ} {U : ℝ→ℝ→ℝ} {s x : ℝ}
    (h : OldSmoothReturnLift P U s) (hx : x∈Ioo (-1:ℝ) 1) :
    ContinuousAt (fun z : ℝ×ℝ => U z.1 z.2) (s,x) ∧
    ContinuousAt (fun z : ℝ×ℝ => deriv (U z.1) z.2) (s,x) := by
  have hts : ∀ᶠ z : ℝ×ℝ in 𝓝 (s,x), EqOn (fun y => P (z.1,y)) (U z.1) (Icc (-1:ℝ) 1) :=
    (continuous_fst.continuousAt (x:=(s,x))).tendsto.eventually h.agrees
  have htx : ∀ᶠ z : ℝ×ℝ in 𝓝 (s,x), z.2∈Ioo (-1:ℝ) 1 :=
    (continuous_snd.continuousAt (x:=(s,x))).tendsto.eventually (Ioo_mem_nhds hx.1 hx.2)
  constructor
  · apply h.smooth.continuous.continuousAt.congr
    filter_upwards [hts,htx] with z hz hy
    exact hz (Ioo_subset_Icc_self hy)
  · have hd := (planePartial_smooth h.smooth (0,1)).continuous.continuousAt (x:=(s,x))
    apply hd.congr
    filter_upwards [hts,htx] with z hz hy
    have he : (fun y => P (z.1,y)) =ᶠ[𝓝 z.2] U z.1 := by
      filter_upwards [Icc_mem_nhds hy.1 hy.2] with t ht
      exact hz ht
    rw [←he.deriv_eq]
    symm
    simpa only [iteratedDeriv_one,iterate_one] using
      spaceSlice_iteratedDeriv_eq_planePartial h.smooth 1 z.1 z.2

#print axioms compact_eventual_test
#print axioms smooth_lift_value_slope_continuous
end FeigenbaumTangency.LanfordFlipBox
