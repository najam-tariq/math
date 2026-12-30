import Witness.LanfordRawFourExclusion
import Mathlib.Topology.Order.IntermediateValue

namespace FeigenbaumTangency.LanfordFlipBox
open Set Filter Function
open scoped Topology
noncomputable section

/-- The negative point of a two-cycle stays in this moving interval.
The interval degenerates to zero at the critical center. -/
def OldWindow (H : ℝ → ℝ) : Prop := -1 < H 1 ∧ H 1 ≤ 0 ∧ 0 < H (H 1)

def clampedReturn (H : ℝ → ℝ) (x : ℝ) : ℝ := H (H (max (H 1) x))

theorem old_inner {H : ℝ→ℝ} {L M : ℝ} (h : OldTipControl H L M)
    (hw : OldWindow H) {x : ℝ} (hx : x∈Icc (H 1) 0) : H x∈Ioc (0:ℝ) 1 := by
  have hx' : x∈lanfordOldInterval := ⟨hw.1.le.trans hx.1,hx.2.trans zero_le_one⟩
  have hxI : |x|∈Icc (0:ℝ) 1 := ⟨abs_nonneg _,abs_le.mpr hx'⟩
  have he : H 1∈lanfordOldInterval := ⟨hw.1.le,hw.2.1.trans zero_le_one⟩
  have heI : |H 1|∈Icc (0:ℝ) 1 := ⟨abs_nonneg _,abs_le.mpr he⟩
  have hle : |x|≤|H 1| := by rw [abs_of_nonpos hx.2,abs_of_nonpos hw.2.1]; exact neg_le_neg hx.1
  have hpos := hw.2.2
  rw [h.eq_abs he] at hpos
  rw [h.eq_abs hx']
  exact ⟨hpos.trans_le (h.decreasing hxI heI hle),
    (h.decreasing (by norm_num) hxI hxI.1).trans_eq h.tip⟩

private theorem old_anti {H : ℝ→ℝ} {L M : ℝ} (h : OldTipControl H L M)
    (hw : OldWindow H) :
    AntitoneOn (fun x => H (H x)) (Icc (H 1) 0) := by
  intro x hx y hy hxy
  have hX := old_inner h hw hx
  have hY := old_inner h hw hy
  apply h.decreasing (Ioc_subset_Icc_self hX) (Ioc_subset_Icc_self hY)
  have hx' : x∈lanfordOldInterval := ⟨hw.1.le.trans hx.1,hx.2.trans zero_le_one⟩
  have hy' : y∈lanfordOldInterval := ⟨hw.1.le.trans hy.1,hy.2.trans zero_le_one⟩
  rw [h.eq_abs hx',h.eq_abs hy']
  apply h.decreasing ⟨abs_nonneg _,abs_le.mpr hy'⟩ ⟨abs_nonneg _,abs_le.mpr hx'⟩
  rw [abs_of_nonpos hx.2,abs_of_nonpos hy.2]
  exact neg_le_neg hxy

private theorem old_root {H : ℝ→ℝ} {L M : ℝ} (h : OldTipControl H L M)
    (hw : OldWindow H) (hC : ContinuousOn H lanfordOldInterval) :
    ∃ x∈Icc (H 1) 0, H (H x)=x := by
  have hSub : Icc (H 1) 0 ⊆ lanfordOldInterval := Icc_subset_Icc hw.1.le zero_le_one
  have hMap : MapsTo H (Icc (H 1) 0) lanfordOldInterval := by
    intro x hx
    have ho := old_inner h hw hx
    exact ⟨(by norm_num : (-1:ℝ)≤0).trans ho.1.le,ho.2⟩
  have hc : ContinuousOn (fun x => H (H x)-x) (Icc (H 1) 0) :=
    (hC.comp' (hC.mono hSub) hMap).sub continuous_id.continuousOn
  have hL := old_inner h hw (left_mem_Icc.mpr hw.2.1)
  have hp : H 1≤H (H (H 1)) := h.decreasing (Ioc_subset_Icc_self hL) (by norm_num) hL.2
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc' hw.2.1 hc
    (show (0:ℝ)∈Icc (H (H 0)-0) (H (H (H 1))-H 1) from
      ⟨by rw [h.tip,sub_zero]; exact hw.2.1,sub_nonneg.mpr hp⟩)
  exact ⟨x,hx,sub_eq_zero.mp he⟩

private theorem old_residual_controls_root {H : ℝ→ℝ} {L M : ℝ} (h : OldTipControl H L M)
    (hw : OldWindow H) {x y : ℝ} (hx : x∈Icc (H 1) 0) (hfix : H (H x)=x) (hy : y≤0) :
    |x-y| ≤ |clampedReturn H y-y| := by
  have hb : max (H 1) y∈Icc (H 1) 0 := ⟨le_max_left _ _,max_le hw.2.1 hy⟩
  unfold clampedReturn
  rcases le_total x y with hxy|hyx
  · have he := old_anti h hw hx hb (hxy.trans (le_max_right _ _))
    change H (H (max (H 1) y))≤H (H x) at he
    rw [hfix] at he
    rw [abs_of_nonpos (sub_nonpos.mpr hxy),abs_of_nonpos (sub_nonpos.mpr (he.trans hxy))]
    linarith only [he]
  · have he := old_anti h hw hb hx (max_le hx.1 hyx)
    change H (H x)≤H (H (max (H 1) y)) at he
    rw [hfix] at he
    rw [abs_of_nonneg (sub_nonneg.mpr hyx),abs_of_nonneg (sub_nonneg.mpr (hyx.trans he))]
    linarith only [he]

/-- A single continuous choice on the whole interval, including the
center where the moving spatial interval collapses to a singleton. -/
theorem continuous_old_two_cycle {I : Set ℝ} {H : ℝ→ℝ→ℝ} {L M : ℝ}
    (hc : ContinuousOn (fun z : ℝ×ℝ => H z.1 z.2) (I ×ˢ lanfordOldInterval))
    (ht : ∀ t∈I, OldTipControl (H t) L M)
    (hw : ∀ t∈I, OldWindow (H t)) :
    ∃ u : ℝ→ℝ, ContinuousOn u I ∧ ∀ t∈I,
      u t∈Icc (H t 1) 0 ∧ H t (H t (u t))=u t ∧
      minimalPeriod (H t) (u t)=2 ∧
      (∀ x∈Icc (H t 1) 0, H t (H t x)=x → x=u t) := by
  classical
  have hslice (s : I) : ContinuousOn (H s) lanfordOldInterval :=
    hc.comp' (f:=fun y => ((s:ℝ),y)) (continuous_const.prodMk continuous_id).continuousOn
      (fun y hy => ⟨s.property,hy⟩)
  choose v hv hfix using fun s : I => old_root (ht s s.property) (hw s s.property) (hslice s)
  let u := fun t => if h : t∈I then v ⟨t,h⟩ else 0
  have hu (t : ℝ) (h : t∈I) : u t∈Icc (H t 1) 0 ∧ H t (H t (u t))=u t := by
    have he : u t=v ⟨t,h⟩ := dif_pos h
    rw [he]
    exact ⟨hv ⟨t,h⟩,hfix ⟨t,h⟩⟩
  refine ⟨u,?_,?_⟩
  · intro t h
    have hy := hu t h
    have h1 : ContinuousOn (fun s => H s 1) I :=
      hc.comp' (f:=fun s => (s,1)) (continuous_id.prodMk continuous_const).continuousOn
        (fun s hs => ⟨hs,by norm_num [lanfordOldInterval]⟩)
    let a := fun s => max (H s 1) (u t)
    have ha : ContinuousOn a I := h1.sup continuousOn_const
    have hi (s : ℝ) (hs : s∈I) : a s∈Icc (H s 1) 0 :=
      ⟨le_max_left _ _,max_le (hw s hs).2.1 hy.1.2⟩
    have hi' (s : ℝ) (hs : s∈I) : a s∈lanfordOldInterval :=
      ⟨(hw s hs).1.le.trans (hi s hs).1,(hi s hs).2.trans zero_le_one⟩
    have hb : ContinuousOn (fun s => H s (a s)) I :=
      hc.comp' (f:=fun s => (s,a s)) (continuousOn_id.prodMk ha) (fun s hs => ⟨hs,hi' s hs⟩)
    have hc' : ContinuousOn (fun s => clampedReturn (H s) (u t)) I := by
      apply hc.comp' (f:=fun s => (s,H s (a s))) (continuousOn_id.prodMk hb)
      intro s hs
      have ho := old_inner (ht s hs) (hw s hs) (hi s hs)
      exact ⟨hs,(by norm_num : (-1:ℝ)≤0).trans ho.1.le,ho.2⟩
    have hEq : clampedReturn (H t) (u t)=u t := by
      rw [clampedReturn,max_eq_right hy.1.1,hy.2]
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp (hc' t h) ε hε,self_mem_nhdsWithin] with s hs hsI
    rw [Real.dist_eq]
    have he : dist (clampedReturn (H s) (u t)) (clampedReturn (H t) (u t))<ε := hs
    rw [Real.dist_eq,hEq] at he
    exact (old_residual_controls_root (ht s hsI) (hw s hsI) (hu s hsI).1 (hu s hsI).2 hy.1.2).trans_lt he
  · intro t h
    obtain ⟨hu',he⟩ := hu t h
    refine ⟨hu',he,?_,?_⟩
    · have h2 : IsPeriodicPt (H t) 2 (u t) := by
        change ((H t)^[2]) (u t)=u t
        rw [iterate_succ_apply',iterate_one]
        exact he
      have h0 := h2.minimalPeriod_pos (by decide : 0<2)
      have hle := h2.minimalPeriod_le (by decide : 0<2)
      by_contra hh
      have h1 : minimalPeriod (H t) (u t)=1 := by omega
      have he1 := isPeriodicPt_minimalPeriod (H t) (u t)
      rw [h1] at he1
      change ((H t)^[1]) (u t)=u t at he1
      rw [iterate_one] at he1
      exact (old_inner (ht t h) (hw t h) hu').1.not_ge (he1.trans_le hu'.2)
    · intro x hx hxfix
      have h0 := old_residual_controls_root (ht t h) (hw t h) hx hxfix hu'.2
      rw [clampedReturn,max_eq_right hu'.1,he,sub_self,abs_zero] at h0
      exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)

#print axioms old_inner
#print axioms continuous_old_two_cycle
end
end FeigenbaumTangency.LanfordFlipBox
