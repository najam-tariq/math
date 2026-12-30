import Witness.OuterFlipTransfer
import Witness.FlipOldBranch
import Mathlib.Analysis.Calculus.LocalExtr.Basic

namespace FeigenbaumTangency.LanfordFlipBox
open Set Filter Function
open scoped Topology
noncomputable section

/-- Recover a uniform slope bound up to each end by bringing an
interior evaluation point close to a possible limiting endpoint. -/
theorem MovingSpace.slope_bound {F : ℕ→ℝ→ℝ} {H : ℝ→ℝ} {a b M L K : ℝ}
    (h : MovingSpace F H) (hc : ∀ᶠ n in atTop, CurvatureCap (F n) (Ioo (-1:ℝ) 1) M)
    (hab : a<b) (hsub : Ioo a b⊆Ioo (-1:ℝ) 1) (hn : ∀ x∈Ioo a b, x≠0)
    (hL : ∀ x∈Ioo a b, |deriv H x|<L) (hK : L<K) :
    ∀ᶠ n in atTop, ∀ x∈Ioo a b, |deriv (F n) x|<K := by
  suffices he : ∀ᶠ n in atTop, ∀ x∈Icc a b, x∈Ioo a b → |deriv (F n) x|<K from
    he.mono (fun _ hi x hx => hi x (Ioo_subset_Icc_self hx) hx)
  apply compact_eventual_test isCompact_Icc
  intro x hx ns xs hns hxs
  have h0 : M*|x-x|<K-L := by simpa using sub_pos.mpr hK
  have hi : ∀ᶠ y in 𝓝 x, M*|x-y|<K-L :=
    (show ContinuousAt (fun y => M*|x-y|) x by fun_prop).tendsto.eventually (gt_mem_nhds h0)
  rw [←closure_Ioo hab.ne] at hx
  obtain ⟨y,hnear,hy⟩ := mem_closure_iff.mp hx _ isOpen_interior (mem_interior_iff_mem_nhds.mpr hi)
  have hy' : M*|x-y|<K-L := by have hmem := interior_subset hnear; exact hmem
  have hdist := ((tendsto_nhdsWithin_iff.mp hxs).1.sub_const y).abs.const_mul M
  have hd := (h y (hsub hy) (hn y hy) ns (fun _ => y) hns tendsto_const_nhds).2.abs
  filter_upwards [hns.eventually hc,hd.eventually (gt_mem_nhds (hL y hy)),
    hdist.eventually (gt_mem_nhds hy')] with j hj h1 h2 hxi
  have he := hj.lip (convex_Ioo _ _) (hsub hy) (hsub hxi)
  have hh := abs_sub_le (deriv (F (ns j)) (xs j)) (deriv (F (ns j)) y) 0
  rw [sub_zero,sub_zero] at hh
  exact hh.trans_lt
    ((add_lt_add (he.trans_lt h2) h1).trans_eq (sub_add_cancel _ _))

variable {F : ℝ→ℝ} {L M x : ℝ}

private theorem mark_anti (h : OldTipControl F L M) (u v : ℝ) (hu : u∈Ioo (-1:ℝ) 0) (hv : v∈Ioo (-1:ℝ) 0)
      (hU : F u∈Ioc (0:ℝ) 1) (hV : F v∈Ioc (0:ℝ) 1) (huv : u≤v) : F (F v)≤F (F u) := by
    apply h.decreasing (Ioc_subset_Icc_self hU) (Ioc_subset_Icc_self hV)
    rw [←h.even u ⟨hu.1.le,hu.2.le.trans zero_le_one⟩,
      ←h.even v ⟨hv.1.le,hv.2.le.trans zero_le_one⟩]
    exact h.decreasing ⟨neg_nonneg.mpr hv.2.le,by linarith only [hv.1]⟩
      ⟨neg_nonneg.mpr hu.2.le,by linarith only [hu.1]⟩ (neg_le_neg huv)

def NegativeMark (F : ℝ→ℝ) (x : ℝ) : Prop :=
  x∈Ioo (-1:ℝ) 0 ∧ F x∈Ioc (0:ℝ) 1 ∧ F (F x)=x

theorem NegativeMark.unique {y : ℝ} (hx : NegativeMark F x) (hy : NegativeMark F y)
    (h : OldTipControl F L M) : x=y := by
  rcases le_total x y with hxy|hyx
  · have he := mark_anti h x y hx.1 hy.1 hx.2.1 hy.2.1 hxy
    rw [hx.2.2,hy.2.2] at he
    exact le_antisymm hxy he
  · have he := mark_anti h y x hy.1 hx.1 hy.2.1 hx.2.1 hyx
    rw [hx.2.2,hy.2.2] at he
    exact le_antisymm he hyx

theorem OuterStrip.at_mark {b : Bool} (hs : OuterStrip b F)
    (h : OldTipControl F L M) (hx : x∈Ioo (-1:ℝ) 0)
    (hy : F x∈Ioc (0:ℝ) 1) (hf : F (F x)=x) :
    -(1:ℝ)/5<x ∧ F x∈Ioo (0:ℝ) 1 ∧ OuterSign b (deriv F (F x)*deriv F x) := by
  obtain ⟨l,r,hl,hlr,hr,hfl,hfr,hbox⟩ := hs
  have hl' := (by norm_num : (-1:ℝ)< -1/5).trans_le hl
  have hxl : l<x := by
    by_contra! hh
    have he := mark_anti h x l hx ⟨hl',hlr.trans hr⟩ hy
      (Ioo_subset_Ioc_self (hbox l (left_mem_Icc.mpr hlr.le)).1) hh
    exact hh.not_gt (hfl.trans_le (he.trans_eq hf))
  refine ⟨hl.trans_lt hxl,hbox x ⟨hxl.le,?_⟩⟩
  · by_contra! hh
    have he := mark_anti h r x ⟨hl'.trans hlr,hr⟩ hx
      (Ioo_subset_Ioc_self (hbox r (right_mem_Icc.mpr hlr.le)).1) hy hh.le
    exact hh.not_ge (hf.symm.le.trans (he.trans hfr.le))

theorem tip_max_deriv (h : OldTipControl F L M) (hx : x∈Ioo (-1:ℝ) 1) (hy : F x=1) :
    deriv F x=0 := by
  have hm : IsLocalMax F x := by
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hi
    change F y≤F x
    rw [hy,h.eq_abs hi]
    exact (h.decreasing (by norm_num) ⟨abs_nonneg _,abs_le.mpr hi⟩ (abs_nonneg _)).trans_eq h.tip
  exact hm.deriv_eq_zero

theorem edge_at_mark (h : OldTipControl F L M) (hx : NegativeMark F x)
    (he : -(1:ℝ)/100<F 1)
    (ha : ∀ z∈Ioo (-(1:ℝ)/100) 0, |deriv F z|<3/20)
    (hb : ∀ z∈Ioo (0:ℝ) 1, |deriv F z|<6) : -1<deriv F (F x)*deriv F x := by
  rcases hx.2.1.2.eq_or_lt with hy|hy
  · rw [tip_max_deriv h ⟨hx.1.1,hx.1.2.trans zero_lt_one⟩ hy,mul_zero]
    norm_num
  have hl := h.decreasing (Ioc_subset_Icc_self hx.2.1) (by norm_num) hx.2.1.2
  rw [hx.2.2] at hl
  have hh := mul_le_mul (hb (F x) ⟨hx.2.1.1,hy⟩).le
    (ha x ⟨he.trans_le hl,hx.1.2⟩).le (abs_nonneg _) (by norm_num)
  rw [←abs_mul] at hh
  linarith only [(abs_le.mp hh).1]

#print axioms NegativeMark.unique
#print axioms edge_at_mark
#print axioms MovingSpace.slope_bound
#print axioms OuterStrip.at_mark
#print axioms tip_max_deriv
end
end FeigenbaumTangency.LanfordFlipBox
