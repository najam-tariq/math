import Witness.OuterFlipMarks
import Witness.LanfordNeutralScaleLift

namespace FeigenbaumTangency.LanfordFlipBox
open Set Filter Function
open scoped Topology
noncomputable section

theorem NegativeMark.twice_deriv {F : ℝ→ℝ} {x L M C : ℝ}
    (hx : NegativeMark F x) (ht : OldTipControl F L M)
    (h : CurvatureCap F (Ioo (-1:ℝ) 1) C) :
    HasDerivAt (F^[2]) (deriv F (F x)*deriv F x) x := by
  have hx' : x∈Ioo (-1:ℝ) 1 := ⟨hx.1.1,hx.1.2.trans zero_lt_one⟩
  have hd := (h x hx').1.hasDerivAt
  rcases hx.2.1.2.eq_or_lt with hy|hy
  · have hz := tip_max_deriv ht hx' hy
    rw [hz,mul_zero]
    rw [hz] at hd
    apply hasDerivAt_iff_tendsto_slope.mpr
    have hbound := hd.tendsto_slope.abs.const_mul L
    rw [abs_zero,mul_zero] at hbound
    apply squeeze_zero_norm' _ hbound
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hx'.1 hx'.2),
      mem_nhdsWithin_of_mem_nhds (hd.continuousAt.tendsto.eventually (lt_mem_nhds hx.2.1.1))] with y hi hp
    have hle : F y≤1 := by
      rw [ht.eq_abs hi]
      exact (ht.decreasing (by norm_num) ⟨abs_nonneg _,abs_le.mpr hi⟩ (abs_nonneg _)).trans_eq ht.tip
    have hLip := ht.lipschitz (F y) ⟨(by norm_num : (-1:ℝ)≤0).trans hp.le,hle⟩
      (F x) ⟨(by norm_num : (-1:ℝ)≤0).trans hx.2.1.1.le,hx.2.1.2⟩
    rw [Real.norm_eq_abs,slope_def_field,slope_def_field,abs_div,abs_div,←mul_div_assoc]
    exact div_le_div_of_nonneg_right hLip (abs_nonneg _)
  · exact (h (F x) ⟨(by norm_num : (-1:ℝ)<0).trans hx.2.1.1,hy⟩).1.hasDerivAt.comp x hd

#print axioms NegativeMark.twice_deriv
end
end FeigenbaumTangency.LanfordFlipBox
