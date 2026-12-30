import Witness.LanfordStrictSlope

namespace FeigenbaumTangency.LanfordFlipBox
open Set Function Filter
open scoped Topology
noncomputable section

variable {g : ℝ→ℝ} {r x y : ℝ}

/-- Integrate the strict chord inequality by subtracting a quadratic
whose derivative is the chord. This avoids an integral normalization. -/
theorem StrictSlope.chord (H : StrictSlope g r)
    (hx : x∈Ioc (0:ℝ) r) (hy : y∈Ioc (0:ℝ) r) (hlt : x<y) :
    g y-g x<(deriv g x+deriv g y)/2*(y-x) := by
  let A := (deriv g y-deriv g x)/(y-x)
  let Q := fun t => g t-(deriv g x*(t-x)+A/2*(t-x)^2)
  have sub : Icc x y⊆Icc 0 r := Icc_subset_Icc hx.1.le hy.2
  have hD (t : ℝ) (ht : t∈Icc x y) :
      HasDerivAt Q (deriv g t-(deriv g x+A*(t-x))) t := by
    have hi := (hasDerivAt_id t).sub_const x
    have hg := (H.regular t (sub ht)).differentiableAt.hasDerivAt
    convert hg.sub ((hi.const_mul (deriv g x)).add ((hi.pow 2).const_mul (A/2))) using 1
    simp; ring
  have hdec : StrictAntiOn Q (Icc x y) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc x y)
      (fun t ht => (hD t ht).continuousAt.continuousWithinAt)
    intro t ht
    rw [(hD t (interior_subset ht)).deriv]
    rw [interior_Icc] at ht
    have hh := H.convex.slope_strict_mono_adjacent (Ioc_subset_Icc_self hx)
      (Ioc_subset_Icc_self hy) ht.1 ht.2
    have hp := (div_lt_div_iff₀ (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)).mp hh
    rw [sub_neg,←sub_lt_iff_lt_add',show A*(t-x)=(deriv g y-deriv g x)*(t-x)/(y-x)
      by unfold A; ring,lt_div_iff₀ (sub_pos.mpr hlt)]
    linarith only [hp]
  have he := hdec (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt
  have hA : A*(y-x)=deriv g y-deriv g x := div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'
  unfold Q at he
  linarith only [he,congrArg (fun t => t*(y-x)) hA]

private theorem pos_pair (H : StrictSlope g r)
    (hx : x∈Ioc (0:ℝ) r) (hy : y∈Ioc (0:ℝ) r) (hlt : x<y) :
    deriv g x*deriv g y*(x-y)^2<(g x-g y)^2 := by
  have hmean := H.chord hx hy hlt
  have hneg := mul_neg_of_neg_of_pos
    (div_neg_of_neg_of_pos (add_neg (H.negative x hx) (H.negative y hy)) (by norm_num : (0:ℝ)<2))
    (sub_pos.mpr hlt)
  have hsq := mul_pos (sub_pos.mpr hmean) (neg_pos.mpr (add_neg (hmean.trans hneg) hneg))
  have hgap := sq_nonneg ((deriv g x-deriv g y)*(x-y))
  linarith only [hsq,hgap]

theorem StrictSlope.compare (H : StrictSlope g r)
    (hx : |x|≤r) (hy : |y|≤r) (hne : x≠y) (hs : 0 ∉ uIcc x y) :
    0<deriv g x*deriv g y ∧ deriv g x*deriv g y*(x-y)^2<(g x-g y)^2 := by
  have hp (u v : ℝ) (hu : u∈Ioc (0:ℝ) r) (hv : v∈Ioc (0:ℝ) r) (h : u≠v) :
      0<deriv g u*deriv g v ∧ deriv g u*deriv g v*(u-v)^2<(g u-g v)^2 := by
    refine ⟨mul_pos_of_neg_of_neg (H.negative u hu) (H.negative v hv),?_⟩
    rcases h.lt_or_gt with h|h
    · exact pos_pair H hu hv h
    · rw [mul_comm (deriv g u),show (u-v)^2=(v-u)^2 by ring,show (g u-g v)^2=(g v-g u)^2 by ring]
      exact pos_pair H hv hu h
  rcases le_or_gt x 0 with h|h
  · have hy0 : y<0 := lt_of_not_ge fun e => hs (mem_uIcc.mpr (.inl ⟨h,e⟩))
    have hx0 : x<0 := lt_of_not_ge fun e => hs (mem_uIcc.mpr (.inr ⟨hy0.le,e⟩))
    have hh := hp (-x) (-y) ⟨neg_pos.mpr hx0,by rwa [abs_of_neg hx0] at hx⟩
      ⟨neg_pos.mpr hy0,by rwa [abs_of_neg hy0] at hy⟩ (neg_injective.ne hne)
    rwa [even_derivative_odd H.even,even_derivative_odd H.even,neg_mul_neg,H.even,H.even,
      show -x- -y= -(x-y) by ring,neg_sq] at hh
  · have hy0 : 0<y := lt_of_not_ge fun e => hs (mem_uIcc.mpr (.inr ⟨e,h.le⟩))
    exact hp x y ⟨h,by rwa [abs_of_pos h] at hx⟩ ⟨hy0,by rwa [abs_of_pos hy0] at hy⟩ hne

#print axioms StrictSlope.chord
#print axioms StrictSlope.compare
end
end FeigenbaumTangency.LanfordFlipBox
