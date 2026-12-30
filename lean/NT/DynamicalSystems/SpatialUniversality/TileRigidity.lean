import NT.DynamicalSystems.SpatialUniversality.TilePrimitive
import NT.DynamicalSystems.SpatialUniversality.Statement

namespace FeigenbaumSpatial
open Set Filter Function
open scoped Topology
noncomputable section

variable {a q : ℝ} {D : ℝ→ℝ}

theorem transition_contracts (ha : ScaleRange a) {x y : ℝ}
    (hx : x∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) :
    |transition a x-transition a y|≤(1/2)*|x-y| := by
  have he : transition a x-transition a y= -a*(x+y)*(x-y) := by unfold transition; ring
  rw [he,abs_mul,abs_mul,abs_neg,abs_of_pos ha.pos,abs_of_nonneg (add_nonneg hx.1 hy.1)]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  nlinarith only [mul_le_mul_of_nonneg_left (add_le_add hx.2 hy.2) ha.pos.le,ha.2]

/-- Pull any nonnegative right slope back by one tile. The endpoints
of the pullback cannot be stationary, by the prescribed bridge. -/
theorem TileSlope.pull (h : TileSlope a D) (ha : ScaleRange a) {x : ℝ}
    (hx : x∈Ioc (0:ℝ) 1) (hd : 0≤D x) :
    ∃ y∈Ioc (0:ℝ) 1, transition a y=x ∧ 0≤D y := by
  have hp := ha.pos
  have hL : 1-a<x := by
    by_contra! hle
    rcases le_total x a with hxa|hxa
    · rw [h.tip x hxa] at hd
      exact hd.not_gt (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hx.1) hp)
    · have hi : x∈Icc a (1-a) := ⟨hxa,hle⟩
      rw [h.gap x hi] at hd
      linarith only [hd,bridge_decrease ha x hi]
  have hR : x<1 := by
    apply lt_of_le_of_ne hx.2
    rintro rfl
    rw [h.endSlope] at hd
    exact hd.not_gt (div_neg_of_neg_of_pos (by norm_num) hp)
  have hc : Continuous (transition a) := by unfold transition; fun_prop
  obtain ⟨y,hy,he⟩ := intermediate_value_Ioo' zero_le_one hc.continuousOn
    (show x∈Ioo (transition a 1) (transition a 0) by simpa [transition] using And.intro hL hR)
  have hi := Ioo_subset_Ioc_self hy
  rw [←he,h.chain y hi] at hd
  rw [le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) hy.1),zero_mul] at hd
  exact ⟨y,hi,he,hd⟩

theorem TileSlope.negative (h : TileSlope a D) (ha : ScaleRange a)
    (hq : q∈Icc (0:ℝ) 1) (hf : transition a q=q) {x : ℝ}
    (hx : x∈Ioc (0:ℝ) 1) (hne : x≠q) : D x<0 := by
  by_contra! hd
  have hdist (n : ℕ) : |x-q|≤((1:ℝ)/2)^n := by
    induction n generalizing x with
    | zero =>
      rw [pow_zero,abs_le]
      constructor <;> linarith only [hx.1,hx.2,hq.1,hq.2]
    | succ n ih =>
      obtain ⟨y,hy,he,hyD⟩ := h.pull ha hx hd
      have hyq : y≠q := fun eq => hne (he.symm.trans ((congrArg _ eq).trans hf))
      have ht := transition_contracts ha (Ioc_subset_Icc_self hy) hq
      rw [he,hf] at ht
      rw [pow_succ']
      exact ht.trans (mul_le_mul_of_nonneg_left (ih hy hyq hyD) (by norm_num))
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ)≤1/2) (by norm_num)
  exact (abs_pos.mpr (sub_ne_zero.mpr hne)).not_ge (ge_of_tendsto hlim (.of_forall hdist))

theorem TileSlope.decreasing (h : TileSlope a D) (ha : ScaleRange a) :
    StrictAntiOn (primitive D) (Icc 0 1) := by
  obtain ⟨q,hq,hfix⟩ := transition_has_fixed_point ha.pos
  have hder (x : ℝ) (hx : x∈Ioc (0:ℝ) 1) (hne : x≠q) : deriv (primitive D) x<0 :=
    (h.hasDeriv x).deriv.trans_lt (h.negative ha hq hfix hx hne)
  have hL : StrictAntiOn (primitive D) (Icc 0 q) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) h.smooth.continuous.continuousOn
    rw [interior_Icc]
    exact fun x hx => hder x ⟨hx.1,hx.2.le.trans hq.2⟩ hx.2.ne
  have hR : StrictAntiOn (primitive D) (Icc q 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) h.smooth.continuous.continuousOn
    rw [interior_Icc]
    exact fun x hx => hder x ⟨hq.1.trans_lt hx.1,hx.2.le⟩ hx.1.ne'
  rw [←Icc_union_Icc_eq_Icc hq.1 hq.2]
  exact hL.union hR (isGreatest_Icc hq.1) (isLeast_Icc hq.2)

theorem TileSlope.archived (h : TileSlope a D) (ha : ScaleRange a) :
    ArchivedCore a (primitive D) := by
  have hp := ha.pos
  have h0 : primitive D 0=1 := by simp [primitive]
  have h1 := h.tile ha 0 (by norm_num)
  rw [h0,mul_one,show transition a 0=1 by simp [transition]] at h1
  have he (x : ℝ) (hx : x∈core a) : |x|≤1 :=
    abs_le.mpr ⟨(by linarith only [ha.2] : (-1:ℝ)≤ -a).trans hx.1,hx.2⟩
  refine ⟨hp,ha.2,fun _ hx => h.parabola ha hx.2,h.tile ha,?_,
    h.smooth.continuous.continuousOn,fun x _ => (h.hasDeriv x).differentiableAt⟩
  intro x hx
  have hSym : primitive D x=primitive D |x| := by
    rcases le_total 0 x with h'|h'
    · rw [abs_of_nonneg h']
    · rw [abs_of_nonpos h',h.parabola ha (h'.trans hp.le),
        h.parabola ha (neg_le.mp hx.1),neg_sq]
  rw [hSym]
  have hi : |x|∈Icc (0:ℝ) 1 := ⟨abs_nonneg _,he x hx⟩
  exact ⟨h1.symm.le.trans ((h.decreasing ha).antitoneOn hi (by norm_num) hi.2),
    ((h.decreasing ha).antitoneOn (by norm_num) hi hi.1).trans_eq h0⟩

#print axioms transition_contracts
#print axioms TileSlope.negative
#print axioms TileSlope.decreasing
#print axioms TileSlope.archived

end
end FeigenbaumSpatial
