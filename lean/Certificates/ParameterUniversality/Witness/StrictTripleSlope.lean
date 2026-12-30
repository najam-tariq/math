import Witness.StrictSecantProduct

namespace FeigenbaumTangency.LanfordFlipBox
open Set Function Filter
open scoped Topology
noncomputable section

def spacing (x z y : ℝ) := (|x-z|+|z-y|)/(|x-z| * |z-y|)

theorem spacing_symm (x z y : ℝ) : spacing y z x=spacing x z y := by
  unfold spacing
  rw [abs_sub_comm y z,abs_sub_comm z x,add_comm,mul_comm]

theorem spacing_pos {x y z : ℝ} (h : z∈uIoo x y) : 0<spacing x z y := by
  have hx : x≠z := by intro e; subst x; simp [uIoo] at h; exact h.1.not_ge h.2.le
  have hy : z≠y := by intro e; subst y; simp [uIoo] at h; exact h.1.not_ge h.2.le
  have h1 := abs_pos.mpr (sub_ne_zero.mpr hx)
  have h2 := abs_pos.mpr (sub_ne_zero.mpr hy)
  exact div_pos (add_pos h1 h2) (mul_pos h1 h2)

private theorem harmonic {h k A B d : ℝ}
    (hh : 0<h) (hk : 0<k) (ha : 0<A) (hb : 0<B)
    (he : k^2*A + h^2*B < d*h*k*(h+k)) :
    (h+k)/(h*k) < d*((A+B)/(A*B)) := by
  rw [←mul_div_assoc,div_lt_div_iff₀ (mul_pos hh hk) (mul_pos ha hb)]
  apply lt_of_mul_lt_mul_left _ (add_pos hh hk).le
  linarith only [mul_lt_mul_of_pos_right he (add_pos ha hb),sq_nonneg (k*A-h*B)]

variable {g : ℝ→ℝ} {r x y z : ℝ}

/-- Compare the two chords simultaneously, by moving their outer
endpoints with the same fractional speed away from z. -/
theorem StrictSlope.weighted_chords (H : StrictSlope g r)
    (hx : x∈Ioc (0:ℝ) r) (hy : y∈Ioc (0:ℝ) r) (hz : z∈Ioo x y) :
    (y-z)^2*(g x-g z)+(z-x)^2*(g z-g y)< -deriv g z*(z-x)*(y-z)*((z-x)+(y-z)) := by
  let h := z-x
  let k := y-z
  have hh : 0<h := sub_pos.mpr hz.1
  have hk : 0<k := sub_pos.mpr hz.2
  let L := fun t => z-t*h
  let R := fun t => z+t*k
  let C := -deriv g z*h*k*(h+k)
  let Q := fun t => k^2*(g (L t)-g z)+h^2*(g z-g (R t))-t*C
  have hL (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : L t∈Icc (0:ℝ) r := by
    unfold L h
    constructor <;> nlinarith only [ht.1,ht.2,hx.1,hz.1,hz.2,hy.2]
  have hR (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : R t∈Icc (0:ℝ) r := by
    unfold R k
    constructor <;> nlinarith only [ht.1,ht.2,hx.1,hz.1,hz.2,hy.2]
  have hD (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      HasDerivAt Q (k^2*(deriv g (L t)*(-h))+h^2*(-(deriv g (R t)*k))-C) t := by
    have hl : HasDerivAt L (-h) t := by simpa using (((hasDerivAt_id t).mul_const h).const_sub z)
    have hr : HasDerivAt R k t := by simpa only [one_mul] using (((hasDerivAt_id t).mul_const k).const_add z)
    have h1 := (H.regular _ (hL t ht)).differentiableAt.hasDerivAt.comp t hl
    have h2 := (H.regular _ (hR t ht)).differentiableAt.hasDerivAt.comp t hr
    have h3 : HasDerivAt (fun s => s*C) C t := by simpa using (hasDerivAt_id t).mul_const C
    exact (((h1.sub_const (g z)).const_mul (k^2)).add
      ((h2.const_sub (g z)).const_mul (h^2))).sub h3
  have hanti : StrictAntiOn Q (Icc (0:ℝ) 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun t ht => (hD t ht).continuousAt.continuousWithinAt)
    intro t ht
    have ht' := interior_subset ht
    rw [(hD t ht').deriv]
    rw [interior_Icc] at ht
    have hl : L t<z := sub_lt_self _ (mul_pos ht.1 hh)
    have hr : z<R t := lt_add_of_pos_right _ (mul_pos ht.1 hk)
    have hcv := H.convex.slope_strict_mono_adjacent (hL t ht') (hR t ht') hl hr
    have he := (div_lt_div_iff₀ (sub_pos.mpr hl) (sub_pos.mpr hr)).mp hcv
    rw [show R t-z=t*k by unfold R; ring,show z-L t=t*h by unfold L; ring] at he
    have hcomp : deriv g z*(h+k)<deriv g (L t)*k+deriv g (R t)*h := by
      apply lt_of_mul_lt_mul_left _ ht.1.le
      linarith only [he]
    unfold C
    linarith only [mul_lt_mul_of_pos_right hcomp (mul_pos hh hk)]
  have he := hanti (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one
  simp only [Q,L,R,h,k,zero_mul,one_mul,sub_zero,add_zero,sub_self,mul_zero,C] at he
  rw [show z-(z-x)=x by ring,show z+(y-z)=y by ring] at he
  exact sub_neg.mp he

private theorem ordered_triple (H : StrictSlope g r)
    (hx : x∈Ioc (0:ℝ) r) (hy : y∈Ioc (0:ℝ) r) (hz : z∈Ioo x y) :
    g z∈uIoo (g x) (g y) ∧ spacing x z y < |deriv g z| * spacing (g x) (g z) (g y) := by
  have ht : StrictAntiOn g (Icc x y) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun u hu => (H.regular _ ⟨hx.1.le.trans hu.1,hu.2.trans hy.2⟩).continuousAt.continuousWithinAt)
    intro u hu
    have h := interior_subset hu
    exact H.negative u ⟨hx.1.trans_le h.1,h.2.trans hy.2⟩
  have he := hz.1.trans hz.2
  have hxz := ht (left_mem_Icc.mpr he.le) (Ioo_subset_Icc_self hz) hz.1
  have hzy := ht (Ioo_subset_Icc_self hz) (right_mem_Icc.mpr he.le) hz.2
  refine ⟨mem_uIoo_of_gt hzy hxz,?_⟩
  unfold spacing
  rw [abs_sub_comm x z,abs_sub_comm z y,abs_of_pos (sub_pos.mpr hz.1),
    abs_of_pos (sub_pos.mpr hz.2),abs_of_pos (sub_pos.mpr hxz),abs_of_pos (sub_pos.mpr hzy),
    abs_of_neg (H.negative z ⟨hx.1.trans hz.1,hz.2.le.trans hy.2⟩)]
  exact harmonic (sub_pos.mpr hz.1) (sub_pos.mpr hz.2) (sub_pos.mpr hxz) (sub_pos.mpr hzy)
    (H.weighted_chords hx hy hz)

private theorem positive_triple (H : StrictSlope g r)
    (hx : x∈Ioc (0:ℝ) r) (hy : y∈Ioc (0:ℝ) r) (hz : z∈uIoo x y) :
    g z∈uIoo (g x) (g y) ∧ spacing x z y < |deriv g z| * spacing (g x) (g z) (g y) := by
  rcases le_total x y with h|h
  · rw [uIoo_of_le h] at hz
    exact ordered_triple H hx hy hz
  · rw [uIoo_of_ge h] at hz
    rw [uIoo_comm,spacing_symm y z x,spacing_symm (g y) (g z) (g x)]
    exact ordered_triple H hy hx hz

theorem StrictSlope.triple (H : StrictSlope g r)
    (hx : |x|≤r) (hy : |y|≤r) (hs : 0 ∉ uIcc x y) (hz : z∈uIoo x y) :
    g z∈uIoo (g x) (g y) ∧ spacing x z y < |deriv g z| * spacing (g x) (g z) (g y) := by
  rcases le_or_gt x 0 with h|h
  · have hy0 : y<0 := lt_of_not_ge fun e => hs (mem_uIcc.mpr (.inl ⟨h,e⟩))
    have hx0 : x<0 := lt_of_not_ge fun e => hs (mem_uIcc.mpr (.inr ⟨hy0.le,e⟩))
    have hz' : -z∈uIoo (-x) (-y) := by
      rcases le_total x y with hh|hh
      · rw [uIoo_of_le hh] at hz
        exact mem_uIoo_of_gt (neg_lt_neg hz.2) (neg_lt_neg hz.1)
      · rw [uIoo_of_ge hh] at hz
        exact mem_uIoo_of_lt (neg_lt_neg hz.2) (neg_lt_neg hz.1)
    have hsp : spacing (-x) (-z) (-y)=spacing x z y := by
      unfold spacing
      rw [show -x- -z= -(x-z) by ring,show -z- -y= -(z-y) by ring,abs_neg,abs_neg]
    have hh := positive_triple H (x:= -x) (y:= -y)
      ⟨neg_pos.mpr hx0,by rwa [abs_of_neg hx0] at hx⟩
      ⟨neg_pos.mpr hy0,by rwa [abs_of_neg hy0] at hy⟩ hz'
    rwa [H.even,H.even,H.even,hsp,even_derivative_odd H.even,abs_neg] at hh
  · have hy0 : 0<y := lt_of_not_ge fun e => hs (mem_uIcc.mpr (.inr ⟨e,h.le⟩))
    exact positive_triple H ⟨h,by rwa [abs_of_pos h] at hx⟩ ⟨hy0,by rwa [abs_of_pos hy0] at hy⟩ hz

#print axioms StrictSlope.weighted_chords
#print axioms StrictSlope.triple
end
end FeigenbaumTangency.LanfordFlipBox
