import NT.DynamicalSystems.SpatialUniversality.AffineShape

namespace FeigenbaumSpatial
open Set Filter Function
open scoped Topology
noncomputable section

def peakComponent (f : ℝ → ℝ) :=
  connectedComponentIn (Ioo 0 1 ∩ {y | |deriv f y|<1}) (1/2)

variable {a : ℝ} {F : ℝ→ℝ}

theorem tip_slope (h : LinearModel a F) {x : ℝ} (hx : x∈Ioo (-a) a) :
    deriv F x= -2*x/a := by
  have he : F =ᶠ[𝓝 x] fun z => 1-z^2/a :=
    (eventually_mem_set.mpr (Icc_mem_nhds hx.1 hx.2)).mono fun z hz => h.tip z hz
  rw [he.deriv_eq]
  refine ((hasDerivAt_const x (1:ℝ)).sub (((hasDerivAt_id x).pow 2).div_const a)).deriv.trans ?_
  simp only [id_eq]
  ring

theorem physical_fences (h : LinearModel a F) :
    StrictConcaveOn ℝ (peakComponent (shape a F)) (shape a F) := by
  let f := shape a F
  let S := peakComponent f
  have hp := h.a_pos
  have hOrd : OrdConnected S := isPreconnected_connectedComponentIn.ordConnected
  have hpeak : (1/2:ℝ)∈S := by
    have hz : deriv f (1/2)=0 := by
      rw [show f=shape a F from rfl,(shape_deriv h _).deriv,
        show old a (1/2)=0 by unfold old; ring,tip_slope h ⟨neg_lt_zero.mpr hp,hp⟩]
      ring
    exact mem_connectedComponentIn ⟨by norm_num,by change |deriv f (1/2)|<1; rw [hz,abs_zero]; norm_num⟩
  have hs : 1<2+2*a := by linarith
  have hL : 1≤deriv f (coord a (-a)) := by
    rw [show f=shape a F from rfl,(shape_deriv h _).deriv,old_coord hp,h.slopes.1.deriv,
      le_div_iff₀ (by positivity)]
    linarith
  have hR : deriv f (coord a a)≤ -1 := by
    rw [show f=shape a F from rfl,(shape_deriv h _).deriv,old_coord hp,div_le_iff₀ (by positivity)]
    have hd := h.gap_bound a ⟨le_rfl,by linarith only [h.a_upper]⟩
    linarith only [mul_le_mul_of_nonneg_right hd (zero_le_one.trans hs.le),hp]
  have hSub (y : ℝ) (hy : y∈S) : old a y∈Ioo (-a) a := by
    have hl := (coord_increases hp (neg_lt_zero.mpr hp)).trans_eq (coord_zero hp)
    have hr := (coord_zero hp).symm.trans_lt (coord_increases hp hp)
    constructor
    · have hlt : coord a (-a)<y := by
        by_contra! hh
        have hb := hOrd.out hy hpeak ⟨hh,hl.le⟩
        exact (not_lt_of_ge (hL.trans (le_abs_self _))) ((connectedComponentIn_subset _ _ hb).2)
      exact (old_coord hp _).symm.trans_lt (old_increases hp hlt)
    · have hlt : y<coord a a := by
        by_contra! hh
        have hb := hOrd.out hpeak hy ⟨hr.le,hh⟩
        exact (abs_lt.mp ((connectedComponentIn_subset _ _ hb).2)).1.not_ge hR
      exact (old_increases hp hlt).trans_eq (old_coord hp _)
  apply StrictAntiOn.strictConcaveOn_of_deriv hOrd.convex
    (shape_hump h).smooth.continuous.continuousOn
  intro x hx y hy hxy
  rw [(shape_deriv h _).deriv,(shape_deriv h _).deriv,tip_slope h (hSub x (interior_subset hx)),
    tip_slope h (hSub y (interior_subset hy))]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right
    (div_lt_div_of_pos_right (mul_lt_mul_of_neg_left (old_increases hp hxy) (by norm_num)) hp)
    (by positivity)) (by positivity)

#print axioms tip_slope
#print axioms physical_fences

end
end FeigenbaumSpatial
