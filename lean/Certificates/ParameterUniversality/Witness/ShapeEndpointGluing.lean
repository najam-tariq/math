import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic

namespace FeigenbaumTangency

open Set Filter Function
open scoped Topology
noncomputable section

/-- All finite derivatives, without requiring analyticity. -/
abbrev shapeSmoothOrder : WithTop ℕ∞ := (⊤ : ℕ∞)

/-- An increasing smooth switch, constant outside the transition
interval. -/
def shapeRamp (a b x : ℝ) : ℝ := Real.smoothTransition ((x-a)/(b-a))

theorem shapeRamp_smooth (a b : ℝ) : ContDiff ℝ shapeSmoothOrder (shapeRamp a b) := by
  unfold shapeRamp
  exact (Real.smoothTransition.contDiff (n:=⊤)).comp
    ((contDiff_id.sub (contDiff_const (c:=a))).div_const (b-a))

theorem shapeRamp_zero {a b x : ℝ} (h : a < b) (hx : x ≤ a) : shapeRamp a b x=0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx)
    (sub_pos.mpr h).le)

theorem shapeRamp_one {a b x : ℝ} (h : a < b) (hx : b ≤ x) : shapeRamp a b x=1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.mpr h)).mpr (sub_le_sub_right hx _))

theorem shapeRamp_mem (a b x : ℝ) : shapeRamp a b x∈Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem shapeRamp_deriv_nonneg {a b : ℝ} (h : a < b) (x : ℝ) :
    0≤deriv (shapeRamp a b) x := by
  have hm : Monotone (shapeRamp a b) :=
    Real.smoothTransition.monotone.comp (fun x y hxy =>
      div_le_div_of_nonneg_right (sub_le_sub_right hxy _) (sub_pos.mpr h).le)
  exact hm.deriv_nonneg

/-- Interpolate the values, rather than the derivatives. With an
ordered transition collar the derivative of the switch has the
same sign as the desired monotonicity. -/
def shapeBlend (a b : ℝ) (f g : ℝ→ℝ) (x : ℝ) : ℝ :=
  f x+shapeRamp a b x*(g x-f x)

theorem shapeBlend_deriv {a b x : ℝ} {f g : ℝ→ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    deriv (shapeBlend a b f g) x=
      (1-shapeRamp a b x)*deriv f x+shapeRamp a b x*deriv g x+
        deriv (shapeRamp a b) x*(g x-f x) := by
  have hr := ((shapeRamp_smooth a b).differentiable (by simp [shapeSmoothOrder]) x).hasDerivAt
  have hh := (hf.hasDerivAt.add (hr.mul (hg.hasDerivAt.sub hf.hasDerivAt))).deriv
  change deriv (f + shapeRamp a b * (g-f)) x = _
  rw [hh]
  simp only [Pi.sub_apply]
  ring

private theorem blend_positive_deriv {a b x : ℝ} {f g : ℝ→ℝ} (hab : a < b)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hf' : 0 < deriv f x) (hg' : 0 < deriv g x) (h : f x ≤ g x) :
    0 < deriv (shapeBlend a b f g) x := by
  rw [shapeBlend_deriv hf hg]
  obtain ⟨h₀,h₁⟩ := shapeRamp_mem a b x
  have h' : 0 ≤ deriv (shapeRamp a b) x*(g x-f x) :=
    mul_nonneg (shapeRamp_deriv_nonneg hab x) (sub_nonneg.mpr h)
  by_cases he : shapeRamp a b x=0
  · rw [he,sub_zero,one_mul,zero_mul,add_zero]
    exact add_pos_of_pos_of_nonneg hf' h'
  · exact add_pos_of_pos_of_nonneg
      (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr h₁) hf'.le)
        (mul_pos (lt_of_le_of_ne h₀ (Ne.symm he)) hg')) h'

private theorem blend_negative_deriv {a b x : ℝ} {f g : ℝ→ℝ} (hab : a < b)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hf' : deriv f x < 0) (hg' : deriv g x < 0) (h : g x ≤ f x) :
    deriv (shapeBlend a b f g) x < 0 := by
  rw [shapeBlend_deriv hf hg]
  obtain ⟨h₀,h₁⟩ := shapeRamp_mem a b x
  have h' : deriv (shapeRamp a b) x*(g x-f x) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (shapeRamp_deriv_nonneg hab x) (sub_nonpos.mpr h)
  by_cases he : shapeRamp a b x=0
  · rw [he,sub_zero,one_mul,zero_mul,add_zero]
    exact add_neg_of_neg_of_nonpos hf' h'
  · exact add_neg_of_neg_of_nonpos
      (add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h₁) hf'.le)
        (mul_neg_of_pos_of_neg (lt_of_le_of_ne h₀ (Ne.symm he)) hg')) h'

private theorem blend_above_line {a b x : ℝ} {f g : ℝ→ℝ} {m : ℝ}
    (hf : m < f x) (hg : m < g x) :
    m < shapeBlend a b f g x := by
  obtain ⟨h₀,h₁⟩ := shapeRamp_mem a b x
  unfold shapeBlend
  by_cases he : shapeRamp a b x=0
  · simpa only [he,zero_mul,add_zero] using hf
  · have hh : 0 < (1-shapeRamp a b x)*(f x-m)+shapeRamp a b x*(g x-m) :=
      add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr hf.le))
        (mul_pos (lt_of_le_of_ne h₀ (Ne.symm he)) (sub_pos.mpr hg))
    linarith only [hh]

private theorem blend_smooth_at {a b x : ℝ} {f g : ℝ→ℝ}
    (hf : ContDiffAt ℝ shapeSmoothOrder f x) (hg : ContDiffAt ℝ shapeSmoothOrder g x) :
    ContDiffAt ℝ shapeSmoothOrder (shapeBlend a b f g) x :=
  hf.add ((shapeRamp_smooth a b).contDiffAt.mul (hg.sub hf))

private theorem blend_eq_first {a b x : ℝ} {f g : ℝ→ℝ} (h : a < b) (hx : x ≤ a) :
    shapeBlend a b f g x=f x := by simp [shapeBlend,shapeRamp_zero h hx]

private theorem blend_eq_second {a b x : ℝ} {f g : ℝ→ℝ} (h : a < b) (hx : b ≤ x) :
    shapeBlend a b f g x=g x := by simp [shapeBlend,shapeRamp_one h hx]

/-- The local normalized shape, with room to put the two switches
strictly outside the part that contains the retained dynamics. -/
structure AppendixAShapeCollars (f : ℝ→ℝ) (a b peak c d m : ℝ) : Prop where
  left_inside : 0 < a
  left_width : a < b
  left_peak : b < peak
  peak_right : peak < c
  right_width : c < d
  right_inside : d < 1
  line_pos : 0 < m
  smooth : ∀ x∈Icc a d, ContDiffAt ℝ shapeSmoothOrder f x
  increasing : ∀ x∈Ico a peak, 0 < deriv f x
  decreasing : ∀ x∈Ioc peak d, deriv f x < 0
  peak_value : f peak=1
  left_margin : ∀ x∈Icc a peak, m*x < f x
  right_margin : ∀ x∈Icc c d, 0 < f x

set_option maxHeartbeats 1800000 in
/-- Obtain a globally smooth physical shape with exact endpoint
values and the retained core. The left strict line bound and
derivative signs hold on the whole required intervals. -/
theorem AppendixAShapeCollars.extend {f : ℝ→ℝ} {a b peak c d m : ℝ}
    (H : AppendixAShapeCollars f a b peak c d m) :
    ∃ g : ℝ→ℝ, ContDiff ℝ shapeSmoothOrder g ∧ EqOn g f (Icc b c) ∧
      g 0=0 ∧ g 1=0 ∧ g peak=1 ∧ m < deriv g 0 ∧
      (∀ x∈Ioc 0 peak, m*x < g x) ∧
      (∀ x∈Ico 0 peak, 0 < deriv g x) ∧
      (∀ x∈Ioc peak 1, deriv g x < 0) ∧
      StrictMonoOn g (Icc 0 peak) ∧ StrictAntiOn g (Icc peak 1) ∧
      (∀ x∈Ioo 0 1, 0 < g x) ∧ (∀ x∈Icc 0 1, x≠peak → g x<1) := by
  have ha := H.left_inside
  have hab := H.left_width
  have hb := H.left_peak
  have hc := H.peak_right
  have hcd := H.right_width
  have hd := H.right_inside
  have had : a < d := hab.trans (hb.trans (hc.trans hcd))
  have hba : b≤d := (hb.trans (hc.trans hcd)).le
  have hca : a≤c := (hab.trans (hb.trans hc)).le
  let gap (x : ℝ) := f x-m*x
  have hCont : ContinuousOn f (Icc a d) := fun x hx =>
    (H.smooth x hx).continuousAt.continuousWithinAt
  have hGap : ContinuousOn gap (Icc a b) := (hCont.mono (Icc_subset_Icc_right hba)).sub
    (continuous_const.mul continuous_id).continuousOn
  obtain ⟨p,hp,hMin⟩ := isCompact_Icc.exists_isMinOn ⟨a,⟨le_rfl,hab.le⟩⟩ hGap
  obtain ⟨q,hq,hMinR⟩ := isCompact_Icc.exists_isMinOn ⟨c,⟨le_rfl,hcd.le⟩⟩
    (hCont.mono (Icc_subset_Icc_left hca))
  have hp₀ : 0 < gap p := sub_pos.mpr (H.left_margin p ⟨hp.1,hp.2.trans hb.le⟩)
  have hq₀ : 0 < f q := H.right_margin q hq
  let ℓ := m+gap p/2
  let κ := f q/2
  let L (x : ℝ) := ℓ*x
  let R (x : ℝ) := κ*(1-x)
  let fL := shapeBlend a b L f
  let g := shapeBlend c d fL R
  have hℓ : m < ℓ := lt_add_of_pos_right _ (half_pos hp₀)
  have hℓ₀ : 0 < ℓ := H.line_pos.trans hℓ
  have hκ : 0 < κ := half_pos hq₀
  have hLder (x : ℝ) : HasDerivAt L ℓ x := by
    simpa only [id_eq,mul_one] using (hasDerivAt_id x).const_mul ℓ
  have hRder (x : ℝ) : HasDerivAt R (-κ) x := by
    simpa only [id_eq,zero_sub,mul_neg,mul_one] using ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).const_mul κ
  have hLC : ContDiff ℝ shapeSmoothOrder L := contDiff_const.mul contDiff_id
  have hRC : ContDiff ℝ shapeSmoothOrder R := contDiff_const.mul (contDiff_const.sub contDiff_id)
  have hleft (x : ℝ) (hx : x ≤ a) : g x=L x := by
    dsimp only [g,fL]
    rw [blend_eq_first hcd (hx.trans hca),blend_eq_first hab hx]
  have hright (x : ℝ) (hx : d ≤ x) : g x=R x := blend_eq_second hcd hx
  have hkeep (x : ℝ) (hx : x∈Icc b c) : g x=f x := by
    dsimp only [g,fL]
    rw [blend_eq_first hcd hx.2,blend_eq_second hab hx.1]
  have hLg (x : ℝ) (hx : x<c) : g =ᶠ[𝓝 x] fL := by
    filter_upwards [gt_mem_nhds hx] with y hy
    exact blend_eq_first hcd hy.le
  have hRg (x : ℝ) (hx : b<x) : g =ᶠ[𝓝 x] shapeBlend c d f R := by
    filter_upwards [lt_mem_nhds hx] with y hy
    unfold g fL shapeBlend
    have hh := blend_eq_second (f:=L) (g:=f) hab hy.le
    exact congrArg (fun z=>z+shapeRamp c d y*(R y-z)) hh
  have hGL (x : ℝ) (hx : x<a) : g =ᶠ[𝓝 x] L := by
    filter_upwards [gt_mem_nhds hx] with y hy
    exact hleft y hy.le
  have hGR (x : ℝ) (hx : d<x) : g =ᶠ[𝓝 x] R := by
    filter_upwards [lt_mem_nhds hx] with y hy
    exact hright y hy.le
  have hSmooth : ContDiff ℝ shapeSmoothOrder g := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x<a
    · exact hLC.contDiffAt.congr_of_eventuallyEq (hGL x hx)
    by_cases hy : d<x
    · exact hRC.contDiffAt.congr_of_eventuallyEq (hGR x hy)
    exact blend_smooth_at (blend_smooth_at hLC.contDiffAt (H.smooth x
      ⟨le_of_not_gt hx,le_of_not_gt hy⟩)) hRC.contDiffAt
  have hLmargin (x : ℝ) (hx : x∈Icc a b) : L x≤f x := by
    have h := hMin hx
    change gap p≤f x-m*x at h
    have hx₁ : x≤1 := hx.2.trans (hba.trans hd.le)
    have hprod := mul_le_mul_of_nonneg_left hx₁ (half_pos hp₀).le
    dsimp only [L,ℓ]
    rw [add_mul]
    linarith only [h,hprod,hp₀]
  have hRmargin (x : ℝ) (hx : x∈Icc c d) : R x≤f x := by
    have h := hMinR hx
    have hx₀ : 0≤x := (ha.le.trans (hca.trans hx.1))
    dsimp only [R]
    exact ((mul_le_mul_of_nonneg_left (by linarith only [hx₀] : 1-x≤1) hκ.le).trans_eq (mul_one _)).trans
      ((half_lt_self hq₀).le.trans h)
  have hAbove (x : ℝ) (hx : x∈Ioc 0 peak) : m*x < g x := by
    have hxL : x<c := hx.2.trans_lt hc
    rw [(hLg x hxL).eq_of_nhds]
    by_cases hxa : x≤a
    · rw [show fL x=L x from blend_eq_first hab hxa]
      exact mul_lt_mul_of_pos_right hℓ hx.1
    · exact blend_above_line (mul_lt_mul_of_pos_right hℓ hx.1)
        (H.left_margin x ⟨le_of_not_ge hxa,hx.2⟩)
  have hInc (x : ℝ) (hx : x∈Ico 0 peak) : 0 < deriv g x := by
    by_cases hxa : x<a
    · rw [(hGL x hxa).deriv_eq,(hLder x).deriv]
      exact hℓ₀
    by_cases hxb : b<x
    · rw [(hLg x (hx.2.trans hc)).deriv_eq]
      have hh : fL =ᶠ[𝓝 x] f := by
        filter_upwards [lt_mem_nhds hxb] with y hy
        exact blend_eq_second hab hy.le
      rw [hh.deriv_eq]
      exact H.increasing _ ⟨le_of_not_gt hxa,hx.2⟩
    · rw [(hLg x (hx.2.trans hc)).deriv_eq]
      have hxx : x∈Icc a b := ⟨le_of_not_gt hxa,le_of_not_gt hxb⟩
      exact blend_positive_deriv hab (hLder x).differentiableAt
        ((H.smooth x ⟨hxx.1,hxx.2.trans hba⟩).differentiableAt (by simp [shapeSmoothOrder]))
        (by rw [(hLder x).deriv]; exact hℓ₀)
        (H.increasing x ⟨hxx.1,hx.2⟩) (hLmargin x hxx)
  have hDec (x : ℝ) (hx : x∈Ioc peak 1) : deriv g x < 0 := by
    by_cases hxd : d<x
    · rw [(hGR x hxd).deriv_eq,(hRder x).deriv]
      exact neg_lt_zero.mpr hκ
    by_cases hxc : x<c
    · rw [(hLg x hxc).deriv_eq]
      have hh : fL =ᶠ[𝓝 x] f := by
        filter_upwards [lt_mem_nhds (hb.trans hx.1)] with y hy
        exact blend_eq_second hab hy.le
      rw [hh.deriv_eq]
      exact H.decreasing x ⟨hx.1,le_of_not_gt hxd⟩
    · rw [(hRg x (hb.trans hx.1)).deriv_eq]
      have hxx : x∈Icc c d := ⟨le_of_not_gt hxc,le_of_not_gt hxd⟩
      exact blend_negative_deriv hcd
        ((H.smooth x ⟨hca.trans hxx.1,hxx.2⟩).differentiableAt (by simp [shapeSmoothOrder]))
        (hRder x).differentiableAt (H.decreasing x ⟨hx.1,hxx.2⟩)
        (by rw [(hRder x).deriv]; exact neg_lt_zero.mpr hκ)
        (hRmargin x hxx)
  have h0 : g 0=0 := by rw [hleft 0 ha.le]; simp [L]
  have h1 : g 1=0 := by rw [hright 1 hd.le]; simp [R]
  have hPeak : g peak=1 := (hkeep _ ⟨hb.le,hc.le⟩).trans H.peak_value
  have hp0 : 0<peak := ha.trans (hab.trans hb)
  have hp1 : peak<1 := hc.trans (hcd.trans hd)
  have hMon : StrictMonoOn g (Icc 0 peak) := strictMonoOn_of_deriv_pos (convex_Icc _ _)
    hSmooth.continuous.continuousOn (by rw [interior_Icc]; exact fun x hx => hInc x ⟨hx.1.le,hx.2⟩)
  have hAnti : StrictAntiOn g (Icc peak 1) := strictAntiOn_of_deriv_neg (convex_Icc _ _)
    hSmooth.continuous.continuousOn (by rw [interior_Icc]; exact fun x hx => hDec x ⟨hx.1,hx.2.le⟩)
  refine ⟨g,hSmooth,hkeep,h0,h1,hPeak,?_,hAbove,hInc,hDec,hMon,hAnti,?_,?_⟩
  · rw [(hGL 0 ha).deriv_eq,(hLder 0).deriv]
    exact hℓ
  · intro x hx
    rcases le_total x peak with h|h
    · rw [←h0]
      exact hMon ⟨le_rfl,hp0.le⟩ ⟨hx.1.le,h⟩ hx.1
    · rw [←h1]
      exact hAnti ⟨h,hx.2.le⟩ ⟨hp1.le,le_rfl⟩ hx.2
  · intro x hx hxp
    rw [←hPeak]
    rcases lt_or_gt_of_ne hxp with h|h
    · exact hMon ⟨hx.1,h.le⟩ ⟨hp0.le,le_rfl⟩ h
    · exact hAnti ⟨le_rfl,hp1.le⟩ ⟨h.le,hx.2⟩ h

#print axioms shapeBlend_deriv
#print axioms AppendixAShapeCollars.extend

end
end FeigenbaumTangency
