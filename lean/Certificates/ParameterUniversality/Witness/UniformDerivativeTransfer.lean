import Mathlib

namespace FeigenbaumTangency.LanfordFlipBox
open Set Filter Function
open scoped Topology
noncomputable section

/-- A bound on the curvature without any demand for a bound on the
value or the first derivative. -/
def CurvatureCap (f : ℝ→ℝ) (I : Set ℝ) (M : ℝ) : Prop :=
  ∀ x∈I, DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ (deriv f) x ∧
    |deriv (deriv f) x|≤M

variable {f : ℝ→ℝ} {I : Set ℝ} {M x y : ℝ}

theorem CurvatureCap.lip (h : CurvatureCap f I M) (hI : Convex ℝ I)
    (hx : x∈I) (hy : y∈I) : |deriv f y-deriv f x|≤M*|y-x| := by
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (h t ht).2.1) (fun t ht => by rw [Real.norm_eq_abs]; exact (h t ht).2.2)
    hI hx hy

theorem CurvatureCap.secant (h : CurvatureCap f I M) (hI : Convex ℝ I)
    (hx : x∈I) (hy : y∈I) (hlt : x<y) :
    |slope f x y-deriv f x|≤M*(y-x) := by
  have hs := hI.ordConnected.out hx hy
  obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope' f hlt
    (fun t ht => (h t (hs ht)).1.continuousAt.continuousWithinAt)
    (fun t ht => (h t (hs (Ioo_subset_Icc_self ht))).1.differentiableWithinAt)
  rw [←he]
  have hL := h.lip hI hx (hs (Ioo_subset_Icc_self ht))
  rw [abs_of_pos (sub_pos.mpr ht.1)] at hL
  exact hL.trans (mul_le_mul_of_nonneg_left (sub_le_sub ht.2.le le_rfl)
    ((abs_nonneg _).trans (h x hx).2.2))

theorem CurvatureCap.residual (h : CurvatureCap f I M) (hI : Convex ℝ I)
    (hx : x∈I) (hy : y∈I) (hlt : x<y) :
    |f y-f x-(y-x)*deriv f x|≤M*(y-x)^2 := by
  have he : (y-x)*slope f x y=f y-f x := sub_smul_slope f x y
  rw [←he,←mul_sub,abs_mul,abs_of_pos (sub_pos.mpr hlt)]
  exact (mul_le_mul_of_nonneg_left (h.secant hI hx hy hlt)
    (sub_nonneg.mpr hlt.le)).trans_eq (by ring)

/-- Take a fixed positive spatial increment *before* passing to the
limit. The index can be a curried filter, with the material parameter
increment tending to zero only after the finite depth tends to infinity. -/
theorem transfer_derivative_difference {ι : Type*} {l : Filter ι}
    {F G : ι→ℝ→ℝ} {u : ι→ℝ} {C D : ℝ}
    (hI : Convex ℝ I) (hx : I∈𝓝 x) (hu : Tendsto u l (𝓝 x))
    (hC : 0≤C) (hD : 0≤D)
    (hF : ∀ᶠ i in l, CurvatureCap (F i) I C)
    (hG : ∀ᶠ i in l, CurvatureCap (G i) I D)
    (hV : ∀ᶠ y in 𝓝 x, Tendsto (fun i => F i y-G i y) l (𝓝 0)) :
    Tendsto (fun i => deriv (F i) (u i)-deriv (G i) x) l (𝓝 0) := by
  have h0 := hV.self_of_nhds
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let B := C+D+1
  have hB : 0<B := by unfold B; positivity
  let r := ε/(4*B)
  have hr : 0<r := by unfold r; positivity
  have he : B*r=ε/4 := by unfold r; field_simp
  have hh : ∀ᶠ y in 𝓝[>] x, y∈I ∧ x<y ∧ y<x+r ∧
      Tendsto (fun i => F i y-G i y) l (𝓝 0) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hx,Ioo_mem_nhdsGT (lt_add_of_pos_right x hr),
      mem_nhdsWithin_of_mem_nhds hV] with y hy hi hv
    exact ⟨hy,hi.1,hi.2,hv⟩
  obtain ⟨y,hy,hxy,hy',h1⟩ := hh.exists
  have hsl := (h1.sub h0).div_const (y-x)
  rw [sub_zero,zero_div] at hsl
  have hε4 : 0<ε/4 := by positivity
  filter_upwards [hF,hG,hu.eventually_mem hx,Metric.tendsto_nhds.mp hu r hr,
    Metric.tendsto_nhds.mp hsl (ε/4) hε4] with i hf hg hui hur hs
  have hs' : |slope (F i) x y-slope (G i) x y|<ε/4 := by
    rw [Real.dist_eq,sub_zero] at hs
    rw [slope_def_field,slope_def_field,←sub_div]
    rwa [show F i y-F i x-(G i y-G i x)=(F i y-G i y)-(F i x-G i x) by ring]
  have hx' := mem_of_mem_nhds hx
  rw [Real.dist_eq] at hur
  have hmove := (hf.lip hI hx' hui).trans (mul_le_mul_of_nonneg_left hur.le hC)
  have hstep : y-x≤r := by linarith only [hy']
  have hf' := (hf.secant hI hx' hy hxy).trans (mul_le_mul_of_nonneg_left hstep hC)
  have hg' := (hg.secant hI hx' hy hxy).trans (mul_le_mul_of_nonneg_left hstep hD)
  rw [Real.dist_eq,sub_zero,abs_lt]
  unfold B at he
  constructor <;> linarith only [(abs_le.mp hmove).1,(abs_le.mp hmove).2,(abs_le.mp hf').1,
    (abs_le.mp hf').2,(abs_le.mp hg').1,(abs_le.mp hg').2,(abs_lt.mp hs').1,
    (abs_lt.mp hs').2,he,mul_nonneg hD hr.le,hr,hε]

#print axioms CurvatureCap.residual
#print axioms transfer_derivative_difference
end
end FeigenbaumTangency.LanfordFlipBox
