import Witness.ExponentialShapeRescale

namespace FeigenbaumTangency

open Set Filter Function
open scoped Topology
noncomputable section

/-- Data on an extended old-coordinate core. The two functions
can be given by smooth global extensions; all shape inequalities
are imposed only on the specified old intervals. -/
structure FeigenbaumShapeCoreData (P F : ℝ→ℝ) (a b q right : ℝ) : Prop where
  primitive_smooth : ContDiff ℝ shapeSmoothOrder P
  primitive_mono : StrictMono P
  primitive_deriv_pos : ∀ x, 0 < deriv P x
  primitive_at_one : P 1=0
  map_smooth : ContDiff ℝ shapeSmoothOrder F
  left_outer : a < b
  left_inner : b < 0
  right_outer : 1 < right
  left_moves_up : ∀ x∈Icc a 0, x < F x
  left_deriv : ∀ x∈Ico a 0, 0 < deriv F x
  right_deriv : ∀ x∈Ioc 0 right, deriv F x < 0
  peak_at_one : F 0=1
  peak_deriv : deriv F 0=0
  quadratic_peak : deriv (deriv F) 0 < 0
  fixed_inside : q∈Ioo 0 1
  fixed_point : F q=q
  fixed_repelling : deriv F q < -1

set_option maxHeartbeats 2700000 in
/-- Construct the actual Appendix A shape of the multiplicative
family from the old-coordinate core. Epsilon can be arbitrarily
small; the physical scale is chosen afterwards. The endpoint
gluing is exactly equal to the exponential core on the specified
physical image, including the original maximum and its second
derivative. -/
theorem FeigenbaumShapeCoreData.exists_appendixA_shape
    {P F : ℝ→ℝ} {a b q right : ℝ} (D : FeigenbaumShapeCoreData P F a b q right) :
    ∀ᶠ eps in 𝓝[>] (0:ℝ), ∃ pStar∈Ioo (0:ℝ) 1, ∃ c∈Ioo 1 right,
      let H := embedding P pStar eps
      ∃ f cutoff, AppendixAShape f (H 0) cutoff ∧
        EqOn f (exponentialShapeCore P F pStar eps) (Icc (H b) (H c)) ∧
        deriv f (H 0)=0 ∧ deriv (deriv f) (H 0)<0 ∧
        (∀ x∈Icc b c, f (H x)=H (F x)/pStar) ∧
        ∀ x∈Icc b c, ∀ {pValue y : ℝ}, 0<pValue →
          P y=P (F x)+eps*Real.log (pValue/pStar) → H y=pValue*f (H x) := by
  have hPzero : P 0<0 := (D.primitive_mono zero_lt_one).trans_eq D.primitive_at_one
  obtain ⟨C,hC,hFit⟩ := exponentialShapeCore_eventually_fences_and_curvature
    D.primitive_smooth D.map_smooth D.primitive_mono D.primitive_deriv_pos zero_lt_one
    hPzero D.primitive_at_one D.peak_at_one D.peak_deriv D.quadratic_peak D.left_inner zero_lt_one
  filter_upwards [self_mem_nhdsWithin,hFit] with eps (he : 0<eps) hFences
  let H₁ := embedding P 1 eps
  let l := -C*H₁ 0
  let r := C*H₁ 0
  have hFit' : b<l ∧ r<1 ∧
      1<deriv (exponentialShapeCore P F 1 eps) (H₁ l) ∧
      deriv (exponentialShapeCore P F 1 eps) (H₁ r)< -1 ∧
      ∀ y∈Icc (H₁ l) (H₁ r), deriv (deriv (exponentialShapeCore P F 1 eps)) y<0 := hFences
  have hRpos : 0<r := mul_pos hC (embedding_positive P zero_lt_one eps 0)
  have hLneg : l<0 := by change -C*H₁ 0<0; rw [neg_mul]; exact neg_lt_zero.mpr hRpos
  obtain ⟨pCut,hpCut,hRep⟩ := exponentialShapeCore_right_repeller
    D.primitive_smooth D.map_smooth D.primitive_mono D.primitive_deriv_pos he
    D.fixed_inside.1 D.fixed_inside.2 D.fixed_point D.fixed_repelling D.primitive_at_one
  let pStar := (pCut+1)/2
  have hpCut' : pStar∈Ioo pCut 1 := by
    dsimp [pStar]; exact ⟨by linarith only [hpCut.2],by linarith only [hpCut.2]⟩
  have hp : pStar∈Ioo 0 1 := ⟨hpCut.1.trans hpCut'.1,hpCut'.2⟩
  let H := embedding P pStar eps
  let g := exponentialShapeCore P F pStar eps
  have hMono := embedding_strictMono P D.primitive_mono hp.1 he
  have hMono₁ := embedding_strictMono P D.primitive_mono zero_lt_one he
  have hHC : Continuous H :=
    continuous_const.mul (Real.continuous_exp.comp (D.primitive_smooth.continuous.div_const eps))
  have hH1 : H 1=pStar := by simp [H,embedding,D.primitive_at_one]
  let U : Set ℝ := Iio right ∩ H ⁻¹' Iio 1
  have hU : IsOpen U := isOpen_Iio.inter (isOpen_Iio.preimage hHC)
  have h1U : (1:ℝ)∈U := ⟨D.right_outer,hH1.trans_lt hp.2⟩
  obtain ⟨s,hs,hBall⟩ := Metric.isOpen_iff.mp hU 1 h1U
  let c := 1+s/4
  let d := 1+s/2
  have hc : 1<c := by dsimp [c]; linarith only [hs]
  have hcd : c<d := by dsimp [c,d]; linarith only [hs]
  have hdU : d∈U := hBall (by rw [Metric.mem_ball,Real.dist_eq]; dsimp [d]; rw
    [show 1+s/2-1=s/2 by ring,abs_of_pos (half_pos hs)]; exact half_lt_self hs)
  have hd : d<right := hdU.1
  have hHd : H d<1 := hdU.2
  obtain ⟨xq,hxq,hzq,hfix,hrep⟩ := hRep pStar hpCut'
  have hzIncl : H xq∈Ioo (H 0) (H c) := ⟨hMono (D.fixed_inside.1.trans hxq.1),hMono (hxq.2.trans hc)⟩
  have hCoreSmooth (x : ℝ) : ContDiffAt ℝ shapeSmoothOrder g (H x) :=
    exponentialShapeCore_contDiffAt D.primitive_mono D.primitive_smooth.contDiffAt
      D.primitive_smooth.contDiffAt D.map_smooth.contDiffAt hp.1 he (D.primitive_deriv_pos x)
  have hCoreDeriv (x : ℝ) :
      deriv g (H x)=shapeAmplification P F pStar eps x*deriv F x :=
    exponentialShapeCore_derivative D.primitive_mono D.primitive_smooth.contDiffAt
      D.primitive_smooth.contDiffAt D.map_smooth.contDiffAt hp.1 he (D.primitive_deriv_pos x)
  have hAmpl (x : ℝ) : 0 < shapeAmplification P F pStar eps x :=
    shapeAmplification_pos hp.1 (D.primitive_deriv_pos _) (D.primitive_deriv_pos _)
  have hImage (z : ℝ) (hz : z∈Icc (H a) (H d)) :
      ∃ x∈Icc a d, H x=z :=
    intermediate_value_Icc (D.left_outer.trans (D.left_inner.trans (zero_lt_one.trans (hc.trans hcd)))).le
      hHC.continuousOn hz
  have hPeak : g (H 0)=1 := by
    rw [show g (H 0)=H (F 0)/pStar from exponentialShapeCore_at_image D.primitive_mono hp.1 he 0,
      D.peak_at_one,hH1,div_self hp.1.ne']
  have hCollars : AppendixAShapeCollars g (H a) (H b) (H 0) (H c) (H d) (1/pStar) := by
    refine ⟨embedding_positive P hp.1 _ _,hMono D.left_outer,hMono D.left_inner,
      hMono (zero_lt_one.trans hc),hMono hcd,hHd,div_pos one_pos hp.1,?_,?_,?_,hPeak,?_,?_⟩
    · intro u hu
      obtain ⟨x,_,rfl⟩ := hImage u hu
      exact hCoreSmooth x
    · intro u hu
      obtain ⟨x,hx,heq⟩ := hImage u ⟨hu.1,hu.2.le.trans (hMono (zero_lt_one.trans (hc.trans hcd))).le⟩
      rw [←heq,hCoreDeriv]
      exact mul_pos (hAmpl x) (D.left_deriv x ⟨hx.1,hMono.lt_iff_lt.mp (heq.trans_lt hu.2)⟩)
    · intro u hu
      obtain ⟨x,hx,heq⟩ := hImage u ⟨(hMono (D.left_outer.trans D.left_inner)).le.trans hu.1.le,hu.2⟩
      rw [←heq,hCoreDeriv]
      exact mul_neg_of_pos_of_neg (hAmpl x)
        (D.right_deriv x ⟨hMono.lt_iff_lt.mp (show H 0 < H x from hu.1.trans_eq heq.symm),hx.2.trans hd.le⟩)
    · intro u hu
      obtain ⟨x,hx,heq⟩ := hImage u ⟨hu.1,hu.2.trans (hMono (zero_lt_one.trans (hc.trans hcd))).le⟩
      rw [←heq]
      exact exponentialShapeCore_left_margin D.primitive_mono hp.1 he
        (D.left_moves_up x ⟨hx.1,hMono.le_iff_le.mp (heq.trans_le hu.2)⟩)
    · intro u hu
      obtain ⟨x,hx,heq⟩ := hImage u
        ⟨(hMono (D.left_outer.trans (D.left_inner.trans (zero_lt_one.trans hc)))).le.trans hu.1,hu.2⟩
      rw [←heq,show g (H x)=H (F x)/pStar from exponentialShapeCore_at_image D.primitive_mono hp.1 he x]
      exact div_pos (embedding_positive P hp.1 _ _) hp.1
  have hRes (x : ℝ) := exponentialShapeCore_rescale_derivatives (x:=x)
    D.primitive_smooth D.map_smooth D.primitive_mono D.primitive_deriv_pos hp.1 he
  have hGl : 1≤|deriv g (H l)| := by
    have hh : deriv g (H l)=deriv (exponentialShapeCore P F 1 eps) (H₁ l)/pStar := (hRes l).1
    have hh' : 1<deriv g (H l) := by
      rw [hh,lt_div_iff₀ hp.1,one_mul]
      exact hp.2.trans hFit'.2.2.1
    exact hh'.le.trans (le_abs_self _)
  have hGr : 1≤|deriv g (H r)| := by
    have hh : deriv g (H r)=deriv (exponentialShapeCore P F 1 eps) (H₁ r)/pStar := (hRes r).1
    have hh' : deriv g (H r)< -1 := by
      rw [hh,div_lt_iff₀ hp.1,neg_one_mul]
      exact hFit'.2.2.2.1.trans (neg_lt_neg hp.2)
    exact (by linarith only [hh'] : 1≤-deriv g (H r)).trans (neg_le_abs _)
  have hConc (u : ℝ) (hu : u∈Ioo (H l) (H r)) : deriv (deriv g) u<0 := by
    obtain ⟨x,hx,heq⟩ := intermediate_value_Icc (hLneg.trans hRpos).le
      hHC.continuousOn (Ioo_subset_Icc_self hu)
    have h₂ : deriv (deriv g) (H x)=deriv (deriv (exponentialShapeCore P F 1 eps)) (H₁ x)/pStar^2 :=
      (hRes x).2
    rw [←heq,h₂]
    exact div_neg_of_neg_of_pos (hFit'.2.2.2.2 (H₁ x) ⟨hMono₁.monotone hx.1,hMono₁.monotone hx.2⟩)
      (sq_pos_of_pos hp.1)
  have hD0 : deriv g (H 0)=0 := by rw [hCoreDeriv,D.peak_deriv,mul_zero]
  obtain ⟨f,cutoff,hShape,hKeep⟩ := hCollars.extend_to_appendixA
    (by simpa using (one_div_lt_one_div_of_lt hp.1 hp.2)) hzIncl hfix hrep
    (hMono hFit'.1) (hMono hLneg) (hMono hRpos) (hMono (hFit'.2.1.trans hc))
    hD0 hGl hGr hConc
  have hLocal : f =ᶠ[𝓝 (H 0)] g := by
    filter_upwards [isOpen_Ioo.mem_nhds (show H 0∈Ioo (H b) (H c) from
      ⟨hMono D.left_inner,hMono (zero_lt_one.trans hc)⟩)] with u hu
    exact hKeep (Ioo_subset_Icc_self hu)
  have hRetain (x : ℝ) (hx : x∈Icc b c) : f (H x)=H (F x)/pStar :=
    (hKeep ⟨hMono.monotone hx.1,hMono.monotone hx.2⟩).trans
      (exponentialShapeCore_at_image D.primitive_mono hp.1 he x)
  refine ⟨pStar,hp,c,⟨hc,hcd.trans hd⟩,f,cutoff,hShape,hKeep,hLocal.deriv_eq.trans hD0,
    ?_,hRetain,fun x hx pValue y hpos hy => ?_⟩
  · rw [hLocal.deriv.deriv_eq]
    exact hConc (H 0) ⟨hMono hLneg,hMono hRpos⟩
  · exact literal_multiplication_at_point P F f hp.1 he.ne' hpos (hRetain x hx) hy

#print axioms FeigenbaumShapeCoreData.exists_appendixA_shape

end
end FeigenbaumTangency
