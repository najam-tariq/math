import Witness.MultiplicativeCoordinate
import Witness.AppendixAShape
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace FeigenbaumTangency

open Set Filter Function
open scoped Topology
noncomputable section

/-- The actual candidate shape on the image of the positive
physical coordinate. Its values outside that image are irrelevant
for the local formula and are later replaced on the end collars. -/
def exponentialShapeCore (P F : ℝ→ℝ) (pStar eps : ℝ) (u : ℝ) : ℝ :=
  embedding P pStar eps (F (invFun (embedding P pStar eps) u))/pStar

theorem exponentialShapeCore_at_image {P F : ℝ→ℝ} {pStar eps : ℝ}
    (hP : StrictMono P) (hp : 0<pStar) (he : 0<eps) (x : ℝ) :
    exponentialShapeCore P F pStar eps (embedding P pStar eps x)=
      embedding P pStar eps (F x)/pStar := by
  unfold exponentialShapeCore
  rw [Function.leftInverse_invFun (embedding_strictMono P hP hp he).injective x]

theorem embedding_hasDerivAt {P : ℝ→ℝ} {pStar eps x : ℝ}
    (hP : DifferentiableAt ℝ P x) :
    HasDerivAt (embedding P pStar eps) (embedding P pStar eps x*(deriv P x/eps)) x := by
  have h := (hP.hasDerivAt.div_const eps).exp.const_mul pStar
  unfold embedding
  convert h using 1
  ring

theorem embedding_contDiffAt {P : ℝ→ℝ} {pStar eps x : ℝ}
    (hP : ContDiffAt ℝ shapeSmoothOrder P x) :
    ContDiffAt ℝ shapeSmoothOrder (embedding P pStar eps) x := by
  unfold embedding
  exact contDiffAt_const.mul ((hP.div_const eps).exp)

theorem embedding_invFun_contDiffAt {P : ℝ→ℝ} {pStar eps x : ℝ}
    (hMono : StrictMono P) (hP : ContDiffAt ℝ shapeSmoothOrder P x)
    (hp : 0<pStar) (he : 0<eps) (hP' : 0<deriv P x) :
    ContDiffAt ℝ shapeSmoothOrder (invFun (embedding P pStar eps)) (embedding P pStar eps x) := by
  let H := embedding P pStar eps
  have hH : ContDiffAt ℝ shapeSmoothOrder H x := embedding_contDiffAt hP
  have hDer := embedding_hasDerivAt (pStar:=pStar) (eps:=eps)
    (hP.differentiableAt (by simp [shapeSmoothOrder]))
  have hpos : 0 < H x*(deriv P x/eps) := mul_pos (embedding_positive P hp eps x) (div_pos hP' he)
  have hF := hDer.hasFDerivAt_equiv hpos.ne'
  have hOrder : shapeSmoothOrder ≠ 0 := by simp [shapeSmoothOrder]
  let J := hH.toOpenPartialHomeomorph H hF hOrder
  have hJ : H x∈J.target := hH.image_mem_toOpenPartialHomeomorph_target hF hOrder
  have hInv : ContDiffAt ℝ shapeSmoothOrder J.symm (H x) := hH.to_localInverse hF hOrder
  have hEq : invFun H =ᶠ[𝓝 (H x)] J.symm := by
    filter_upwards [J.open_target.mem_nhds hJ] with z hz
    have hf : H (J.symm z)=z := J.right_inv hz
    exact (embedding_strictMono P hMono hp he).injective (by
      change H (invFun H z)=H (J.symm z)
      rw [hf]
      exact invFun_eq ⟨J.symm z,hf⟩)
  exact hInv.congr_of_eventuallyEq hEq

theorem exponentialShapeCore_contDiffAt {P F : ℝ→ℝ} {pStar eps x : ℝ}
    (hMono : StrictMono P) (hP : ContDiffAt ℝ shapeSmoothOrder P x)
    (hPF : ContDiffAt ℝ shapeSmoothOrder P (F x)) (hF : ContDiffAt ℝ shapeSmoothOrder F x)
    (hp : 0<pStar) (he : 0<eps) (hP' : 0<deriv P x) :
    ContDiffAt ℝ shapeSmoothOrder (exponentialShapeCore P F pStar eps) (embedding P pStar eps x) := by
  let H := embedding P pStar eps
  have hInv := embedding_invFun_contDiffAt hMono hP hp he hP'
  have heq : invFun H (H x)=x := Function.leftInverse_invFun (embedding_strictMono P hMono hp he).injective x
  have hh : ContDiffAt ℝ shapeSmoothOrder (H ∘ F) x := (embedding_contDiffAt hPF).comp x hF
  have hh' : ContDiffAt ℝ shapeSmoothOrder (H ∘ F) (invFun H (H x)) := by rwa [heq]
  have hComp := hh'.comp (H x) hInv
  unfold exponentialShapeCore
  exact hComp.div_const _

/-- The positive factor multiplying the old derivative under the
exponential coordinate change. -/
def shapeAmplification (P F : ℝ→ℝ) (pStar eps x : ℝ) : ℝ :=
  Real.exp ((P (F x)-P x)/eps)/pStar*(deriv P (F x)/deriv P x)

theorem exponentialShapeCore_derivative {P F : ℝ→ℝ} {pStar eps x : ℝ}
    (hMono : StrictMono P) (hP : ContDiffAt ℝ shapeSmoothOrder P x)
    (hPF : ContDiffAt ℝ shapeSmoothOrder P (F x)) (hF : ContDiffAt ℝ shapeSmoothOrder F x)
    (hp : 0<pStar) (he : 0<eps) (hP' : 0<deriv P x) :
    deriv (exponentialShapeCore P F pStar eps) (embedding P pStar eps x)=
      shapeAmplification P F pStar eps x*deriv F x := by
  let H := embedding P pStar eps
  let g := exponentialShapeCore P F pStar eps
  have hg := exponentialShapeCore_contDiffAt hMono hP hPF hF hp he hP'
  have hD := (hg.differentiableAt (by simp [shapeSmoothOrder])).hasDerivAt
  have hHx : HasDerivAt H (H x*(deriv P x/eps)) x :=
    embedding_hasDerivAt (hP.differentiableAt (by simp [shapeSmoothOrder]))
  have hHF : HasDerivAt H (H (F x)*(deriv P (F x)/eps)) (F x) :=
    embedding_hasDerivAt (hPF.differentiableAt (by simp [shapeSmoothOrder]))
  have h₁ := hD.comp x hHx
  have h₂ := (hHF.comp x (hF.differentiableAt (by simp [shapeSmoothOrder])).hasDerivAt).div_const pStar
  have hEq : g ∘ H = fun y => H (F y)/pStar :=
    funext (exponentialShapeCore_at_image hMono hp he)
  rw [hEq] at h₁
  have hh := h₁.unique h₂
  change deriv g (H x)*(H x*(deriv P x/eps)) =
    H (F x)*(deriv P (F x)/eps)*deriv F x/pStar at hh
  have hn : 0 < H x*(deriv P x/eps) :=
    mul_pos (embedding_positive P hp _ _) (div_pos hP' he)
  apply mul_right_cancel₀ hn.ne'
  rw [hh]
  unfold shapeAmplification H embedding
  rw [sub_div, Real.exp_sub]
  field_simp [hp.ne',he.ne',hP'.ne',Real.exp_ne_zero]

theorem shapeAmplification_pos {P F : ℝ→ℝ} {pStar eps x : ℝ}
    (hp : 0<pStar) (hP : 0<deriv P x) (hPF : 0<deriv P (F x)) :
    0<shapeAmplification P F pStar eps x :=
  mul_pos (div_pos (Real.exp_pos _) hp) (div_pos hPF hP)

theorem exponentialShapeCore_left_margin {P F : ℝ→ℝ} {pStar eps x : ℝ}
    (hMono : StrictMono P) (hp : 0<pStar) (he : 0<eps) (hF : x<F x) :
    (1/pStar)*embedding P pStar eps x <
      exponentialShapeCore P F pStar eps (embedding P pStar eps x) := by
  rw [exponentialShapeCore_at_image hMono hp he, one_div, mul_comm, ← div_eq_mul_inv]
  exact div_lt_div_of_pos_right ((embedding_strictMono P hMono hp he) hF) hp

/-- The right branch repeller of the old map produces a repelling
fixed point of the fitted physical shape at multiplier one. Pick
the scale parameter near one at fixed positive epsilon, solving
the scalar equation on the actual decreasing branch. -/
theorem exponentialShapeCore_right_repeller {P F : ℝ→ℝ} {eps q : ℝ}
    (hP : ContDiff ℝ shapeSmoothOrder P) (hF : ContDiff ℝ shapeSmoothOrder F)
    (hMono : StrictMono P) (hP' : ∀ x, 0 < deriv P x)
    (he : 0 < eps) (hq : 0 < q) (hq₁ : q < 1) (hqFix : F q=q) (hqRep : deriv F q < -1)
    (hP1 : P 1=0) :
    ∃ cutoff∈Ioo (0:ℝ) 1, ∀ pStar∈Ioo cutoff 1,
      ∃ x∈Ioo q 1, let z := embedding P pStar eps x
        z∈Ioo (embedding P pStar eps 0) 1 ∧
        exponentialShapeCore P F pStar eps z=z ∧
        deriv (exponentialShapeCore P F pStar eps) z < -1 := by
  let G (x : ℝ) := deriv P (F x)/deriv P x*deriv F x
  have hPd := hP.continuous_deriv (by simp [shapeSmoothOrder])
  have hFd := hF.continuous_deriv (by simp [shapeSmoothOrder])
  have hGc : Continuous G :=
    ((hPd.comp hF.continuous).div hPd (fun x => (hP' x).ne')).mul hFd
  have hGq : G q < -1 := by
    dsimp [G]
    rw [hqFix,div_self (hP' q).ne',one_mul]
    exact hqRep
  obtain ⟨d,hd,hGball⟩ := Metric.isOpen_iff.mp (isOpen_lt hGc continuous_const) q hGq
  let r := min (d/2) ((1-q)/2)
  have hr : 0<r := lt_min (half_pos hd) (half_pos (sub_pos.mpr hq₁))
  let b := q+r
  have hqb : q<b := lt_add_of_pos_right _ hr
  have hb : b<1 := by
    have hh : r≤(1-q)/2 := min_le_right _ _
    dsimp [b]
    linarith only [hh,hq₁]
  have hGB (x : ℝ) (hx : x∈Icc q b) : G x < -1 := by
    apply hGball
    rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hx.1)]
    have hr' : r≤d/2 := min_le_left _ _
    linarith only [hx.2,show b=q+r from rfl,hr',hd]
  have hFneg (x : ℝ) (hx : x∈Icc q b) : deriv F x < 0 := by
    have h := hGB x hx
    have hp : 0 < deriv P (F x)/deriv P x := div_pos (hP' _) (hP' _)
    change deriv P (F x)/deriv P x*deriv F x < -1 at h
    exact neg_of_mul_neg_right (h.trans (by norm_num)) hp.le
  have hFanti : StrictAntiOn F (Icc q b) := strictAntiOn_of_deriv_neg (convex_Icc _ _) hF.continuous.continuousOn
    (fun x hx => hFneg x (interior_subset hx))
  have hFb : F b<b := (hFanti ⟨le_rfl,hqb.le⟩ ⟨hqb.le,le_rfl⟩ hqb).trans_le (hqFix.le.trans hqb.le)
  let S (x : ℝ) := P (F x)-P x
  have hSq : S q=0 := by simp [S,hqFix]
  have hSb : S b<0 := sub_neg.mpr (hMono hFb)
  let cutoff := Real.exp (S b/eps)
  have hcut : cutoff∈Ioo (0:ℝ) 1 := ⟨Real.exp_pos _,by
    rw [←Real.exp_zero]
    exact Real.exp_lt_exp.mpr (div_neg_of_neg_of_pos hSb he)⟩
  refine ⟨cutoff,hcut,fun p hp => ?_⟩
  have hp0 : 0<p := hcut.1.trans hp.1
  have hLoglo : S b < eps*Real.log p := by
    have hh : S b/eps<Real.log p := by
      rw [←Real.log_exp (S b/eps)]
      exact Real.log_lt_log hcut.1 hp.1
    rw [mul_comm]
    exact (div_lt_iff₀ he).mp hh
  have hLoghi : eps*Real.log p < S q := by
    rw [hSq]
    exact mul_neg_of_pos_of_neg he (Real.log_neg hp0 hp.2)
  obtain ⟨x,hx,hxS⟩ := (intermediate_value_Icc' hqb.le
    ((hP.continuous.comp hF.continuous).sub hP.continuous).continuousOn) ⟨hLoglo.le,hLoghi.le⟩
  change S x=eps*Real.log p at hxS
  have hxq : q<x := lt_of_le_of_ne hx.1 (fun ee => by rw [ee,hxS] at hLoghi; exact (lt_irrefl _) hLoghi)
  have hx1 : x<1 := hx.2.trans_lt hb
  have hH := embedding_strictMono P hMono hp0 he
  have hH1 : embedding P p eps 1=p := by simp [embedding,hP1]
  have hZ : embedding P p eps x < 1 := (hH hx1).trans_le (hH1.trans_le hp.2.le)
  have hEqExp : Real.exp (S x/eps)=p := by
    rw [hxS,mul_div_cancel_left₀ _ he.ne',Real.exp_log hp0]
  have hFix : exponentialShapeCore P F p eps (embedding P p eps x)=embedding P p eps x := by
    rw [exponentialShapeCore_at_image hMono hp0 he]
    have h := hEqExp
    unfold S at h
    rw [sub_div,Real.exp_sub] at h
    unfold embedding
    have hh := (div_eq_iff (Real.exp_pos (P x/eps)).ne').mp h
    rw [hh]
    field_simp [hp0.ne']
  have hDer := exponentialShapeCore_derivative hMono hP.contDiffAt hP.contDiffAt hF.contDiffAt hp0 he (hP' x)
  refine ⟨x,⟨hxq,hx1⟩,⟨hH (hq.trans hxq),hZ⟩,hFix,?_⟩
  rw [hDer]
  change Real.exp (S x/eps)/p*(deriv P (F x)/deriv P x)*deriv F x < -1
  rw [hEqExp,div_self hp0.ne',one_mul]
  exact hGB x hx

#print axioms embedding_invFun_contDiffAt
#print axioms exponentialShapeCore_derivative
#print axioms exponentialShapeCore_left_margin
#print axioms exponentialShapeCore_right_repeller

end
end FeigenbaumTangency
