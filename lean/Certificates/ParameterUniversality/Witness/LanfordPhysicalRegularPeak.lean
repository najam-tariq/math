import Witness.MultiplicativeReturnRealization
import Witness.ExponentialShapeCurvature

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology
noncomputable section

/-- Exact gluing on the core preserves a nondegenerate quadratic maximum
at the embedded critical point, for the actual pStar and epsilon chosen
by the shape realization. -/
theorem FeigenbaumShapeCoreData.regular_physical_peak
    {P F : ℝ→ℝ} {a b q right pStar eps c fcut : ℝ} {f : ℝ→ℝ}
    (D : FeigenbaumShapeCoreData P F a b q right) (hp : 0<pStar) (he : 0<eps)
    (hC : 0<c) (hShape : AppendixAShape f (embedding P pStar eps 0) fcut)
    (hEq : EqOn f (exponentialShapeCore P F pStar eps)
      (Icc (embedding P pStar eps b) (embedding P pStar eps c))) :
    deriv (deriv f) (embedding P pStar eps 0)<0 := by
  let H := embedding P pStar eps
  let g := exponentialShapeCore P F pStar eps
  let S := exponentialShapeBaseSlope P F
  let A := fun x => Real.exp ((P (F x)-P x)/eps)/pStar
  have hMono := embedding_strictMono P D.primitive_mono hp he
  have hInterior : H 0∈Ioo (H b) (H c) := ⟨hMono D.left_inner,hMono hC⟩
  have hSame : f=ᶠ[𝓝 (H 0)] g := by
    filter_upwards [isOpen_Ioo.mem_nhds hInterior] with x hx
    exact hEq (Ioo_subset_Icc_self hx)
  have hFd : DifferentiableAt ℝ (deriv f) (H 0) :=
    (contDiff_infty_iff_deriv.mp hShape.smooth).2.differentiable (by simp) _
  have hGd : DifferentiableAt ℝ (deriv g) (H 0) := hFd.congr_of_eventuallyEq hSame.deriv.symm
  have hH : HasDerivAt H (H 0*(deriv P 0/eps)) 0 :=
    embedding_hasDerivAt (D.primitive_smooth.differentiable (by simp [shapeSmoothOrder]) 0)
  have hS0 : S 0=0 := by rw [show S 0=(deriv P (F 0)/deriv P 0)*deriv F 0 from rfl,D.peak_deriv,mul_zero]
  have hSD : HasDerivAt S ((deriv P (F 0)/deriv P 0)*deriv (deriv F) 0) 0 :=
    exponentialShapeBaseSlope_derivAt_zero D.primitive_smooth D.map_smooth
      D.primitive_deriv_pos D.peak_deriv
  have hA : ContDiff ℝ shapeSmoothOrder A :=
    ((((D.primitive_smooth.comp D.map_smooth).sub D.primitive_smooth).div_const eps).exp).div_const pStar
  have hA0 : 0<A 0 := by dsimp only [A]; positivity
  have hJ0 : (deriv P (F 0)/deriv P 0)*deriv (deriv F) 0<0 :=
    mul_neg_of_pos_of_neg (div_pos (D.primitive_deriv_pos _) (D.primitive_deriv_pos _)) D.quadratic_peak
  have hProd : HasDerivAt (fun x => A x*S x)
      (A 0*((deriv P (F 0)/deriv P 0)*deriv (deriv F) 0)) 0 := by
    simpa only [hS0,mul_zero,zero_add] using
      (hA.differentiable (by simp [shapeSmoothOrder]) 0).hasDerivAt.mul hSD
  have hFormula : deriv g ∘ H=fun x => A x*S x := by
    funext x
    have hh := exponentialShapeCore_derivative D.primitive_mono
      D.primitive_smooth.contDiffAt D.primitive_smooth.contDiffAt D.map_smooth.contDiffAt hp he
      (D.primitive_deriv_pos x)
    simpa only [Function.comp_apply,g,H,A,S,shapeAmplification,exponentialShapeBaseSlope,mul_assoc] using hh
  have hChain := (hGd.hasDerivAt.comp 0 hH).deriv
  rw [hFormula,hProd.deriv] at hChain
  have hpD : 0<H 0*(deriv P 0/eps) :=
    mul_pos (embedding_positive P hp _ _) (div_pos (D.primitive_deriv_pos _) he)
  have hNeg : deriv (deriv g) (H 0)<0 := by
    have hMult : deriv (deriv g) (H 0)*(H 0*(deriv P 0/eps))<0 := by
      rw [←hChain]
      exact mul_neg_of_pos_of_neg hA0 hJ0
    exact neg_of_mul_neg_left hMult hpD.le
  exact hSame.deriv.deriv_eq.trans_lt hNeg

#print axioms FeigenbaumShapeCoreData.regular_physical_peak

end
end FeigenbaumTangency
