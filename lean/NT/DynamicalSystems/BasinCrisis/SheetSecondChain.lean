import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

namespace BasinCrisis

noncomputable section

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Curried second derivative; the outer argument is the direction
in which the first derivative is varied. -/
def sheetSecond (f : E→F) (x : E) : E →L[ℝ] E →L[ℝ] F :=
  fderiv ℝ (fderiv ℝ f) x

private theorem cd_two_first {f : E→F} (h : ContDiff ℝ 2 f) :
    Differentiable ℝ f := h.differentiable (by norm_num)

private theorem cd_two_second {f : E→F} (h : ContDiff ℝ 2 f) :
    Differentiable ℝ (fderiv ℝ f) :=
  (h.fderiv_right (m:=1) (by norm_num)).differentiable_one

/-- Differentiate the first Fréchet derivative of a composition
after evaluation on a fixed direction. The two Hessian terms stay
separate so that the highest sheet derivative can be absorbed. -/
theorem sheet_second_chain (f : F→G) (g : E→F)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x u v : E) :
    sheetSecond (f∘g) x u v =
      sheetSecond f (g x) (fderiv ℝ g x u) (fderiv ℝ g x v)+
      fderiv ℝ f (g x) (sheetSecond g x u v) := by
  let A := fun y => fderiv ℝ f (g y)
  let b := fun y => fderiv ℝ g y v
  let Gx := fderiv ℝ g x
  let Bx := sheetSecond g x
  let AF := sheetSecond f (g x)
  have hA : HasFDerivAt A (AF.comp Gx) x :=
    (((cd_two_second hf) (g x)).hasFDerivAt).comp x ((cd_two_first hg) x).hasFDerivAt
  have hb : HasFDerivAt b ((ContinuousLinearMap.apply ℝ F v).comp Bx) x :=
    (ContinuousLinearMap.apply ℝ F v).hasFDerivAt.comp x ((cd_two_second hg) x).hasFDerivAt
  have h := hA.clm_apply hb
  have h' : HasFDerivAt (fun y => (fderiv ℝ (f∘g) y) v)
      ((A x).comp ((ContinuousLinearMap.apply ℝ F v).comp Bx)+(AF.comp Gx).flip (b x)) x := by
    have eq : (fun y => (fderiv ℝ (f∘g) y) v) = fun y => A y (b y) := by
      funext y
      rw [fderiv_comp y ((cd_two_first hf) (g y)) ((cd_two_first hg) y)]
      rfl
    rwa [eq]
  have h2 : HasFDerivAt (fun y => (fderiv ℝ (f∘g) y) v)
      ((ContinuousLinearMap.apply ℝ G v).comp (sheetSecond (f∘g) x)) x :=
    (ContinuousLinearMap.apply ℝ G v).hasFDerivAt.comp x ((cd_two_second (hf.comp hg)) x).hasFDerivAt
  have he := congrArg (fun T : E →L[ℝ] G => T u) (h2.unique h')
  change _ = fderiv ℝ f (g x) (sheetSecond g x u v)+
    sheetSecond f (g x) (fderiv ℝ g x u) (fderiv ℝ g x v) at he
  exact he.trans (add_comm _ _)

theorem sheet_second_apply_bound (f : E→F) (x u v : E) :
    ‖sheetSecond f x u v‖ ≤ ‖sheetSecond f x‖*‖u‖*‖v‖ :=
  ((sheetSecond f x u).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right ((sheetSecond f x).le_opNorm u) (norm_nonneg _))

#print axioms sheet_second_chain
#print axioms sheet_second_apply_bound

end
end BasinCrisis
