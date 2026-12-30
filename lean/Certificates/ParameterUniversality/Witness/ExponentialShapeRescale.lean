import Witness.ExponentialShapeCurvature

namespace FeigenbaumTangency

open Set Filter Function
open scoped Topology
noncomputable section

/-- Choosing the physical scale after epsilon is fixed does not
affect the sign of the curvature or lose the slope fences below
scale one. The first and second derivative factors are 1/p and 1/p². -/
theorem exponentialShapeCore_rescale_derivatives
    {P F : ℝ→ℝ} {eps p x : ℝ}
    (hP : ContDiff ℝ shapeSmoothOrder P) (hF : ContDiff ℝ shapeSmoothOrder F)
    (hMono : StrictMono P) (hP' : ∀ x, 0 < deriv P x) (hp : 0 < p) (he : 0 < eps) :
    let H := embedding P p eps
    let H₁ := embedding P 1 eps
    let g := exponentialShapeCore P F p eps
    let g₁ := exponentialShapeCore P F 1 eps
    deriv g (H x) = deriv g₁ (H₁ x)/p ∧
    deriv (deriv g) (H x) = deriv (deriv g₁) (H₁ x)/p^2 := by
  let H := embedding P p eps
  let H₁ := embedding P 1 eps
  let g := exponentialShapeCore P F p eps
  let g₁ := exponentialShapeCore P F 1 eps
  have hSlope (x : ℝ) : deriv g (H x)=deriv g₁ (H₁ x)/p := by
    have h₀ := exponentialShapeCore_derivative (x:=x) hMono hP.contDiffAt hP.contDiffAt hF.contDiffAt hp he (hP' x)
    have h₁ := exponentialShapeCore_derivative (x:=x) hMono hP.contDiffAt hP.contDiffAt hF.contDiffAt zero_lt_one he (hP' x)
    change deriv g (H x)=_ at h₀
    change deriv g₁ (H₁ x)=_ at h₁
    rw [h₀,h₁]
    unfold shapeAmplification
    ring
  refine ⟨hSlope x,?_⟩
  have hH : HasDerivAt H (H x*(deriv P x/eps)) x :=
    embedding_hasDerivAt (hP.differentiable (by simp [shapeSmoothOrder]) x)
  have hH₁ : HasDerivAt H₁ (H₁ x*(deriv P x/eps)) x :=
    embedding_hasDerivAt (hP.differentiable (by simp [shapeSmoothOrder]) x)
  have hOrder : (1+1:WithTop ℕ∞) ≤ shapeSmoothOrder := by
    change ((1:ℕ∞):WithTop ℕ∞)+(1:WithTop ℕ∞)≤((⊤:ℕ∞):WithTop ℕ∞)
    exact_mod_cast (le_top : (1+1:ℕ∞)≤⊤)
  have hg : DifferentiableAt ℝ (deriv g) (H x) :=
    ((exponentialShapeCore_contDiffAt hMono hP.contDiffAt hP.contDiffAt hF.contDiffAt hp he (hP' x)).derivWithin
      (m:=1) hOrder).differentiableAt (by norm_num)
  have hg₁ : DifferentiableAt ℝ (deriv g₁) (H₁ x) :=
    ((exponentialShapeCore_contDiffAt hMono hP.contDiffAt hP.contDiffAt hF.contDiffAt zero_lt_one he (hP' x)).derivWithin
      (m:=1) hOrder).differentiableAt (by norm_num)
  have hD := hg.hasDerivAt.comp x hH
  have hD₁ := ((hg₁.hasDerivAt.comp x hH₁)).div_const p
  rw [show deriv g ∘ H = fun x => deriv g₁ (H₁ x)/p from funext hSlope] at hD
  have hh := hD.unique hD₁
  have hpos : 0 < H x*(deriv P x/eps) := mul_pos (embedding_positive P hp _ _) (div_pos (hP' x) he)
  apply mul_right_cancel₀ hpos.ne'
  rw [hh]
  unfold H H₁ embedding
  field_simp [hp.ne']
  ring

#print axioms exponentialShapeCore_rescale_derivatives

end
end FeigenbaumTangency
