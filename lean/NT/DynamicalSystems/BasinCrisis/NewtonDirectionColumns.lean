import NT.DynamicalSystems.BasinCrisis.NewtonAnalyticDerivative
import NT.DynamicalSystems.BasinCrisis.NewtonAmbientTaylor
import NT.DynamicalSystems.BasinCrisis.CoupledNewtonAlgebra

namespace BasinCrisis

noncomputable section

abbrev NewtonAnalyticVector (s : ℝ) := NewtonAnalytic s × NewtonAnalytic s × NewtonAnalytic s

def newtonVectorEval {s : ℝ} (v : NewtonAnalyticVector s) (z : fourierStrip s) : NewtonFrameVec :=
  (v.1.val z, v.2.1.val z, v.2.2.val z)

def newtonVectorLinMul {s : ℝ} (v : NewtonAnalyticVector s) :
    NewtonAnalytic s →ₗ[ℂ] NewtonAnalyticVector s :=
  (LinearMap.mulLeft ℂ v.1).prod
    ((LinearMap.mulLeft ℂ v.2.1).prod (LinearMap.mulLeft ℂ v.2.2))

def newtonDirFast (s : ℝ) : NewtonDirections (NewtonAnalytic s) →ₗ[ℂ] NewtonAnalytic s := LinearMap.fst ℂ _ _
def newtonDirSlow (s : ℝ) : NewtonDirections (NewtonAnalytic s) →ₗ[ℂ] NewtonAnalytic s :=
  (LinearMap.fst ℂ _ _).comp (LinearMap.snd ℂ _ _)
def newtonDirPhase (s : ℝ) : NewtonDirections (NewtonAnalytic s) →ₗ[ℂ] NewtonAnalytic s :=
  (LinearMap.fst ℂ _ _).comp ((LinearMap.snd ℂ _ _).comp (LinearMap.snd ℂ _ _))
def newtonDirHeightParameter (s : ℝ) : NewtonDirections (NewtonAnalytic s) →ₗ[ℂ] ℂ :=
  (LinearMap.fst ℂ _ _).comp ((LinearMap.snd ℂ _ _).comp ((LinearMap.snd ℂ _ _).comp (LinearMap.snd ℂ _ _)))
def newtonDirAngleParameter (s : ℝ) : NewtonDirections (NewtonAnalytic s) →ₗ[ℂ] ℂ :=
  (LinearMap.snd ℂ _ _).comp ((LinearMap.snd ℂ _ _).comp ((LinearMap.snd ℂ _ _).comp (LinearMap.snd ℂ _ _)))

/-- Physical embedding increment obtained from phase, fast and slow
coordinates in the actual tangent and scaled slow frame. -/
def newtonEmbeddingDirection {s : ℝ} (t : NewtonAnalyticVector s)
    (P scale : NewtonAnalytic s) : NewtonDirections (NewtonAnalytic s) →ₗ[ℂ] NewtonAnalyticVector s :=
  (newtonVectorLinMul t).comp (newtonDirPhase s) +
  (newtonVectorLinMul (0,1,0)).comp (newtonDirFast s) +
  (newtonVectorLinMul (0,P*scale,scale)).comp (newtonDirSlow s)

theorem newtonEmbeddingDirection_actual_at {s : ℝ} (t : NewtonAnalyticVector s)
    (P h scale : NewtonAnalytic s) (p : NewtonDirections (NewtonAnalytic s))
    (z : fourierStrip s) (ht : (newtonVectorEval t z).1 ≠ 0)
    (hh : scale.val z = Complex.exp (h.val z)) :
    newtonVectorEval (newtonEmbeddingDirection t P scale p) z =
      newtonCoupledFrame (newtonVectorEval t z) ht (P.val z) (h.val z)
        (p.2.2.1.val z,p.1.val z,p.2.1.val z) := by
  have hl :
      newtonVectorEval (newtonEmbeddingDirection t P scale p) z =
        (t.1.val z*p.2.2.1.val z+0*p.1.val z+0*p.2.1.val z,
         t.2.1.val z*p.2.2.1.val z+1*p.1.val z+(P.val z*scale.val z)*p.2.1.val z,
         t.2.2.val z*p.2.2.1.val z+0*p.1.val z+scale.val z*p.2.1.val z) := rfl
  rw [hl, hh]
  change (_,_,_) = (p.2.2.1.val z*t.1.val z,
      p.2.2.1.val z*t.2.1.val z+(p.1.val z+P.val z*(Complex.exp (h.val z)*p.2.1.val z)),
      p.2.2.1.val z*t.2.2.val z+Complex.exp (h.val z)*p.2.1.val z)
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring

def newtonVectorLinearMap {R s : ℝ} (F : NewtonAnalytic R →ₗ[ℂ] NewtonAnalytic s) :
    NewtonAnalyticVector R →ₗ[ℂ] NewtonAnalyticVector s :=
  (F.comp (LinearMap.fst ℂ _ _)).prod
    ((F.comp ((LinearMap.fst ℂ _ _).comp (LinearMap.snd ℂ _ _))).prod
      (F.comp ((LinearMap.snd ℂ _ _).comp (LinearMap.snd ℂ _ _))))

/-- The projected tangent change is the shifted derivative of the
physical embedding increment, with a single Cauchy strip loss. -/
def newtonTangentDirection {R s : ℝ} (h : s < R) (α : ℝ) :
    NewtonAnalyticVector R →ₗ[ℂ] NewtonAnalyticVector s :=
  newtonVectorLinearMap ((newtonShiftAlg s α).toLinearMap.comp (newtonAnalyticDerivative h))

theorem newtonTangentDirection_bounds {R s : ℝ} (h : s < R) (α : ℝ)
    (v : NewtonAnalyticVector R) :
    ‖(newtonTangentDirection h α v).1.val‖ ≤ ‖v.1.val‖ / ((R-s)/2) ∧
    ‖(newtonTangentDirection h α v).2.1.val‖ ≤ ‖v.2.1.val‖ / ((R-s)/2) ∧
    ‖(newtonTangentDirection h α v).2.2.val‖ ≤ ‖v.2.2.val‖ / ((R-s)/2) :=
  ⟨(stripShift_norm_le α _).trans (newtonAnalyticDerivative_bound h v.1),
    (stripShift_norm_le α _).trans (newtonAnalyticDerivative_bound h v.2.1),
    (stripShift_norm_le α _).trans (newtonAnalyticDerivative_bound h v.2.2)⟩

/-- Five columns of the Hessian response for one ambient derivative
column, evaluated along the old embedding at the narrower width. -/
structure NewtonAmbientColumnTable (s : ℝ) where
  statePhase : NewtonAnalyticVector s
  stateFast : NewtonAnalyticVector s
  stateSlow : NewtonAnalyticVector s
  height : NewtonAnalyticVector s
  angle : NewtonAnalyticVector s

abbrev NewtonPhysicalVariation (R : ℝ) := NewtonAnalyticVector R × ℂ × ℂ

def newtonColumnResponse {R s : ℝ} (hs : s ≤ R) (T : NewtonAmbientColumnTable s) :
    NewtonPhysicalVariation R →ₗ[ℂ] NewtonAnalyticVector s :=
  let r := (newtonRestrict hs).toLinearMap
  let p := LinearMap.fst ℂ (NewtonAnalyticVector R) (ℂ × ℂ)
  let p' := LinearMap.snd ℂ (NewtonAnalyticVector R) (ℂ × ℂ)
  let V := fun (u : NewtonAnalyticVector s) (k : NewtonAnalyticVector R →ₗ[ℂ] NewtonAnalytic R) =>
    (newtonVectorLinMul u).comp (r.comp (k.comp p))
  let K := fun (u : NewtonAnalyticVector s) (k : (ℂ × ℂ) →ₗ[ℂ] ℂ) =>
    (newtonVectorLinMul u).comp ((Algebra.linearMap ℂ (NewtonAnalytic s)).comp (k.comp p'))
  V T.statePhase (LinearMap.fst ℂ _ _) +
  V T.stateFast ((LinearMap.fst ℂ _ _).comp (LinearMap.snd ℂ _ _)) +
  V T.stateSlow ((LinearMap.snd ℂ _ _).comp (LinearMap.snd ℂ _ _)) +
  K T.height (LinearMap.fst ℂ _ _) + K T.angle (LinearMap.snd ℂ _ _)

theorem newtonVectorLinMul_eval {s : ℝ} (v : NewtonAnalyticVector s)
    (a : NewtonAnalytic s) (z : fourierStrip s) :
    newtonVectorEval (newtonVectorLinMul v a) z = a.val z • newtonVectorEval v z := by
  change (v.1.val z*a.val z,v.2.1.val z*a.val z,v.2.2.val z*a.val z) =
    (a.val z*v.1.val z,a.val z*v.2.1.val z,a.val z*v.2.2.val z)
  simp only [mul_comm]

theorem newtonVectorEval_add {s : ℝ} (u v : NewtonAnalyticVector s) (z : fourierStrip s) :
    newtonVectorEval (u+v) z = newtonVectorEval u z + newtonVectorEval v z := rfl

theorem newtonAlgebraMap_eval {s : ℝ} (a : ℂ) (z : fourierStrip s) :
    (algebraMap ℂ (NewtonAnalytic s) a).val z = a := by
  change algebraMap ℂ (StripFunction s) a z = a
  rw [BoundedContinuousFunction.algebraMap_apply, smul_eq_mul, mul_one]

/-- If the table entries are the five actual ambient Hessian columns
at the phase, the analytic directional response is precisely that
Hessian applied to the physical state and parameter correction. -/
theorem newtonColumnResponse_actual {R s : ℝ} (hs : s ≤ R) (T : NewtonAmbientColumnTable s)
    (p : NewtonPhysicalVariation R) (z : fourierStrip s)
    (J : NewtonParameterizedState →L[ℂ] NewtonFrameVec)
    (h₁ : newtonVectorEval T.statePhase z = J (newtonTangentUnit,0,0))
    (h₂ : newtonVectorEval T.stateFast z = J (newtonFastUnit,0,0))
    (h₃ : newtonVectorEval T.stateSlow z = J (newtonSlowUnit,0,0))
    (h₄ : newtonVectorEval T.height z = J (0,1,0))
    (h₅ : newtonVectorEval T.angle z = J (0,0,1)) :
    newtonVectorEval (newtonColumnResponse hs T p) z =
      J (newtonVectorEval p.1 (stripInclusion hs z), p.2.1, p.2.2) := by
  let u := newtonVectorEval p.1 (stripInclusion hs z)
  let m := p.2.1
  let v := p.2.2
  have he : (u,m,v) =
      u.1 • ((newtonTangentUnit,0,0) : NewtonParameterizedState) +
      u.2.1 • (newtonFastUnit,0,0) + u.2.2 • (newtonSlowUnit,0,0) +
      m • (0,1,0) + v • (0,0,1) := by
    simp only [newtonTangentUnit,newtonFastUnit,newtonSlowUnit,Prod.smul_mk,Prod.mk_add_mk,
      smul_zero,smul_eq_mul,mul_one,mul_zero,add_zero,zero_add,Prod.mk.eta]
  change newtonVectorEval
    (newtonVectorLinMul T.statePhase (newtonRestrict hs p.1.1) +
      newtonVectorLinMul T.stateFast (newtonRestrict hs p.1.2.1) +
      newtonVectorLinMul T.stateSlow (newtonRestrict hs p.1.2.2) +
      newtonVectorLinMul T.height (algebraMap ℂ (NewtonAnalytic s) m) +
      newtonVectorLinMul T.angle (algebraMap ℂ (NewtonAnalytic s) v)) z = J (u,m,v)
  rw [he]
  simp only [newtonVectorEval_add, newtonVectorLinMul_eval, newtonAlgebraMap_eval, h₁,h₂,h₃,h₄,h₅,
    map_add, map_smul]
  rfl

#print axioms newtonEmbeddingDirection_actual_at
#print axioms newtonTangentDirection_bounds
#print axioms newtonColumnResponse_actual

end
end BasinCrisis
