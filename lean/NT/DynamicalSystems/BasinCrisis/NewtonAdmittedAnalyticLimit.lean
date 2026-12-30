import NT.DynamicalSystems.BasinCrisis.NewtonTraceConjugacyLimit
import NT.DynamicalSystems.BasinCrisis.NewtonSampledReality

namespace BasinCrisis
namespace CoupledNewtonData

open Set Metric
open scoped ComplexConjugate
noncomputable section

/-- Evaluation of the physical path is nonexpansive with respect to
the metric on the bounded strip observations. -/
theorem NewtonLimitState.tracePath_dist_le {s : ℝ} (x y : NewtonLimitState s) (z : fourierStrip s) :
    dist (x.tracePath z) (y.tracePath z) ≤ dist x y := by
  obtain ⟨hX,_,_,hμ,hν⟩ := newtonActive_dist_components (x:=x) (y:=y) le_rfl
  unfold NewtonLimitState.tracePath NewtonLimitState.traceLift newtonTraceExtend
  rw [dif_pos z.property,dif_pos z.property,dist_eq_norm]
  change max ‖newtonReferenceCircle z+x.1 z-(newtonReferenceCircle z+y.1 z)‖
    (max ‖x.2.2.2.1-y.2.2.2.1‖ ‖x.2.2.2.2-y.2.2.2.2‖) ≤ dist x y
  rw [add_sub_add_left_eq_sub]
  exact max_le (((x.1-y.1).norm_coe_le_norm z).trans hX) (max_le hμ hν)

/-- Turn the reconstructed analytic limit into the actual path
used for sampling the ambient normal block. -/
def NewtonLimitState.AnalyticRead.admitted {s a α r C D : ℝ} {A : NewtonDeckAmbient}
    {x : NewtonLimitState s} (Y : x.AnalyticRead)
    (jets : NewtonUniformSeedJets A a α r C) (hs : s ≤ a) (hd : D ≤ r)
    (hRoom : dist x (newtonActiveSeed s α) ≤ D) : NewtonAdmissiblePath s := by
  have he (z : ℂ) (hz : z ∈ fourierStrip s) :
      newtonLiftPath Y.k x.2.2.2.1 x.2.2.2.2 z = x.tracePath z := by
    unfold newtonLiftPath NewtonLimitState.tracePath
    rw [Y.lift z hz]
  have hb (z : ℂ) (hz : z ∈ fourierStrip s) :
      x.tracePath z ∈ closedBall (newtonSeedInput α z) r :=
    (x.tracePath_seed_dist hRoom ⟨z,hz⟩).trans hd
  refine ⟨A,Y.k,x.2.2.2.1,x.2.2.2.2,?_,C,C,?_,?_⟩
  · intro z hz
    rw [he z hz]
    exact jets.tube z (hz.le.trans hs) (hb z hz)
  · intro z hz
    rw [he z hz]
    exact jets.first z (hz.le.trans hs) _ (hb z hz)
  · intro z hz
    rw [he z hz]
    exact jets.second z (hz.le.trans hs) _ (hb z hz)

theorem NewtonLimitState.AnalyticRead.admitted_tracePath {s a α r C D : ℝ}
    {A : NewtonDeckAmbient} {x : NewtonLimitState s} (Y : x.AnalyticRead)
    (jets : NewtonUniformSeedJets A a α r C) (hs : s ≤ a) (hd : D ≤ r)
    (hRoom : dist x (newtonActiveSeed s α) ≤ D) (z : fourierStrip s) :
    let I := Y.admitted jets hs hd hRoom
    newtonLiftPath I.k I.μ I.ν z = x.tracePath z := by
  change (newtonLiftEmbedding Y.k z,x.2.2.2.1,x.2.2.2.2) = (x.traceLift z,x.2.2.2.1,x.2.2.2.2)
  rw [Y.lift z z.property]

theorem NewtonLimitState.AnalyticRead.restrict_observation {s t : ℝ} {x : NewtonLimitState s}
    (Y : x.AnalyticRead) (ht : t < s) :
    newtonActiveSample ht Y.k (newtonRestrict ht.le Y.logScale) x.2.2.2.1 x.2.2.2.2 =
      newtonActiveRestrict ht.le x := by
  apply Prod.ext
  · apply BoundedContinuousFunction.ext
    intro z
    have e := congrArg (fun f : BoundedContinuousFunction (fourierStrip s) NewtonFrameVec =>
      f (stripInclusion ht.le z)) Y.displacement
    exact e
  · refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · apply BoundedContinuousFunction.ext
      intro z
      exact (newtonLiftEmbedding_hasDerivAt ht Y.k z).unique (Y.tangent (stripInclusion ht.le z))
    · apply BoundedContinuousFunction.ext
      intro z
      exact congrArg (fun f : StripFunction s => f (stripInclusion ht.le z)) Y.scale

theorem NewtonLimitState.AnalyticRead.embedding_real {s : ℝ} {x : NewtonLimitState s}
    (Y : x.AnalyticRead) (hx : x.Real) : NewtonVectorReal Y.k := by
  have hEval (z : fourierStrip s) : newtonVectorEval Y.k (newtonConjPoint s z) =
      star (newtonVectorEval Y.k z) := by
    have hv (z : fourierStrip s) : newtonVectorEval Y.k z = x.1 z :=
      congrArg (fun f : BoundedContinuousFunction (fourierStrip s) NewtonFrameVec => f z) Y.displacement
    rw [hv,hv]
    exact hx.1 z
  have aux (f : NewtonAnalytic s) (he : ∀ z, f.val (newtonConjPoint s z) = conj (f.val z)) :
      NewtonStripReal f := by
    apply Subtype.ext
    ext z
    change conj (f.val (newtonConjPoint s z)) = f.val z
    rw [he,Complex.conj_conj]
  exact ⟨aux _ (fun z => congrArg Prod.fst (hEval z)),
    aux _ (fun z => congrArg (fun a : NewtonFrameVec => a.2.1) (hEval z)),
    aux _ (fun z => congrArg (fun a : NewtonFrameVec => a.2.2) (hEval z))⟩

theorem NewtonLimitState.AnalyticRead.scale_real {s : ℝ} {x : NewtonLimitState s}
    (Y : x.AnalyticRead) (hx : x.Real) : NewtonStripReal Y.logScale := by
  apply Subtype.ext
  ext z
  change conj (Y.logScale.val (newtonConjPoint s z)) = Y.logScale.val z
  rw [Y.scale,hx.2.2.1,Complex.conj_conj]

#print axioms NewtonLimitState.tracePath_dist_le
#print axioms NewtonLimitState.AnalyticRead.admitted_tracePath
#print axioms NewtonLimitState.AnalyticRead.restrict_observation
#print axioms NewtonLimitState.AnalyticRead.embedding_real
#print axioms NewtonLimitState.AnalyticRead.scale_real

end
end CoupledNewtonData
end BasinCrisis
