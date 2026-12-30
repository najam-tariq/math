import NT.DynamicalSystems.BasinCrisis.NewtonAnalyticTraceLimit
import NT.DynamicalSystems.BasinCrisis.NewtonRealLimit

namespace BasinCrisis
namespace CoupledNewtonData

open Set Filter
open scoped Topology
noncomputable section

/-- The analytic limit is an actual periodic strip embedding and
log scale. Its lift has the limiting tracked tangent. -/
structure NewtonLimitState.AnalyticRead {s : ℝ} (x : NewtonLimitState s) where
  k : NewtonAnalyticVector s
  logScale : NewtonAnalytic s
  displacement : newtonVectorBounded k = x.1
  scale : logScale.val = x.2.2.1
  lift : ∀ z ∈ fourierStrip s, newtonLiftEmbedding k z = x.traceLift z
  tangent : ∀ z : fourierStrip s, HasDerivAt (newtonLiftEmbedding k) (x.2.1 z) (z:ℂ)

private def analyticTraceCoord {s : ℝ} {x : NewtonLimitState s} (hx : x.AnalyticTrace)
    (q : NewtonFrameVec →L[ℂ] ℂ) : NewtonAnalytic s := by
  let f := q.compLeftContinuousBounded (fourierStrip s) x.1
  have href : DifferentiableOn ℂ newtonReferenceCircle (fourierStrip s) :=
    fun z _ => (newtonReferenceCircle_derivative z).differentiableAt.differentiableWithinAt
  have hk : DifferentiableOn ℂ (newtonTraceExtend x.1) (fourierStrip s) := by
    have hd := hx.lift.sub href
    apply hd.congr
    intro z _
    simp only [Pi.sub_apply,NewtonLimitState.traceLift,add_sub_cancel_left]
  have e (z : ℂ) (hz : z ∈ fourierStrip s) :
      stripExtend f z = q (newtonTraceExtend x.1 z) := by
    rw [stripExtend_apply _ hz,newtonTraceExtend,dif_pos hz]
    rfl
  refine ⟨f,(q.differentiable.comp_differentiableOn hk).congr e,?_⟩
  intro z
  let w := stripTranslation s 1 z
  have hDeck := hx.deck z z.property
  have hRef : newtonReferenceCircle ((z:ℂ)+1) = newtonReferenceCircle z + newtonTangentUnit := by
    simp [newtonReferenceCircle,newtonTangentUnit,Prod.mk_add_mk]
  unfold NewtonLimitState.traceLift at hDeck
  rw [hRef] at hDeck
  have hn : newtonTraceExtend x.1 (w:ℂ) = newtonTraceExtend x.1 (z:ℂ) := by
    change newtonTraceExtend x.1 ((z:ℂ)+1) = _
    exact add_left_cancel (a:=newtonReferenceCircle z+newtonTangentUnit)
      (hDeck.trans (by abel))
  have hf : x.1 w = x.1 z := by
    simpa only [newtonTraceExtend,dif_pos w.property,dif_pos z.property] using hn
  exact congrArg q hf

/-- Reconstruct the ambient analytic data on the limiting width.
The observation-space derivative statement is transported by local
equality of the two literal lifts. -/
def NewtonLimitState.AnalyticTrace.read {s : ℝ} {x : NewtonLimitState s} (hx : x.AnalyticTrace) :
    x.AnalyticRead := by
  let fst := ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)
  let snd := ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ)
  let fast := (ContinuousLinearMap.fst ℂ ℂ ℂ).comp snd
  let slow := (ContinuousLinearMap.snd ℂ ℂ ℂ).comp snd
  let k := (analyticTraceCoord hx fst,analyticTraceCoord hx fast,analyticTraceCoord hx slow)
  have huE : stripExtend x.2.2.1 = newtonTraceExtend x.2.2.1 := by
    classical
    funext z
    by_cases hz : z ∈ fourierStrip s <;> simp [stripExtend,newtonTraceExtend,hz]
  have hu0 : StripHolomorphic x.2.2.1 := by
    unfold StripHolomorphic
    rw [huE]
    exact hx.scale
  let u : NewtonAnalytic s := ⟨x.2.2.1,hu0,hx.scalePeriod⟩
  have hk : newtonVectorBounded k = x.1 := by
    apply BoundedContinuousFunction.ext
    intro z
    exact Prod.ext rfl (Prod.ext rfl rfl)
  have hl (z : ℂ) (hz : z ∈ fourierStrip s) : newtonLiftEmbedding k z = x.traceLift z := by
    unfold newtonLiftEmbedding NewtonLimitState.traceLift newtonTraceExtend
    rw [dif_pos hz,stripExtend_apply _ hz,stripExtend_apply _ hz,stripExtend_apply _ hz]
    change (z+(x.1 ⟨z,hz⟩).1,(x.1 ⟨z,hz⟩).2.1,(x.1 ⟨z,hz⟩).2.2) = newtonReferenceCircle z+x.1 ⟨z,hz⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp only [newtonReferenceCircle,Prod.fst_add,Prod.snd_add,zero_add]
  refine ⟨k,u,hk,rfl,hl,?_⟩
  intro z
  apply (hx.tangent z).congr_of_eventuallyEq
  filter_upwards [(isOpen_fourierStrip s).mem_nhds z.property] with w hw
  exact hl w hw

/-- The real observation-space limit of genuine sampled iterates
has an analytic embedding and log scale and the right tangent. -/
theorem NewtonLimitState.analyticRead_of_tendsto {s : ℝ} {x : ℕ → NewtonLimitState s} {y : NewtonLimitState s}
    (h : Tendsto x atTop (𝓝 y)) (hx : ∀ n, (x n).AnalyticTrace) :
    Nonempty y.AnalyticRead :=
  ⟨(NewtonLimitState.analyticTrace_of_tendsto h hx).read⟩

#print axioms NewtonLimitState.AnalyticTrace.read
#print axioms NewtonLimitState.analyticRead_of_tendsto

end
end CoupledNewtonData
end BasinCrisis
