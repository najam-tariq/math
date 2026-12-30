import NT.DynamicalSystems.BasinCrisis.NewtonActiveStripState
import NT.DynamicalSystems.BasinCrisis.NewtonLiteralReference
import Mathlib.Analysis.Complex.LocallyUniformLimit

namespace BasinCrisis
namespace CoupledNewtonData

open Set Filter
open scoped Topology
noncomputable section

/-- Extend a bounded continuous observation to the complex plane.
Its values off the working strip are never used for differentiation
on the open strip. -/
def newtonTraceExtend {s : ℝ} {E : Type*} [NormedAddCommGroup E]
    (f : BoundedContinuousFunction (fourierStrip s) E) (z : ℂ) : E := by
  classical
  exact if hz : z ∈ fourierStrip s then f ⟨z,hz⟩ else 0

theorem newtonTraceExtend_uniform {s : ℝ} {E : Type*} [NormedAddCommGroup E]
    {f : ℕ → BoundedContinuousFunction (fourierStrip s) E}
    {g : BoundedContinuousFunction (fourierStrip s) E}
    (h : Tendsto f atTop (𝓝 g)) :
    TendstoUniformlyOn (fun n => newtonTraceExtend (f n)) (newtonTraceExtend g) atTop (fourierStrip s) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp h ε hε] with n hn
  intro z hz
  simp only [newtonTraceExtend,dif_pos hz]
  rw [dist_comm,dist_eq_norm]
  exact (((f n-g).norm_coe_le_norm ⟨z,hz⟩)).trans_lt (by rwa [dist_eq_norm] at hn)

def NewtonLimitState.traceLift {s : ℝ} (x : NewtonLimitState s) (z : ℂ) : NewtonFrameVec :=
  newtonReferenceCircle z+newtonTraceExtend x.1 z

/-- The limiting observations are analytic and periodic in the
appropriate lifted sense, and the separately tracked tangent is
the derivative of the limit embedding itself. -/
structure NewtonLimitState.AnalyticTrace {s : ℝ} (x : NewtonLimitState s) : Prop where
  lift : DifferentiableOn ℂ x.traceLift (fourierStrip s)
  scale : DifferentiableOn ℂ (newtonTraceExtend x.2.2.1) (fourierStrip s)
  deck : ∀ z ∈ fourierStrip s, x.traceLift (z+1) = x.traceLift z+newtonTangentUnit
  scalePeriod : StripPeriodic x.2.2.1
  tangent : ∀ z : fourierStrip s, HasDerivAt x.traceLift (x.2.1 z) (z:ℂ)

theorem newtonActiveSample_analyticTrace {R s : ℝ} (h : s < R)
    (k : NewtonAnalyticVector R) (u : NewtonAnalytic s) (μ ν : ℂ) :
    (newtonActiveSample h k u μ ν).AnalyticTrace := by
  let x := newtonActiveSample h k u μ ν
  have he (z : ℂ) (hz : z ∈ fourierStrip s) :
      x.traceLift z = newtonLiftEmbedding k z := by
    have hzR : z ∈ fourierStrip R := lt_trans hz h
    unfold NewtonLimitState.traceLift newtonTraceExtend newtonLiftEmbedding
    rw [dif_pos hz,stripExtend_apply _ hzR,stripExtend_apply _ hzR,stripExtend_apply _ hzR]
    change ((z:ℂ),0,0)+newtonVectorEval k (stripInclusion h.le ⟨z,hz⟩) =
      (z+k.1.val (stripInclusion h.le ⟨z,hz⟩),_,_)
    simp only [newtonVectorEval,Prod.mk_add_mk,zero_add]
    rfl
  have hs : newtonTraceExtend u.val = stripExtend u.val := by
    classical
    funext z
    by_cases hz : z ∈ fourierStrip s <;> simp [newtonTraceExtend,stripExtend,hz]
  have ha : DifferentiableOn ℂ (newtonTraceExtend u.val) (fourierStrip s) := hs.symm ▸ u.property.1
  refine ⟨(newtonLiftEmbedding_differentiable k).mono (fun _ hz => lt_trans hz h) |>.congr he,
    ha,?_,u.property.2,?_⟩
  · intro z hz
    have hz' : z+1 ∈ fourierStrip s := by simpa using strip_real_add_mem hz 1
    rw [he _ hz',he _ hz,newtonLiftEmbedding_deck]
  · intro z
    apply (newtonLiftEmbedding_hasDerivAt h k z).congr_of_eventuallyEq
    filter_upwards [(isOpen_fourierStrip s).mem_nhds z.property] with w hw
    exact he w hw

private theorem traceLift_uniform {s : ℝ} {x : ℕ → NewtonLimitState s} {y : NewtonLimitState s}
    (h : Tendsto x atTop (𝓝 y)) :
    TendstoUniformlyOn (fun n => (x n).traceLift) y.traceLift atTop (fourierStrip s) := by
  have he := newtonTraceExtend_uniform (continuous_fst.continuousAt.tendsto.comp h)
  rw [Metric.tendstoUniformlyOn_iff] at he ⊢
  intro ε hε
  filter_upwards [he ε hε] with n hn z hz
  exact (dist_add_left _ _ _).trans_lt (hn z hz)

theorem NewtonLimitState.analyticTrace_of_tendsto {s : ℝ} {x : ℕ → NewtonLimitState s} {y : NewtonLimitState s}
    (h : Tendsto x atTop (𝓝 y)) (hx : ∀ n, (x n).AnalyticTrace) : y.AnalyticTrace := by
  have hLift := (traceLift_uniform h).tendstoLocallyUniformlyOn
  have hScale : TendstoLocallyUniformlyOn (fun n => newtonTraceExtend (x n).2.2.1)
      (newtonTraceExtend y.2.2.1) atTop (fourierStrip s) :=
    (newtonTraceExtend_uniform
      ((continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp h)).tendstoLocallyUniformlyOn
  have hHl := hLift.differentiableOn (Eventually.of_forall fun n => (hx n).lift) (isOpen_fourierStrip s)
  have hHs := hScale.differentiableOn (Eventually.of_forall fun n => (hx n).scale) (isOpen_fourierStrip s)
  refine ⟨hHl,hHs,?_,?_,?_⟩
  · intro z hz
    have hz' : z+1 ∈ fourierStrip s := by simpa using strip_real_add_mem hz 1
    have hl := hLift.tendsto_at hz'
    have hr := (hLift.tendsto_at hz).add
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => newtonTangentUnit) atTop (𝓝 newtonTangentUnit))
    have hl' := hl.congr' (Eventually.of_forall fun n => (hx n).deck z hz)
    exact tendsto_nhds_unique hl' hr
  · intro z
    let w := stripTranslation s 1 z
    have hl := hScale.tendsto_at w.property
    have hr := hScale.tendsto_at z.property
    have hl' : Tendsto (fun n => newtonTraceExtend (x n).2.2.1 z) atTop
        (𝓝 (newtonTraceExtend y.2.2.1 w)) := hl.congr' (Eventually.of_forall fun n => by
      simpa only [newtonTraceExtend,dif_pos w.property,dif_pos z.property] using (hx n).scalePeriod z)
    have hEq := tendsto_nhds_unique hl' hr
    simpa only [newtonTraceExtend,dif_pos w.property,dif_pos z.property] using hEq
  · intro z
    have hd := (hLift.deriv (Eventually.of_forall fun n => (hx n).lift)
      (isOpen_fourierStrip s)).tendsto_at z.property
    have ht : Tendsto (fun n => (x n).2.1 z) atTop (𝓝 (y.2.1 z)) :=
      (((continuous_eval_const z).comp (continuous_fst.comp continuous_snd)).continuousAt.tendsto.comp h)
    have hd' : Tendsto (fun n => (x n).2.1 z) atTop (𝓝 (deriv y.traceLift z)) :=
      hd.congr' (Eventually.of_forall fun n => (hx n).tangent z |>.deriv)
    have he := tendsto_nhds_unique hd' ht
    exact he ▸ (hHl.differentiableAt ((isOpen_fourierStrip s).mem_nhds z.property)).hasDerivAt

#print axioms newtonTraceExtend_uniform
#print axioms newtonActiveSample_analyticTrace
#print axioms NewtonLimitState.analyticTrace_of_tendsto

end
end CoupledNewtonData
end BasinCrisis
