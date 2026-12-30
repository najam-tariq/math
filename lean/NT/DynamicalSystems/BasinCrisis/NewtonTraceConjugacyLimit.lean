import NT.DynamicalSystems.BasinCrisis.NewtonReadAnalyticLimit
import NT.DynamicalSystems.BasinCrisis.NewtonUniformSeedJets
import NT.DynamicalSystems.BasinCrisis.NewtonActiveNeighborhood

namespace BasinCrisis
namespace CoupledNewtonData

open Set Filter Metric
open scoped Topology
noncomputable section

def NewtonLimitState.tracePath {s : ℝ} (x : NewtonLimitState s) (z : ℂ) : NewtonParameterizedState :=
  (x.traceLift z,x.2.2.2.1,x.2.2.2.2)

theorem NewtonLimitState.traceLift_tendsto {s : ℝ} {x : ℕ → NewtonLimitState s} {y : NewtonLimitState s}
    (h : Tendsto x atTop (𝓝 y)) {z : ℂ} (hz : z ∈ fourierStrip s) :
    Tendsto (fun n => (x n).traceLift z) atTop (𝓝 (y.traceLift z)) := by
  have hd := (newtonTraceExtend_uniform (continuous_fst.continuousAt.tendsto.comp h)).tendsto_at hz
  exact tendsto_const_nhds.add hd

theorem NewtonLimitState.tracePath_tendsto {s : ℝ} {x : ℕ → NewtonLimitState s} {y : NewtonLimitState s}
    (h : Tendsto x atTop (𝓝 y)) {z : ℂ} (hz : z ∈ fourierStrip s) :
    Tendsto (fun n => (x n).tracePath z) atTop (𝓝 (y.tracePath z)) :=
  (NewtonLimitState.traceLift_tendsto h hz).prodMk_nhds
    (((continuous_snd.comp (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp h))

theorem NewtonLimitState.tracePath_seed_dist {s α D : ℝ} {x : NewtonLimitState s}
    (h : dist x (newtonActiveSeed s α) ≤ D) (z : fourierStrip s) :
    dist (x.tracePath z) (newtonSeedInput α z) ≤ D := by
  obtain ⟨hk,_,_,hm,hν⟩ := newtonActive_dist_components h
  change ‖x.1-0‖ ≤ D at hk
  change ‖x.2.2.2.1-0‖ ≤ D at hm
  change ‖x.2.2.2.2-(α:ℂ)‖ ≤ D at hν
  rw [sub_zero] at hk hm
  unfold NewtonLimitState.tracePath NewtonLimitState.traceLift newtonSeedInput newtonTraceExtend
  rw [dif_pos z.property,dist_eq_norm]
  change max ‖newtonReferenceCircle z + x.1 z-newtonReferenceCircle z‖
    (max ‖x.2.2.2.1-0‖ ‖x.2.2.2.2-(α:ℂ)‖) ≤ D
  rw [add_sub_cancel_left,sub_zero]
  exact max_le ((x.1.norm_coe_le_norm z).trans hk) (max_le hm hν)

theorem NewtonLimitState.tracePath_mem_tube {s a α r C D : ℝ} {A : NewtonDeckAmbient}
    (B : NewtonUniformSeedJets A a α r C) (hs : s ≤ a) (hd : D ≤ r) {x : NewtonLimitState s}
    (h : dist x (newtonActiveSeed s α) ≤ D) (z : fourierStrip s) :
    x.tracePath z ∈ A.tube :=
  B.tube z (z.property.le.trans hs) ((NewtonLimitState.tracePath_seed_dist h z).trans hd)

/-- The limiting analytic lift satisfies the actual conjugacy
equation if the conjugacy defects of the realized observations tend
to zero. Continuity is needed only at the limit point in the tube. -/
theorem NewtonLimitState.trace_limit_conjugacy {s α : ℝ} {A : NewtonDeckAmbient}
    {x : ℕ → NewtonLimitState s} {y : NewtonLimitState s} {E : ℕ → ℝ}
    (h : Tendsto x atTop (𝓝 y)) (hE : Tendsto E atTop (𝓝 0))
    (hy : ∀ z : fourierStrip s, y.tracePath z ∈ A.tube)
    (hdef : ∀ (n : ℕ) (z : fourierStrip s),
      ‖A.G ((x n).tracePath z) - (x n).traceLift ((z:ℂ)+(α:ℂ))‖ ≤ E n) :
    ∀ z : fourierStrip s, A.G (y.tracePath z) = y.traceLift ((z:ℂ)+(α:ℂ)) := by
  intro z
  have hzα : (z:ℂ)+(α:ℂ) ∈ fourierStrip s := strip_real_add_mem z.property α
  have hpath := NewtonLimitState.tracePath_tendsto h z.property
  have hg := ((A.analytic _ (hy z)).continuousAt.tendsto.comp hpath)
  have hd := hg.sub (NewtonLimitState.traceLift_tendsto h hzα)
  have hnorm := squeeze_zero (fun n => norm_nonneg _) (fun n => hdef n z) hE
  have hz₀ := tendsto_nhds_unique hd.norm hnorm
  exact sub_eq_zero.mp (norm_eq_zero.mp hz₀)

theorem newtonActiveSample_tracePath {R s : ℝ} (h : s < R) (k : NewtonAnalyticVector R)
    (u : NewtonAnalytic s) (μ ν : ℂ) (z : fourierStrip s) :
    (newtonActiveSample h k u μ ν).tracePath z = newtonLiftPath k μ ν z := by
  have hz : (z:ℂ) ∈ fourierStrip R := lt_trans z.property h
  unfold NewtonLimitState.tracePath NewtonLimitState.traceLift newtonTraceExtend newtonLiftPath newtonLiftEmbedding
  rw [dif_pos z.property,stripExtend_apply _ hz,stripExtend_apply _ hz,stripExtend_apply _ hz]
  refine Prod.ext ?_ ?_
  · change newtonReferenceCircle z+newtonVectorEval k (stripInclusion h.le z) =
      ((z:ℂ)+k.1.val (stripInclusion h.le z),k.2.1.val (stripInclusion h.le z),k.2.2.val (stripInclusion h.le z))
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp only [newtonReferenceCircle,newtonVectorEval,Prod.fst_add,Prod.snd_add,zero_add]
  · rfl

#print axioms NewtonLimitState.tracePath_mem_tube
#print axioms NewtonLimitState.trace_limit_conjugacy
#print axioms newtonActiveSample_tracePath

end
end CoupledNewtonData
end BasinCrisis
