import NT.DynamicalSystems.BasinCrisis.NewtonUniformSmallSeedAngleFamily
import NT.DynamicalSystems.BasinCrisis.NewtonLiteralScaledLimit

namespace BasinCrisis
namespace CoupledNewtonData

open Metric Set Filter
open scoped Topology

noncomputable section

/-- Analytic conjugacy and the neutral slow line sampled on the
actual limiting trajectory. -/
def NewtonLiteralAngleTrajectory.ScaledGeometry
    {A : NewtonDeckAmbient} {s w t a α L δ ε ρ r C σ σ₂ D : ℝ}
    {hw : 0 < w} {K E : ℕ → ℝ}
    (x : NewtonLiteralAngleTrajectory A s w α L δ ε ρ D hw K E)
    (tube : NewtonLiteralTubeData A a α L δ ε r C σ σ₂ ρ D)
    (hsa : s ≤ a) (ht : t < s) (hL : 3 ≤ L) : Prop :=
    ∃ Y : x.limit.AnalyticRead,
      x.limit.Real ∧ NewtonVectorReal Y.k ∧ NewtonStripReal Y.logScale ∧
      (∀ z : fourierStrip s, A.G (x.limit.tracePath z) = x.limit.traceLift ((z:ℂ)+(α:ℂ))) ∧
      let I := Y.admitted tube.jets hsa tube.room x.room
      let Z := newtonSampledColumns I ht α
      ∃ (hy : ∀ z, (1/2:ℝ) ≤ ‖Z.tangent.1.val z‖)
        (hnear : NearStripNormal t (Z.normal hy).stripValues L),
        let F := Z.solveSlowFrame α hy hL hnear
        let u := newtonRestrict ht.le Y.logScale
        NewtonStripReal F.P ∧ newtonSampleScaleDefect F u = 0 ∧
        ∀ z : fourierStrip t, Complex.exp (u.val z)*F.nSlow.val z =
          Complex.exp (u.val (stripTranslation t α z))

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4100 in
/-- Reconstruct the conjugacy and neutral slow line from the actual
limit in the paired family, rather than choosing a second
independent limit for the same rotation. -/
theorem NewtonLiteralAngleTrajectory.limit_geometry
    {A : NewtonDeckAmbient} {s w t a α L δ ε ρ r C σ σ₂ D : ℝ}
    {hw : 0 < w} {K E : ℕ → ℝ}
    (x : NewtonLiteralAngleTrajectory A s w α L δ ε ρ D hw K E)
    (tube : NewtonLiteralTubeData A a α L δ ε r C σ σ₂ ρ D)
    (hA : NewtonAmbientReal A) (hsa : s ≤ a) (ht : t < s) (hL : 3 ≤ L)
    (hE : Tendsto E atTop (𝓝 0)) :
    x.ScaledGeometry tube hsa ht hL := by
  unfold NewtonLiteralAngleTrajectory.ScaledGeometry
  obtain ⟨Y⟩ := x.analytic
  have hConj := literal_stage_limit_conjugacy tube.jets hsa tube.room hE x.tendsto_limit x.room
  obtain ⟨hy,hnear,hScale⟩ := literal_stage_limit_scale tube hsa hL ht x.states Y hE x.tendsto_limit x.room x.near
  let I := Y.admitted tube.jets hsa tube.room x.room
  let F := (newtonSampledColumns I ht α).solveSlowFrame α hy hL hnear
  have hI : I.Real := ⟨hA,Y.embedding_real x.real,x.real.2.2.2.1,x.real.2.2.2.2⟩
  have hN : NewtonNormalReal F.N := (newtonSampledColumns_real (α:=α) hI ht).normal_real (ht:=hy)
  refine ⟨Y,x.real,Y.embedding_real x.real,Y.scale_real x.real,hConj,hy,hnear,F.slope_real hN,hScale,?_⟩
  intro z
  exact congrArg Prod.snd (scaled_slow_vector_of_zero _ _ hScale z)

#print axioms NewtonLiteralAngleTrajectory.limit_geometry

end
end CoupledNewtonData
end BasinCrisis
