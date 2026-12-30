import NT.DynamicalSystems.BasinCrisis.NewtonLiteralMeshLimit
import NT.DynamicalSystems.BasinCrisis.NewtonStageLimitConjugacy

namespace BasinCrisis
namespace CoupledNewtonData

open Set Metric
noncomputable section

/-- The literal seed yields a real analytic invariant lifted circle
for the nearby ambient lift, under the stated tube and smallness
conditions. The log-scale residual is treated separately. -/
theorem literal_analytic_conjugacy_from_small_seed
    {Ambient : NewtonDeckAmbient} {s w a α L δ ε r C D γ τ ηref : ℝ} {n : ℕ}
    (hA : NewtonAmbientReal Ambient)
    (hs : 0 < s) (hw : 0 < w) (ha : s+w ≤ 1) (hOuter : newtonFiveOuter s w 0 ≤ a)
    (hL : 3 ≤ L) (hε : 0 < ε) (hC : 0 ≤ C) (hD : 0 < D)
    (hγ : 0 < γ) (hα : α ∈ diophantineAngles γ τ) (hn : τ ≤ n) :
    ∃ b σ₀ : ℝ, 0 < b ∧ 0 < σ₀ ∧
      ∀ σ σ₂ ρ : ℝ, 0 ≤ σ → σ ≤ σ₀ → ρ ≤ b → σ₂+C*D ≤ b →
        NewtonLiteralTubeData Ambient a α L δ ε r C σ σ₂ ρ D →
        (∀ z ∈ fourierStrip (newtonMeasuredOuter s w 0),
          ‖Ambient.G (newtonSeedInput α z) -
            complexLiteralReference L δ ε ηref (newtonSeedInput α z)‖ ≤ σ) →
        ∃ xLim : NewtonLimitState s, xLim.Real ∧ Nonempty xLim.AnalyticRead ∧
          dist xLim (newtonActiveSeed s α) ≤ D ∧
          ∀ z : fourierStrip s, Ambient.G (xLim.tracePath z) = xLim.traceLift ((z:ℂ)+(α:ℂ)) := by
  obtain ⟨b,σ₀,hb,hσ₀,hSolved⟩ :=
    literal_mesh_limit_from_small_seed (ηref:=ηref) hA hs hw ha hOuter hL hε hC hD hγ hα hn
  refine ⟨b,σ₀,hb,hσ₀,?_⟩
  intro σ σ₂ ρ hσ hσSmall hρ hRoom tube hValue
  obtain ⟨E,x,xLim,hE,hlim,hReal,hRead,hDist,_⟩ :=
    hSolved σ σ₂ ρ hσ hσSmall hρ hRoom tube hValue
  have hsa : s ≤ a := by
    have hh := newtonMesh_lower s (show 0 < 6*w/5 by positivity) 0
    exact hh.le.trans hOuter
  exact ⟨xLim,hReal,hRead,hDist,literal_stage_limit_conjugacy tube.jets hsa tube.room hE hlim hDist⟩

#print axioms literal_analytic_conjugacy_from_small_seed

end
end CoupledNewtonData
end BasinCrisis
