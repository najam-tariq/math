import NT.DynamicalSystems.BasinCrisis.NewtonLiteralAnalyticSequence
import NT.DynamicalSystems.BasinCrisis.NewtonLiteralSeedState
import NT.DynamicalSystems.BasinCrisis.NewtonChooseMeshBudgets

namespace BasinCrisis
namespace CoupledNewtonData

open Set Filter Metric
open scoped Topology
noncomputable section

set_option maxHeartbeats 2100000 in
/-- The literal real Newton sequence, starting at the actual
reference-circle seed in the nearby lift. The initial smallness
threshold and the numerical cost are selected before sampling the
active frame. The two physical residual bounds tend to zero along
the analytic iterates. Their limiting observations reconstruct a
real analytic embedding, log scale, and derivative. -/
theorem literal_mesh_limit_from_small_seed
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
        ∃ (E : ℕ → ℝ) (x : ∀ i, NewtonLiteralStage Ambient s w α L (E i) hw i)
          (xLim : NewtonLimitState s),
          Tendsto E atTop (𝓝 0) ∧
          Tendsto (fun i => newtonActiveRestrict
            (newtonWorkWidth_above_fixed (m:=5) (i:=0) (n:=i) hw (by decide) (by decide)).le (x i).view)
            atTop (𝓝 xLim) ∧
          xLim.Real ∧ Nonempty xLim.AnalyticRead ∧ dist xLim (newtonActiveSeed s α) ≤ D ∧
          (∀ i, dist (x i).view (newtonActiveSeed (newtonFiveWork s w i 0) α) ≤ D) := by
  obtain ⟨b,σ₀,hb,_,hσ₀,hσ₁,choose⟩ :=
    choose_literal_mesh_budgets (n:=n) hs hw hε hC hD hγ
  refine ⟨b,σ₀,hb,hσ₀,?_⟩
  intro σ σ₂ ρ hσ hσsmall hρ hRoom tube hValue
  obtain ⟨K,E,movement,hInit,budget⟩ := choose ρ σ₂ tube.radius_nonneg hρ tube.Hessian.seed_error_nonneg hRoom
  let R := newtonMeasuredOuter s w 0
  let hRa : R ≤ a := hOuter
  let h := newtonMeasuredActive_lt s hw 0
  have hσρ : σ ≤ ρ := (le_add_of_nonneg_right (mul_nonneg hC hD.le)).trans tube.jetRoom
  obtain ⟨X,hDegree,_,hI,hLog,hSeed,hDef,hScale⟩ :=
    literal_seed_old_state Ambient hA tube hRa h hL hσ (hσsmall.trans hσ₁) hσρ hValue
  have h0 : 2*σ ≤ E 0 := (mul_le_mul_of_nonneg_left hσsmall (by norm_num)).trans hInit
  let seed : NewtonLiteralStage Ambient s w α L (E 0) hw 0 :=
    ⟨newtonLiteralSeedPath Ambient tube.jets hRa,rfl,X,hDegree,hI,hLog,
      fun z hz => (hDef z hz).trans (by linarith),hScale.trans h0⟩
  obtain ⟨x,xLim,_,hxNear,hLim,hReal,hRead,hDist,_⟩ :=
    literal_analytic_mesh_with_budgets hs hw ha hOuter hγ hα hn hε tube K E movement budget seed hSeed
  exact ⟨E,x,xLim,budget.error_limit,hLim,hReal,hRead,hDist,fun i =>
    (hxNear i).trans ((budget.move_sum.sum_le_tsum (Finset.range i) (fun j _ => budget.move_nonneg j)).trans budget.move_room)⟩

#print axioms literal_mesh_limit_from_small_seed

end
end CoupledNewtonData
end BasinCrisis
