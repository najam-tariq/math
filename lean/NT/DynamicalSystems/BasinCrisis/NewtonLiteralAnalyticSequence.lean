import NT.DynamicalSystems.BasinCrisis.NewtonRealizedLiteralStage
import NT.DynamicalSystems.BasinCrisis.NewtonRealizedMeshSequence
import NT.DynamicalSystems.BasinCrisis.NewtonLiteralMeshBudgets

namespace BasinCrisis
namespace CoupledNewtonData

open Set Filter Finset Metric NewtonOldState
open scoped Topology
noncomputable section

private theorem work_outer_le_initial (s : ℝ) {w : ℝ} (hw : 0 < w) (i : ℕ) :
    newtonFiveWork s w i 0 ≤ newtonFiveOuter s w 0 := by
  rw [newtonFiveWork,newtonWorkWidth_outer]
  unfold newtonFiveOuter newtonMeshWidth
  have h := mul_le_mul_of_nonneg_left
    (pow_le_one₀ (n:=i) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)) hw.le
  norm_num
  linarith

/-- Construct the real analytic Newton sequence from the initialized
literal seed and its uniform mesh budgets. Each stage contains the two
actual residual certificates. Its observed limit has an analytic
periodic displacement, log scale and the actual limiting tangent. -/
theorem literal_analytic_mesh_with_budgets
    {Ambient : NewtonDeckAmbient} {s w a α L δ ε r C σ σ₂ ρ D γ τ : ℝ} {n : ℕ}
    (hs : 0 < s) (hw : 0 < w) (ha : s+w ≤ 1) (hOuter : newtonFiveOuter s w 0 ≤ a)
    (hγ : 0 < γ) (hα : α ∈ diophantineAngles γ τ) (hn : τ ≤ n) (hε : 0 < ε)
    (tube : NewtonLiteralTubeData Ambient a α L δ ε r C σ σ₂ ρ D)
    (K E movement : ℕ → ℝ) (budget : NewtonLiteralMeshBudgets s w ε ρ C σ₂ D γ n K E movement)
    (seed : NewtonLiteralStage Ambient s w α L (E 0) hw 0)
    (hInit : seed.view = newtonActiveSeed (newtonFiveWork s w 0 0) α) :
    ∃ (x : ∀ i, NewtonLiteralStage Ambient s w α L (E i) hw i) (xLim : NewtonLimitState s), x 0 = seed ∧
      (∀ i, dist (x i).view (newtonActiveSeed (newtonFiveWork s w i 0) α) ≤ ∑ j ∈ range i, movement j) ∧
      Tendsto (fun i => newtonActiveRestrict
        (newtonWorkWidth_above_fixed (m:=5) (i:=0) (n:=i) hw (by decide) (by decide)).le (x i).view)
        atTop (𝓝 xLim) ∧
      xLim.Real ∧ Nonempty xLim.AnalyticRead ∧ dist xLim (newtonActiveSeed s α) ≤ D ∧
      ∀ i, Nonempty (NewtonLiteralStepWitness (x i) (x (i+1)) δ ε ρ (K i)) := by
  let width (i : ℕ) := newtonFiveWork s w i 0
  let Y (i : ℕ) := NewtonLiteralStage Ambient s w α L (E i) hw i
  let view (i : ℕ) (x : Y i) := x.view
  have hlo (i : ℕ) : s ≤ width i :=
    (newtonWorkWidth_above_fixed (m:=5) (i:=0) (n:=i) hw (by decide) (by decide)).le
  have hStep (i : ℕ) (x : Y i)
      (hState : dist (view i x) (newtonActiveSeed (width i) α) ≤ ∑ j ∈ range i, movement j) :
      ∃ y : Y (i+1), dist (newtonActiveRestrict (newtonWorkAtStep_restart_le hw i) (view i x))
        (view (i+1) y) ≤ movement i ∧ Nonempty (NewtonLiteralStepWitness x y δ ε ρ (K i)) := by
    let d := ∑ j ∈ range i, movement j
    have hd₀ : 0 ≤ d := Finset.sum_nonneg (fun j _ => budget.move_nonneg j)
    have hs' : d+movement i ≤ D := by
      rw [show d+movement i = ∑ j ∈ range (i+1), movement j by unfold d; rw [sum_range_succ]]
      exact (budget.move_sum.sum_le_tsum _ (fun j _ => budget.move_nonneg j)).trans budget.move_room
    have hdD : d ≤ D := (le_add_of_nonneg_right (budget.move_nonneg i)).trans hs'
    obtain ⟨y,hy,hLink⟩ := literal_stage_next hs ha x tube ((work_outer_le_initial s hw i).trans hOuter) hState
      hγ hα hn hε (budget.error_nonneg i) (budget.coeff i) (budget.jet i) (budget.pivot i)
      (budget.losses i) (budget.cauchy i) (budget.outerCauchy i) (budget.active i) (budget.firstTwo i)
      (budget.third i d hd₀ hdD) ((add_le_add (le_refl d) (budget.move_cost i)).trans hs') (budget.error_cost i)
    exact ⟨y,hy.trans (budget.move_cost i),hLink⟩
  have hAnalytic (i : ℕ) (x : Y i) : (newtonActiveRestrict (hlo i) (view i x)).AnalyticTrace := by
    let h := newtonMeasuredActive_lt s hw i
    change (newtonActiveRestrict (hlo i) (newtonActiveSample h x.path.k x.old.scaleLog x.path.μ x.path.ν)).AnalyticTrace
    rw [newtonActiveSample_restrict]
    exact newtonActiveSample_analyticTrace _ _ _ _ _
  have hReal (i : ℕ) (x : Y i) : (view i x).Real :=
    newtonActiveSample_real _ x.path_real.embedding x.scale_real x.path_real.height x.path_real.angle
  exact newton_realized_mesh_sequence width (newtonWorkAtStep_restart_le hw) hlo view (fun i x y => Nonempty (NewtonLiteralStepWitness x y δ ε ρ (K i))) seed hInit movement
    budget.move_nonneg budget.move_sum budget.move_room hStep hAnalytic hReal

#print axioms literal_analytic_mesh_with_budgets

end
end CoupledNewtonData
end BasinCrisis
