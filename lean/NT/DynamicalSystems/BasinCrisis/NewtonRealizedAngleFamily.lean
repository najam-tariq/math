import NT.DynamicalSystems.BasinCrisis.NewtonPairedStepBudget
import NT.DynamicalSystems.BasinCrisis.NewtonLiteralAnalyticSequence
import NT.DynamicalSystems.BasinCrisis.NewtonAngularMeshLimit

namespace BasinCrisis
namespace CoupledNewtonData

open Metric Set Filter Finset
open scoped Topology

noncomputable section

/-- Every edge of this angle trajectory is the correction that
actually produced the next initialized mesh state. -/
structure NewtonLiteralAngleTrajectory (A : NewtonDeckAmbient) (s w α L δ ε ρ D : ℝ)
    (hw : 0 < w) (K E : ℕ → ℝ) where
  states : ∀ i, NewtonLiteralStage A s w α L (E i) hw i
  limit : NewtonLimitState s
  seed : (states 0).view = newtonActiveSeed (newtonFiveWork s w 0 0) α
  near : ∀ i, dist (states i).view (newtonActiveSeed (newtonFiveWork s w i 0) α) ≤ D
  tendsto_limit : Tendsto (fun i => newtonActiveRestrict
    (newtonWorkWidth_above_fixed (m:=5) (i:=0) (n:=i) hw (by decide) (by decide)).le (states i).view)
      atTop (𝓝 limit)
  real : limit.Real
  analytic : Nonempty limit.AnalyticRead
  room : dist limit (newtonActiveSeed s α) ≤ D
  saved : ∀ i, Nonempty (NewtonLiteralStepWitness (states i) (states (i+1)) δ ε ρ (K i))

theorem newtonCenterAngle_continuous {s : ℝ} (α : ℝ) :
    Continuous (newtonCenterAngle (s:=s) α) := by unfold newtonCenterAngle; fun_prop

/-- The centered limit comparison controls the entire observation,
not just the final angular parameter. -/
theorem literal_centered_observation_limit_bound
    {A : NewtonDeckAmbient} {s w α β L q p : ℝ} {hw : 0 < w} {m : ℕ} {K E move : ℕ → ℝ}
    (budget : NewtonAngleMeshBudgets q p m K E move)
    (X : ∀ i, NewtonLiteralStage A s w α L (E i) hw i)
    (Y : ∀ i, NewtonLiteralStage A s w β L (E i) hw i)
    (hPair : ∀ i, literalCenteredPairSize (X i) (Y i) ≤ ∑ j ∈ range i, move j*|α-β|)
    (hr : ∀ i, s ≤ newtonFiveWork s w i 0) (x y : NewtonLimitState s)
    (hx : Tendsto (fun i => newtonActiveRestrict (hr i) (X i).view) atTop (𝓝 x))
    (hy : Tendsto (fun i => newtonActiveRestrict (hr i) (Y i).view) atTop (𝓝 y)) :
    dist (newtonCenterAngle α x) (newtonCenterAngle β y) ≤ q*dist α β := by
  have hxc := (newtonCenterAngle_continuous (s:=s) α).continuousAt.tendsto.comp hx
  have hyc := (newtonCenterAngle_continuous (s:=s) β).continuousAt.tendsto.comp hy
  rw [Real.dist_eq]
  apply le_of_tendsto' (hxc.dist hyc)
  intro i
  have h := hPair i
  rw [← sum_mul] at h
  have hq := (budget.summable_moves.sum_le_tsum (range i) (fun j _ => budget.moves j)).trans budget.room
  change dist (newtonCenterAngle α (newtonActiveRestrict (hr i) (X i).view))
      (newtonCenterAngle β (newtonActiveRestrict (hr i) (Y i).view)) ≤ _
  rw [← newtonCenterAngle_restrict,← newtonCenterAngle_restrict]
  exact (newtonActiveRestrict_dist_le _ _ _).trans (h.trans (mul_le_mul_of_nonneg_right hq (abs_nonneg _)))

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 4700 in
/-- Run the paired induction for the actual family sampled from the
same budgets. There is no assertion of continuous choice of the
stage solutions: the common quantitative bounds give continuity
of their limiting centered observations. -/
theorem literal_realized_angle_family_from_budgets
    {A : NewtonDeckAmbient} {s w a L δ ε ρ r C σ σ₂ D γ τ : ℝ} {hw : 0 < w} {n : ℕ}
    {K E movement : ℕ → ℝ} {S : Set ℝ}
    (hs : 0 < s) (ha : s+w ≤ 1) (hOuter : newtonFiveOuter s w 0 ≤ a)
    (hγ : 0 < γ) (hDio : S ⊆ diophantineAngles γ τ) (hn : τ ≤ n) (hε : 0 < ε)
    (hRoom : ∀ α ∈ S, ∀ β ∈ S, ρ+2*|α-β|+D ≤ r)
    (tube : ∀ θ ∈ S, NewtonLiteralTubeData A a θ L δ ε r C σ σ₂ ρ D)
    (higher : ∀ θ ∈ S, NewtonProjectedScaleJets A a θ r C)
    (base : NewtonLiteralMeshBudgets s w ε ρ C σ₂ D γ n K E movement)
    (pair : NewtonAngleMeshBudgets (1/2) (newtonPairedLossPrefactor n) 1820 K E movement)
    (seed : ∀ θ ∈ S, NewtonLiteralStage A s w θ L (E 0) hw 0)
    (hSeed : ∀ θ (hθ : θ ∈ S), (seed θ hθ).view = newtonActiveSeed (newtonFiveWork s w 0 0) θ)
    (hInit : ∀ α (hα : α ∈ S) β (hβ : β ∈ S),
      NewtonLiteralPairResidual (seed α hα) (seed β hβ) (E 0*|α-β|)) :
    ∃ family : ∀ θ ∈ S, NewtonLiteralAngleTrajectory A s w θ L δ ε ρ D hw K E,
      (∀ θ (hθ : θ ∈ S), (family θ hθ).states 0 = seed θ hθ) ∧
      (∀ α (hα : α ∈ S) β (hβ : β ∈ S) i,
        NewtonLiteralPairResidual ((family α hα).states i) ((family β hβ).states i) (E i*|α-β|) ∧
        literalCenteredPairSize ((family α hα).states i) ((family β hβ).states i) ≤
          ∑ j ∈ range i, movement j*|α-β|) ∧
      ∀ α (hα : α ∈ S) β (hβ : β ∈ S),
        dist (newtonCenterAngle α (family α hα).limit) (newtonCenterAngle β (family β hβ).limit) ≤
          (1/2)*dist α β := by
  classical
  have make (θ : ℝ) (hθ : θ ∈ S) : ∃ f : NewtonLiteralAngleTrajectory A s w θ L δ ε ρ D hw K E,
      f.states 0 = seed θ hθ := by
    obtain ⟨x,y,h0,hnear,hy,hreal,hread,hroom,hwit⟩ :=
      literal_analytic_mesh_with_budgets hs hw ha hOuter hγ (hDio hθ) hn hε
        (tube θ hθ) K E movement base (seed θ hθ) (hSeed θ hθ)
    have hSeed' : (x 0).view = newtonActiveSeed (newtonFiveWork s w 0 0) θ := by rw [h0,hSeed]
    let f : NewtonLiteralAngleTrajectory A s w θ L δ ε ρ D hw K E :=
      ⟨x,y,hSeed',(fun i => (hnear i).trans
        ((base.move_sum.sum_le_tsum (range i) (fun j _ => base.move_nonneg j)).trans base.move_room)),
        hy,hreal,hread,hroom,hwit⟩
    exact ⟨f,h0⟩
  let family (θ : ℝ) (hθ : θ ∈ S) := Classical.choose (make θ hθ)
  have h0 (θ : ℝ) (hθ : θ ∈ S) : (family θ hθ).states 0 = seed θ hθ := Classical.choose_spec (make θ hθ)
  have hK (i : ℕ) : 0 ≤ K i := by linarith [base.coeff i]
  have hPair (α : ℝ) (hα : α ∈ S) (β : ℝ) (hβ : β ∈ S) :
      ∀ i, NewtonLiteralPairResidual ((family α hα).states i) ((family β hβ).states i) (E i*|α-β|) ∧
        literalCenteredPairSize ((family α hα).states i) ((family β hβ).states i) ≤
          ∑ j ∈ range i, movement j*|α-β| := by
    let x := family α hα
    let y := family β hβ
    have hi : NewtonLiteralPairResidual (x.states 0) (y.states 0) (E 0*|α-β|) := by
      change NewtonLiteralPairResidual ((family α hα).states 0) ((family β hβ).states 0) _
      rw [h0,h0]
      exact hInit α hα β hβ
    apply literal_two_angle_mesh_recurrence pair hK x.states y.states x.seed y.seed hi
    intro i hResidual hDist
    obtain ⟨P⟩ := x.saved i
    obtain ⟨Q⟩ := y.saved i
    exact literal_realized_pair_step_from_budgets P Q (tube α hα) (tube β hβ) (higher β hβ)
      base pair hs ha hOuter hγ (hDio hα) hn hε (hRoom α hα β hβ)
      (x.near i) (y.near i) hDist hResidual
  refine ⟨family,h0,hPair,?_⟩
  intro α hα β hβ
  let x := family α hα
  let y := family β hβ
  let hr (i : ℕ) : s ≤ newtonFiveWork s w i 0 :=
    (newtonWorkWidth_above_fixed (m:=5) (i:=0) (n:=i) hw (by decide) (by decide)).le
  exact literal_centered_observation_limit_bound pair x.states y.states (fun i => (hPair α hα β hβ i).2)
    hr x.limit y.limit x.tendsto_limit y.tendsto_limit

#print axioms literal_centered_observation_limit_bound
#print axioms literal_realized_angle_family_from_budgets

end
end CoupledNewtonData
end BasinCrisis
