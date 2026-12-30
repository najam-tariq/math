import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveTerminalStageBounds
import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveNestedIntervalStep

namespace AutonomousStrange.BaseProjective

open Set Function SeparatedExcursions
open scoped BigOperators
noncomputable section

/-- The split bands on any closed lift of the actual parent. -/
theorem TerminalOverlapStage.splitFibers_on_closure {ι : Type*}
    [LinearOrder ι] [OrderBot ι] [Fintype ι]
    {b : ℝ} {p : Parameter} (hb : 1 < b)
    {level : ι→Set UnitAddCircle} {size horizon : ι→ℕ}
    {previous parent : Set UnitAddCircle} {split next : ℕ}
    (hs : TerminalOverlapStage b p level size horizon previous parent split next)
    {S : Set ℝ} (hS : ∀ u∈S, (u:UnitAddCircle)∈parent) {u : ℝ} (hu : u∈closure S)
    {x y : UnitAddCircle} (hx : x∈firstContracting b) (hy : y∈firstExpanding b) :
    forwardSplitFiber p split next (u:UnitAddCircle) x∈firstContracting b ∧
    backwardSplitFiber p split next (u:UnitAddCircle) y∈firstExpanding b := by
  apply splitFibers_mem_on_closure b p split next hb S hu x y
  · intro v hv
    exact (hs.leg false _ (forwardPhaseSeed_mem b p _ next (hS v hv) hx)).splitGood
  · intro v hv
    exact (hs.leg true _ (backwardPhaseSeed_mem b p _ next (hS v hv) hy)).splitGood

/-- The actual longer fibers inherit the short chart on the closed
parent after the split. -/
theorem TerminalOverlapStage.curves_chart_on_closure {ι : Type*}
    [LinearOrder ι] [OrderBot ι] [Fintype ι]
    (b α τ : ℝ) (hb : 24 ≤ b)
    {level : ι→Set UnitAddCircle} {size horizon : ι→ℕ}
    {previous parent : Set UnitAddCircle} {split next : ℕ} (hsp : 0 < split) (hn : split ≤ next)
    {S : Set ℝ} (hS : ∀ u∈S, (u:UnitAddCircle)∈parent) :
    let a := scaleAnisotropy b (by linarith)
    let p : Parameter := (α,a,τ)
    TerminalOverlapStage b p level size horizon previous parent split next →
    (∀ u∈closure S, ∀ x∈firstContracting b, ∀ y∈firstExpanding b,
      dist (firstForwardStripCurve α a id (fun _ => τ) x split u) 0 < 1/4 ∧
      dist (firstBackwardStripCurve α a id (fun _ => τ) y split u) 0 < 1/4) →
    ∀ u∈closure S, ∀ x∈firstContracting b, ∀ y∈firstExpanding b,
      dist (firstForwardStripCurve α a id (fun _ => τ) x next u) 0 < 1/4 ∧
      dist (firstBackwardStripCurve α a id (fun _ => τ) y next u) 0 < 1/4 := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let a := scaleAnisotropy b hb₀
  intro hs hchart u hu x hx y hy
  obtain ⟨hF,hB⟩ := secondStripCurves_factor α a τ hsp hn u x y
  obtain ⟨hx',hy'⟩ := hs.splitFibers_on_closure (by linarith) hS hu hx hy
  rw [hF,hB]
  exact hchart u hu _ hx' _ hy'

/-- A mixed gap through the preceding return protects the last
ordinary forward step even on the closed lift. The terminal
precursor then gives a strictly interior split. -/
theorem TerminalOverlapStage.forwardSplit_interior {ι : Type*}
    [LinearOrder ι] [OrderBot ι] [Fintype ι]
    (b α τ : ℝ) (hb : 24 ≤ b)
    {level : ι→Set UnitAddCircle} {size horizon : ι→ℕ}
    {previous parent : Set UnitAddCircle} {split next : ℕ} (hsp : 0 < split) (hn : split < next)
    {S : Set ℝ} (hS : ∀ u∈S, (u:UnitAddCircle)∈parent)
    {h : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hmix : mixedSeedGap (closure parent) (firstCritical b τ) (α:UnitAddCircle) h split ε) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    TerminalOverlapStage b p level size horizon previous parent split next →
    ∀ u∈closure S, ∀ x∈firstContracting b,
      forwardSplitFiber p split next (u:UnitAddCircle) x∈interior (firstContracting b) := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  let k := next-split-1
  let t := next-1
  intro hs u hu x hx
  let Z (v : ℝ) := forwardPhaseSeed p next (v:UnitAddCircle) x
  refine forwardSplitFiber_interior_of_precursor b α τ hb hn S x ?_ ?_ u hu
  · intro v hv
    exact (hs.leg false _ (forwardPhaseSeed_mem b p _ next (hS v hv) hx)).forward_precursor_not_expanding
      (by linarith) hsp hn
  · intro v hv
    have hV : v∈((↑) : ℝ→UnitAddCircle) ⁻¹' closure parent := by
      apply closure_minimal _ (isClosed_closure.preimage (AddCircle.continuous_mk' (1:ℝ))) hv
      exact fun w hw => subset_closure (hS w hw)
    have htV : markedPhase p (Z v) false t∈closure parent := by
      change phaseOrbit p (backPhaseOrbit p (v:UnitAddCircle) (next-1)) (next-1)∈_
      simpa only [phaseOrbit,backPhaseOrbit,sub_add_cancel] using hV
    change phaseOrbit p (Z v).1 k∉firstCritical b τ
    intro hh
    have hp := (markedPhase_mixed_protection p (Z v) false h split ε hε hmix htV hh).1
    apply hp <;> dsimp only [k,t] <;> omega

#print axioms TerminalOverlapStage.splitFibers_on_closure
#print axioms TerminalOverlapStage.curves_chart_on_closure
#print axioms TerminalOverlapStage.forwardSplit_interior

end
end AutonomousStrange.BaseProjective
