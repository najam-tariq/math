/- Frozen reference for family 037. Keep separate from the candidate import graph. -/
import NT.DynamicalSystems.Synchronization.Consequences

namespace Mirollo

open Set MeasureTheory
noncomputable section

/-- The almost-everywhere assertion on this particular connected graph,
with the homogeneous rise curve and the source's immediate complete-reset
convention. A counterexample to this instance refutes the universal claim. -/
def InstancePrediction : Prop :=
  ∀ᵐ φ ∂volume.restrict phaseCube, EventualUnison 1 (phaseTimers φ)

/-- The exact connected-graph counterexample, with a full-dimensional
basin and no finite-time accumulation of its nonsynchronous events. -/
theorem mirollo_strogatz_counterexample :
    graph.Connected ∧
    StrictMono rise ∧ StrictConcaveOn ℝ (Icc 0 1) rise ∧
    IsOpen basin ∧ 0 < volume basin ∧
    ¬ InstancePrediction ∧
    (∀ φ∈basin, ¬EventualUnison 1 (phaseTimers φ) ∧
      ∀ T : ℝ, ∃ n : ℕ, ∃ q x,
        T<Real.log q ∧ ProperHistory 1 (phaseTimers φ) (1+3+3*n) q x) := by
  refine ⟨graph_connected,rise_strictMono,rise_strictConcave,basin_open,
    basin_positive,not_almost_all_unison,?_⟩
  intro φ h
  exact ⟨box_never_unison h.2,physically_unbounded_histories h.2⟩

#print axioms mirollo_strogatz_counterexample

end
end Mirollo
