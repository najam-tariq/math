import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveAllScaleParameters

namespace AutonomousStrange.BaseProjective

open Set Filter
open scoped Topology
noncomputable section

/-- A single compatible path at a retained parameter gives a
nonempty compact intersection of the actual torus overlaps.
The return lengths on this same path tend to infinity. -/
theorem ScheduledLayer.path_limit_overlap {b α σ : ℝ} {hb : 0 < b} {c : ℝ}
    {A S M L : ℕ} (P : ScheduleParameters b α σ c A S)
    (X : ScheduledLayer b α hb c A M L 0) {τ : ℝ}
    (path : (j : ℕ)→Fin (X.run P j).count)
    (hPath : ∀ j, τ∈((X.run P j).interval (path j)).carrier)
    (hNext : ∀ j, ((X.run P j).interval (path j)).state.IsChild
      ((X.run P (j+1)).interval (path (j+1))).state) :
    let D (j : ℕ) := ((X.run P j).interval (path j)).state
    let p : Parameter := (α,scaleAnisotropy b hb,τ)
    Tendsto (fun j => (D j).next) atTop atTop ∧
      (⋂ j, closure (criticalOverlap b p ((D j).parent τ) (D j).next)).Nonempty := by
  dsimp only
  let D (j : ℕ) := ((X.run P j).interval (path j)).state
  let p : Parameter := (α,scaleAnisotropy b hb,τ)
  let K (j : ℕ) := criticalOverlap b p ((D j).parent τ) (D j).next
  constructor
  · apply tendsto_atTop_mono (f := fun j : ℕ => j) ?_ tendsto_id
    intro j
    have hA : 2 ≤ A := by have := P.horizon; omega
    have hJ : j ≤ 2^j := (Nat.lt_pow_self (by decide : 1 < (2:ℕ))).le
    have hAj : 2^j ≤ A*2^j := by
      simpa only [one_mul] using Nat.mul_le_mul_right (2^j) (by omega : 1 ≤ A)
    have hH : j ≤ squareHorizon A j := hJ.trans (hAj.trans (squareHorizon_ge_linear A j hA))
    exact hH.trans ((by omega : squareHorizon A j ≤ 32*squareHorizon A j).trans
      ((squareHorizon_return_lower A j P.horizon).trans (D j).time.1))
  · change (⋂ j,closure (K j)).Nonempty
    apply IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    · intro j
      have h := ((D (j+1)).history.stage τ (hPath (j+1))).nested
      rw [(hNext j).previous_eq,(hNext j).split_eq] at h
      exact closure_mono h
    · intro j
      have hτ := hPath j
      let motion := (D j).history.motion
      let i : InitialArcLabel := (false,false)
      obtain ⟨hLR,_⟩ := motion.arcs.endpoints τ hτ i
      let x := (motion.arcs.left i τ+motion.arcs.right i τ)/2
      have hx : x∈Ioo (motion.arcs.left i τ) (motion.arcs.right i τ) := by
        dsimp [x]
        constructor <;> linarith
      have hθ : (x:UnitAddCircle)∈(D j).current τ := by
        rw [motion.cover hτ]
        exact mem_iUnion.mpr ⟨i,x,hx,rfl⟩
      rw [(D j).history.literal τ hτ] at hθ
      obtain ⟨z,hz,_⟩ := interior_subset hθ
      exact ⟨z,subset_closure hz⟩
    · exact isClosed_closure.isCompact
    · intro j
      exact isClosed_closure

#print axioms ScheduledLayer.path_limit_overlap

end
end AutonomousStrange.BaseProjective
