import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveBranchMeasure

namespace AutonomousStrange.BaseProjective

open Set MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

/-- For pairwise disjoint parent cells, a uniform per-stage fraction
of lost measure does not accumulate an extra factor for the number
of branches. Summable fractions below one preserve positive measure. -/
theorem retained_parameter_branch_pos_of_relative_losses {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (N : ℕ→ℕ) (cell : ∀ j, Fin (N j)→Set X) (loss : ℕ→ℝ≥0∞)
    (hmeas : ∀ j i, MeasurableSet (cell j i))
    (hp : ∀ j, Pairwise (fun i k => Disjoint (cell j i) (cell j k)))
    (hdown : ∀ j, (⋃ i,cell (j+1) i)⊆⋃ i,cell j i)
    (h₀ : μ (⋃ i,cell 0 i)≠0) (hfin : μ (⋃ i,cell 0 i)≠∞)
    (hstep : ∀ j i, μ (cell j i \ ⋃ k,cell (j+1) k) ≤ loss j*μ (cell j i))
    (hsmall : (∑' j,loss j)<1) :
    0 < μ (⋂ j,⋃ i,cell j i) := by
  let U (j : ℕ) := ⋃ i,cell j i
  have hsub (j : ℕ) : U j⊆U 0 := by
    induction j with
    | zero => exact Subset.rfl
    | succ j hj => exact (hdown j).trans hj
  have hsum (j : ℕ) : (∑ i,loss j*μ (cell j i)) ≤ loss j*μ (U 0) := by
    rw [←Finset.mul_sum,show (∑ i,μ (cell j i))=μ (U j) from by
      unfold U
      rw [measure_iUnion (hp j) (hmeas j),tsum_fintype]]
    exact mul_le_mul_left' (measure_mono (hsub j)) _
  apply retained_parameter_branch_measure_pos μ N cell (fun j i => loss j*μ (cell j i)) hstep
  refine (ENNReal.tsum_le_tsum hsum).trans_lt ?_
  rw [ENNReal.tsum_mul_right]
  change (∑' j,loss j)*μ (U 0) < μ (U 0)
  have hmul : μ (U 0)*(∑' j,loss j) < μ (U 0)*1 :=
    ENNReal.mul_lt_mul_right h₀ hfin hsmall
  rw [mul_comm]
  exact hmul.trans_eq (mul_one _)

#print axioms retained_parameter_branch_pos_of_relative_losses

end
end AutonomousStrange.BaseProjective
