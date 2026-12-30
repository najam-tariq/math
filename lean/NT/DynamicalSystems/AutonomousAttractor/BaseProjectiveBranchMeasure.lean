import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveReturnCellPartition

namespace AutonomousStrange.BaseProjective

open Set MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

/-- The loss from a finite collection of parent cells is bounded
by the sum of their individual losses into the same new union. -/
theorem parameter_branch_union_loss {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (μ : Measure X) (parent : ι→Set X) (retained : Set X) (loss : ι→ℝ≥0∞)
    (h : ∀ i, μ (parent i \ retained) ≤ loss i) :
    μ ((⋃ i,parent i) \ retained) ≤ ∑ i,loss i := by
  have hsub : (⋃ i,parent i) \ retained ⊆ ⋃ i,(parent i \ retained) := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx.1
    exact mem_iUnion.mpr ⟨i,hi,hx.2⟩
  exact (measure_mono hsub).trans ((measure_iUnion_fintype_le μ _).trans
    (Finset.sum_le_sum fun i _ => h i))

/-- A nested sequence retains positive measure if its total
one-step loss is strictly smaller than the initial measure. -/
theorem retained_parameter_measure_pos {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (U : ℕ→Set X) (loss : ℕ→ℝ≥0∞)
    (hstep : ∀ n, μ (U n \ U (n+1)) ≤ loss n)
    (hsmall : (∑' n,loss n) < μ (U 0)) :
    0 < μ (⋂ n,U n) := by
  classical
  let I := ⋂ n,U n
  let bad (n : ℕ) := U n \ U (n+1)
  have hsub : U 0 ⊆ I ∪ ⋃ n,bad n := by
    intro x hx
    by_cases hxI : x∈I
    · exact Or.inl hxI
    · right
      have hex : ∃ n, x∉U n := by
        by_contra! h
        exact hxI (mem_iInter.mpr h)
      let k := Nat.find hex
      have hk₀ : k≠0 := by
        intro hzero
        have hk := Nat.find_spec hex
        change x∉U k at hk
        rw [hzero] at hk
        exact hk hx
      have hprev : x∈U (k-1) := by
        by_contra! hn
        have hno := Nat.find_min hex (show k-1 < k by omega)
        exact hno hn
      have hnext : x∉U ((k-1)+1) := by
        rw [show k-1+1=k by omega]
        exact Nat.find_spec hex
      exact mem_iUnion.mpr ⟨k-1,hprev,hnext⟩
  have hb : μ (⋃ n,bad n) ≤ ∑' n,loss n :=
    (measure_iUnion_le bad).trans (ENNReal.tsum_le_tsum hstep)
  have hμ : μ (U 0) ≤ μ I+(∑' n,loss n) :=
    (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add le_rfl hb))
  by_contra! hI
  have hzero : μ I=0 := le_antisymm hI (zero_le _)
  rw [hzero,zero_add] at hμ
  exact hsmall.not_ge hμ

/-- Positive measure across a branching parameter construction:
only the total of the per-parent losses needs to be compared with
the initial parameter measure. -/
theorem retained_parameter_branch_measure_pos {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (N : ℕ→ℕ) (cell : ∀ j, Fin (N j)→Set X)
    (loss : ∀ j, Fin (N j)→ℝ≥0∞)
    (hstep : ∀ j i, μ (cell j i \ ⋃ k,cell (j+1) k) ≤ loss j i)
    (hsmall : (∑' j,∑ i,loss j i) < μ (⋃ i,cell 0 i)) :
    0 < μ (⋂ j,⋃ i,cell j i) :=
  retained_parameter_measure_pos μ (fun j => ⋃ i,cell j i) (fun j => ∑ i,loss j i)
    (fun j => parameter_branch_union_loss μ (cell j) _ (loss j) (hstep j)) hsmall

#print axioms parameter_branch_union_loss
#print axioms retained_parameter_measure_pos
#print axioms retained_parameter_branch_measure_pos

end
end AutonomousStrange.BaseProjective
