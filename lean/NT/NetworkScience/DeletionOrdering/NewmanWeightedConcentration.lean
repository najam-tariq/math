import NT.NetworkScience.DeletionOrdering.WeightedTableConcentration
import NT.NetworkScience.DeletionOrdering.PathCuts

open Filter Finset
open scoped Topology BigOperators

namespace Newman
noncomputable section
namespace Pairing

open Match

theorem stub_population_card (n : ℕ) : Fintype.card (Stub n)=300000*n := by
  have he := sum_table_card (stubColor (n := n)) (poolCounts true n) (exactFull true n)
  rw [Fintype.sum_prod_type'] at he
  exact he.symm.trans (pool_total true n)

lemma reference_incidence (plus : Bool) (n : ℕ) (hn : n ≠ 0) :
    normalizedIncidence (poolCounts plus n) (Fintype.card (Stub n)) =
      fun z => endpointTable plus z.1 z.2 := by
  funext z
  rw [normalizedIncidence,stub_population_card]
  exact pool_ratio plus hn z.1 z.2

/-- Under Newman's Eq. (29) weighting on labeled matchings, the random
mixing table converges in probability to the chosen positive endpoint
table, along the common compatible population sizes. -/
theorem newman_weighted_tables_concentrate (plus : Bool) (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun n : ℕ => weightedTableProbability (stubColor (n := n+1))
      (endpointTable plus) (fun M => ε ≤
        ‖normalizedIncidence M (Fintype.card (Stub (n+1))) -
          (fun z => endpointTable plus z.1 z.2)‖)) atTop (𝓝 0) := by
  have hE : jointLaw (endpointTable plus) := by
    cases plus
    · exact disassortative_law
    · exact assortative_law
  have hN : Tendsto (fun n : ℕ => (Fintype.card (Stub (n+1)):ℝ)) atTop atTop := by
    simp only [stub_population_card,Nat.cast_mul,Nat.cast_ofNat]
    exact ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)).const_mul_atTop
      (by norm_num)
  exact weighted_tables_concentrate (fun n => stubColor (n := n+1)) (endpointTable plus) hE.2.1
    (fun n => poolCounts plus (n+1)) (fun n => exactFull plus (n+1))
    (fun n => reference_incidence plus (n+1) (Nat.succ_ne_zero n)) hN hε

#print axioms newman_weighted_tables_concentrate

end Pairing
end
end Newman
