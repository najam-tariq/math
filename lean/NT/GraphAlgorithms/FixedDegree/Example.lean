import NT.GraphAlgorithms.FixedDegree.Statement

open Finset
open scoped BigOperators

namespace FixedDegree

/-- The K₃,₃ base gives one fully checked finite instance of the reduction. -/
def completeBipartiteBase : Network (Bool × Fin 3) (Fin 3 × Fin 3) where
  tail e := (false,e.1)
  head e := (true,e.2)

theorem completeBipartite_cubic : completeBipartiteBase.Cubic := by
  intro g
  simp [completeBipartiteBase,Fintype.sum_prod_type,Fin.sum_univ_succ]
  ring

theorem completeBipartite_gap : completeBipartiteBase.BaseGap := by
  intro g hg
  let a : ℝ := g (false,0) + g (false,1) + g (false,2)
  let b : ℝ := g (true,0) + g (true,1) + g (true,2)
  have hzero : b = -a := by
    have hh : a+b = 0 := by
      simp only [Fintype.sum_prod_type] at hg
      simp [Fin.sum_univ_succ] at hg
      dsimp [a,b]
      linarith
    linarith
  have hnorm : (0 : ℝ) ≤ ∑ i, g i ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have henergy : completeBipartiteBase.baseEnergy g =
      3 * (∑ i, g i^2) - 2*a*b := by
    simp [a,b,Network.baseEnergy,completeBipartiteBase,Fintype.sum_prod_type,Fin.sum_univ_succ]
    ring
  rw [henergy,hzero]
  nlinarith only [hnorm,sq_nonneg a]

theorem finite_bipartite_subdivision :
    Fintype.card (VertexOf (Bool × Fin 3) (Fin 3 × Fin 3)) = 8997 ∧
    ordinaryAverageDegree completeBipartiteBase.graph = (6000/2999 : ℝ) ∧
    completeBipartiteBase.graph.Connected ∧
    Approximates completeBipartiteBase.graph completeBipartiteBase.scaledWeights 35792000 := by
  refine ⟨?_, completeBipartiteBase.ordinary_average_degree completeBipartite_cubic,
    completeBipartiteBase.expanded_connected completeBipartite_cubic completeBipartite_gap,
    completeBipartiteBase.scales_to_clique completeBipartite_cubic completeBipartite_gap⟩
  rw [vertex_count]
  norm_num

#print axioms finite_bipartite_subdivision

end FixedDegree
