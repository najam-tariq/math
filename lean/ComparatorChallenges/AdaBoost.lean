/- Frozen reference for family 030. Keep separate from the candidate import graph. -/
import NT.StatisticsAndLearning.AdaBoost.Statement
import NT.StatisticsAndLearning.AdaBoost.NoWeakConvergence
import NT.StatisticsAndLearning.AdaBoost.Stumps

open Filter MeasureTheory
open scoped Topology

namespace Breiman

theorem breiman_counterexample :
    exampleProblem.admissible ∧ Function.Injective predicts ∧ ¬ VoteConjecture ∧
    (Tendsto (fun m : ℕ => exampleProblem.eq10 () true (2*cutIndex (2*m))) atTop (𝓝 (1/3 : ℝ))) ∧
    (Tendsto (fun m : ℕ => exampleProblem.eq10 () true (2*cutIndex (2*m+1))) atTop (𝓝 (2/3 : ℝ))) ∧
    (Tendsto (fun m : ℕ => empirical (2*cutIndex (2*m))) atTop (𝓝 (-1/6 : ℝ))) ∧
    (Tendsto (fun m : ℕ => empirical (2*cutIndex (2*m+1))) atTop (𝓝 (1/6 : ℝ))) ∧
    (∀ (μ : Measure State) [IsProbabilityMeasure μ] (s : ℕ → ℕ),
      EmpiricalLimit μ s → ¬ MeasurePreserving step μ μ) ∧
    (∀ μ : Measure State, ¬ EmpiricalLimit μ id) := by
  refine ⟨example_admissible,fixed_stumps_distinct,vote_conjecture_false,?_,?_,
    empirical_even_limit,empirical_odd_limit,fun _ _ _ h => no_invariant_empirical_limit h,
    no_full_empirical_weak_limit⟩
  · simpa only [example_eq10] using vote_even_limit
  · simpa only [example_eq10] using vote_odd_limit

#print axioms breiman_counterexample

end Breiman
