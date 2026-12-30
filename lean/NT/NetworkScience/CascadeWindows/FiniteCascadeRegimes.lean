import NT.NetworkScience.CascadeWindows.MarkedGraphLaw
import NT.NetworkScience.CascadeWindows.ShortPathCollision
import Mathlib.Probability.Distributions.Uniform

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

namespace Watts

noncomputable def finiteSteps {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (φ : V → ℝ) (seed : V) (m : ℕ) : Finset V := by
  classical
  exact activeAfter G φ seed m

/-- The final active population in the finite graph. The bound on
the number of potentially strict updates lets us use |V| rounds. -/
noncomputable def finalActive {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (φ : V → ℝ) (seed : V) : Finset V :=
  finiteSteps G φ seed (Fintype.card V)

theorem finalActive_stable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (φ : V → ℝ) (seed : V) (m : ℕ) (hm : Fintype.card V ≤ m) :
    finalActive G φ seed = finiteSteps G φ seed m := by
  classical
  obtain ⟨k,hk,hfix⟩ := finite_cascade_stabilizes G φ seed
  have h := stay_if_no_new G φ seed (n:=k) hfix
  exact (h (Fintype.card V) hk).trans (h m (hk.trans hm)).symm

/-- The graph, continuous i.i.d. threshold marks, and a uniform
single active seed on the same finite probability space. -/
noncomputable def singleSeedLaw (L : Law) (z : ℝ) (n : ℕ) :
    Measure ((SimpleGraph (Fin (n+1)) × (Fin (n+1) → ℝ)) × Fin (n+1)) :=
  (markedGraphMeasure (Fin (n+1)) (erParam z n) L).prod
    ((PMF.uniformOfFintype (Fin (n+1))).toMeasure)

instance singleSeedLaw_probability (L : Law) (z : ℝ) (n : ℕ) :
    IsProbabilityMeasure (singleSeedLaw L z n) := by
  unfold singleSeedLaw
  infer_instance

noncomputable def macroscopicProbability (L : Law) (z ε : ℝ) (n : ℕ) : ℝ :=
  (singleSeedLaw L z n
    {ω | ε*((n:ℝ)+1) ≤ ((finalActive ω.1.1 ω.1.2 ω.2).card:ℝ)}).toReal

/-- The two strict finite-graph regimes used by the paper when
interpreting the signs of the response. This is the finite probability
statement, distinct from the transition equation and the independent
infinite-tree experiment. -/
def SingleSeedCascadeRegimes : Prop :=
  ∀ (L : Law) (z : ℝ), 0 < z →
    (response L z < 1 → ∀ ε : ℝ, 0 < ε →
      Tendsto (macroscopicProbability L z ε) atTop (𝓝 0)) ∧
    (1 < response L z → ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧
      ∀ᶠ n in atTop, c ≤ macroscopicProbability L z ε n)

#print axioms finalActive_stable

end Watts
