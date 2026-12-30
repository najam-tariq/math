import NT.MetricGeometry.SparseBranches.UpperGradient
import NT.MetricGeometry.SparseBranches.BaseChartUnique
import NT.MetricGeometry.SparseBranches.Nonrectifiable
import NT.MetricGeometry.SparseBranches.TangentMassPositive

open Set MeasureTheory
open scoped Topology ENNReal NNReal
namespace SparseBranching
noncomputable section

/-- The weak measure-coverage condition implied even by definitions
of one-rectifiability that do not require absolute continuity. -/
def CoveredByCountablyManyCurves : Prop :=
  ∃ (f : ℕ → ℝ → TowerLimit) (S : ℕ → Set ℝ) (K : ℕ → ℝ≥0),
    (∀ k, LipschitzOnWith (K k) (f k) (S k)) ∧
      limitLaw (⋃ k, f k '' S k)ᶜ=0

theorem not_coveredByCountablyManyCurves : ¬CoveredByCountablyManyCurves := by
  rintro ⟨f,S,K,hL,hC⟩
  let U := ⋃ k, f k '' S k
  have h0 : limitLaw U=0 := limitLaw_countable_curves_zero f S K hL
  have he := measure_union_le (μ:=limitLaw) U Uᶜ
  rw [union_compl_self,measure_univ,h0] at he
  change limitLaw Uᶜ=0 at hC
  rw [hC,add_zero] at he
  exact one_ne_zero (le_antisymm he bot_le)

/-- The exact outstanding analytic inputs are stated as hypotheses.
With them, the checked space satisfies the dimension equality and
fails even the weak curve-coverage requirement. The non-normed
measured limits are independently checked by the tangent theorem. -/
theorem cheeger_4_65_conditional
    (hPI : WeakPoincareForLipschitz 1) (hDiff : HasBaseDifferentiabilityChart) :
    WeakPoincareForLipschitz 2 ∧
      (∀ (f : TowerLimit → ℝ) (K : ℝ≥0), LipschitzWith K f →
        ∀ᵐ p ∂limitLaw, ∃! a, HasBaseDifferential f p a) ∧
      (∀ E : Set TowerLimit, 0<limitLaw E → dimH E=1) ∧
      ¬CoveredByCountablyManyCurves := by
  refine ⟨weakPoincare_lipschitz_one_implies_two hPI,?_,
    fun E hE => dimH_eq_one_of_positive_limitLaw hE,not_coveredByCountablyManyCurves⟩
  intro f K hf
  filter_upwards [hDiff f K hf] with p hp
  obtain ⟨a,ha⟩ := hp
  exact ⟨a,ha,fun b hb => hasBaseDifferential_unique hb ha⟩

#print axioms cheeger_4_65_conditional

end
end SparseBranching
