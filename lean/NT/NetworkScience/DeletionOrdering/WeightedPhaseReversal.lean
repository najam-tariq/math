import NT.NetworkScience.DeletionOrdering.NewmanWeightedGraph
import NT.NetworkScience.DeletionOrdering.MovingPositiveCuts
import NT.NetworkScience.DeletionOrdering.ExactPrescribedReversal

open Filter
open scoped Topology

namespace Newman
noncomputable section
namespace Pairing

/-- Both positive cuts yield linear components with probability
tending to one under the Eq. (29) matching law followed by
independent site retention. -/
theorem weighted_supercritical_graph_law (plus : Bool) :
    ∃ ε>0, Tendsto (fun n : ℕ =>
      weightedSiteTest plus (n+1) (positiveRetention plus) (noGiantIndicator ε)) atTop (𝓝 0) := by
  obtain ⟨ε,hε,h⟩ := weighted_supercritical_giant plus
  refine ⟨ε,hε,?_⟩
  simp_rw [weightedSiteTest_eq]
  exact h

/-- The same two positive Eq. (35) endpoint tables have reversed
robustness at the four explicit cuts in the Eq. (29) weighted matching
model. The theorem uses the common compatible degree populations and
independent deletion by original degree classes. It does not condition
the matching on simplicity or enforce exact deletion counts. -/
theorem weighted_phase_reversal :
    jointLaw disassortative ∧ jointLaw assortative ∧
    pearson disassortative < 0 ∧ 0 < pearson assortative ∧
    mixingLine (pearson disassortative)=disassortative ∧
    mixingLine (pearson assortative)=assortative ∧
    (targetMinusCut:ℝ) < (targetPlusCut:ℝ) ∧
    (randomPlusCut:ℝ) < (randomMinusCut:ℝ) ∧
    (∀ plus ε, 0<ε →
      Tendsto (fun n : ℕ => weightedSiteTest plus (n+1) (subcriticalRetention plus) (giantIndicator ε))
        atTop (𝓝 0)) ∧
    (∀ plus, ∃ ε>0,
      Tendsto (fun n : ℕ => weightedSiteTest plus (n+1) (positiveRetention plus) (noGiantIndicator ε))
        atTop (𝓝 0)) :=
  ⟨disassortative_law,assortative_law,by norm_num [pearson_minus],by norm_num [pearson_plus],
    minus_on_line,plus_on_line,by norm_num [targetMinusCut,targetPlusCut],
    by norm_num [randomPlusCut,randomMinusCut],weighted_subcritical_graph_law,weighted_supercritical_graph_law⟩

#print axioms weighted_supercritical_graph_law
#print axioms weighted_phase_reversal

end Pairing
end
end Newman
