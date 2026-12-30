import NT.NetworkScience.DeletionOrdering.SupercriticalFiniteCuts
import NT.NetworkScience.DeletionOrdering.SourceStatement

open Filter
open scoped Topology

namespace Newman
noncomputable section
namespace Pairing

/-- All four finite phase comparisons hold for the very same two
positive Eq. (35) endpoints with exact prescribed mixing counts.
The subcritical cuts use targeted deletion on the disassortative
table and uniform deletion on the assortative table. The supercritical
cuts use the opposite pairings of protocol and table. Each cut is an
independent site-retention law ordered by original degree where
appropriate. The weighted Eq. (29) ensemble is a separate limit. -/
theorem exact_prescribed_phase_reversal :
    jointLaw disassortative ∧ jointLaw assortative ∧
    pearson disassortative < 0 ∧ 0 < pearson assortative ∧
    mixingLine (pearson disassortative)=disassortative ∧
    mixingLine (pearson assortative)=assortative ∧
    (targetMinusCut:ℝ) < (targetPlusCut:ℝ) ∧
    (randomPlusCut:ℝ) < (randomMinusCut:ℝ) ∧
    (∀ plus ε, 0<ε →
      Tendsto (fun n : ℕ => linearProbability (cutGraph plus (n+1)) (cutWeight plus (n+1)) ε)
        atTop (𝓝 0)) ∧
    (∀ plus, ∃ ε>0,
      Tendsto (fun n : ℕ => positiveFailureProbability plus (n+1) ε) atTop (𝓝 0)) :=
  ⟨disassortative_law,assortative_law,by norm_num [pearson_minus],by norm_num [pearson_plus],
    minus_on_line,plus_on_line,by norm_num [targetMinusCut,targetPlusCut],
    by norm_num [randomPlusCut,randomMinusCut],exact_subcritical_no_giant,exact_supercritical_giant⟩

#print axioms exact_prescribed_phase_reversal

end Pairing
end
end Newman
