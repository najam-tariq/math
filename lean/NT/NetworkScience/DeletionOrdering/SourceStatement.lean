import NT.NetworkScience.DeletionOrdering.Equation
import NT.NetworkScience.DeletionOrdering.Reversal

open Set Finset
open scoped BigOperators

namespace Newman
noncomputable section

/-- The source's vertex-side giant mass formula, with the least
extinction solution and the finite-type site-retention factors. -/
def sourceGiant (P : Kernel Type3) (s : Type3→Chance) : ℝ :=
  1 - ∑ i, vertex i *
    ((1-(s i:ℝ))+(s i:ℝ)*(P.average (P.leastVertexFailure excess s) i)^degree i)

def sourceLoss (P : Kernel Type3) (protocol : Chance→Type3→Chance) : ℝ :=
  sSup (insert 0 {r | ∃ t : Chance, r=(t:ℝ) ∧ 0 < sourceGiant P (protocol t)})

lemma sourceLoss_eq (P : Kernel Type3) (protocol : Chance→Type3→Chance) :
    sourceLoss P protocol = lossThreshold P protocol := by
  unfold sourceLoss lossThreshold feasibleDeletion sourceGiant
  simp only [← giantMass_vertex_formula]

/-- The source's Eq. (35) endpoints and the opposite threshold orders
computed directly in the site-retained vertex generating equations
(Eqs. (18) and (19)). This statement is about those equations, not a
finite-graph convergence theorem. -/
theorem source_equation_reversal :
    jointLaw disassortative ∧ jointLaw assortative ∧
    pearson disassortative < 0 ∧ 0 < pearson assortative ∧
    (∀ i j, direction i j=direction j i) ∧
    (∀ i, ∑ j, direction i j=0) ∧ moment direction=1 ∧
    mixingLine (pearson disassortative)=disassortative ∧
    mixingLine (pearson assortative)=assortative ∧
    sourceLoss minusKernel targeted ≤ (27:ℝ)/1780 ∧
    (85:ℝ)/1780 ≤ sourceLoss plusKernel targeted ∧
    sourceLoss plusKernel uniform ≤ (2:ℝ)/5 ∧
    (3:ℝ)/5 ≤ sourceLoss minusKernel uniform ∧
    sourceLoss minusKernel targeted < sourceLoss plusKernel targeted ∧
    sourceLoss plusKernel uniform < sourceLoss minusKernel uniform := by
  obtain ⟨hm,hp,hrm,hrp,hs,hr,hM,hlm,hlp,_⟩ := exact_mixing_law
  refine ⟨hm,hp,hrm,hrp,hs,hr,hM,hlm,hlp,?_⟩
  simpa only [sourceLoss_eq] using branching_threshold_reversal

#print axioms source_equation_reversal

end
end Newman
