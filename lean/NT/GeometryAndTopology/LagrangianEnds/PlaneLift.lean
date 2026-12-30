import NT.GeometryAndTopology.LagrangianEnds.EndCurves
import NT.GeometryAndTopology.LagrangianEnds.Quadratic

open Matrix Filter Topology
open scoped Matrix.Norms.Elementwise

namespace FGEnds

noncomputable section

abbrev LiftSlot := End × Gen Bool × Bool

def leftSlot : LiftSlot := (0,some (true,0),true)
def rightSlot : LiftSlot := (1,some (false,0),true)

def projectiveEntry (B : GeometricBook) (z : ℝ × ℝ) (k : LiftSlot) : PS :=
  let v := (planeReps B z k.1).val k.2.1
  if k.2.2 then v.2 else v.1

def baseLift (B : GeometricBook) (k : LiftSlot) : SL :=
  Classical.choose (QuotientGroup.mk'_surjective _ (projectiveEntry B 0 k))

@[simp] theorem project_baseLift (B : GeometricBook) (k : LiftSlot) :
    project (baseLift B k) = projectiveEntry B 0 k :=
  Classical.choose_spec (QuotientGroup.mk'_surjective _ (projectiveEntry B 0 k))

def planeLift (B : GeometricBook) (z : ℝ × ℝ) (k : LiftSlot) : SL :=
  if k = leftSlot then E z.1
  else if k = rightSlot then E z.2
  else baseLift B k

set_option maxHeartbeats 2000000 in
/-- Only two slots vary in the normalized end family, and the
determinant-one lifts of these two slots are the actual exponential
matrices. The remaining generator lifts are constant. -/
theorem project_planeLift (B : GeometricBook) (z : ℝ × ℝ) (k : LiftSlot) :
    project (planeLift B z k) = projectiveEntry B z k := by
  rcases k with ⟨e,i,f⟩
  cases i with
  | none =>
    fin_cases e <;> cases f <;>
      simp [planeLift,leftSlot,rightSlot,projectiveEntry,planeReps,Rep.pair,Rep.pull,
        move,moving,Rep.make]
  | some ij =>
    rcases ij with ⟨b,i⟩
    fin_cases e <;> cases b <;> fin_cases i <;> cases f <;>
      simp [planeLift,leftSlot,rightSlot,projectiveEntry,planeReps,Rep.pair,Rep.pull,
        adjacent,move,moving,Rep.make,singleMove,eproj]

def matrixPlane (B : GeometricBook) (z : ℝ × ℝ) : LiftSlot → Mat :=
  fun k => (planeLift B z k).val

theorem E_val_diff : Differentiable ℝ (fun t : ℝ => (E t).val) := by
  intro t
  simp_rw [E_val]
  apply differentiableAt_pi.mpr
  intro i
  apply differentiableAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j
  · change DifferentiableAt ℝ (fun x : ℝ => (Real.exp x : ℂ)) t
    exact Complex.ofRealCLM.differentiableAt.comp t (Real.differentiable_exp t)
  · exact differentiableAt_const _
  · exact differentiableAt_const _
  · change DifferentiableAt ℝ (fun x : ℝ => (Real.exp (-x) : ℂ)) t
    exact Complex.ofRealCLM.differentiableAt.comp t
      ((Real.differentiable_exp (-t)).comp t differentiableAt_id.neg)

theorem matrixPlane_diff (B : GeometricBook) :
    DifferentiableAt ℝ (matrixPlane B) 0 := by
  apply differentiableAt_pi.mpr
  intro k
  unfold matrixPlane planeLift
  split_ifs
  · exact E_val_diff.differentiableAt.comp 0 differentiableAt_fst
  · exact E_val_diff.differentiableAt.comp 0 differentiableAt_snd
  · exact differentiableAt_const _

#print axioms matrixPlane_diff
#print axioms project_planeLift

end
end FGEnds
