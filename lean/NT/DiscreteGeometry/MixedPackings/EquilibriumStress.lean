import NT.DiscreteGeometry.MixedPackings.StressData
import NT.DiscreteGeometry.MixedPackings.Stack

open Finset

namespace TSStack
noncomputable section
open scoped BigOperators

/-- The weights multiply full contact vectors, as in the manuscript. -/
def Gap.upwardForce (g : Gap) : Point :=
  (g.steps.map (fun z => g.upwardWeight • (g.horizontalOffset z,g.height))).sum

private def pointHorizontal (i : Fin 3) : Point →+ ℝ where
  toFun p := p.1 i
  map_zero' := rfl
  map_add' _ _ := rfl

private def pointVertical : Point →+ ℝ where
  toFun := Prod.snd
  map_zero' := rfl
  map_add' _ _ := rfl

theorem Gap.upwardForce_eq (g : Gap) : g.upwardForce = (0,1) := by
  apply Prod.ext
  · funext i
    change pointHorizontal i (g.steps.map (fun z =>
      g.upwardWeight • (g.horizontalOffset z,g.height))).sum = 0
    rw [map_list_sum,List.map_map]
    change (g.steps.map (fun z => g.upwardWeight * g.horizontalOffset z i)).sum=0
    rw [List.sum_map_mul_left,g.offset_sum_zero,mul_zero]
  · change pointVertical (g.steps.map (fun z =>
      g.upwardWeight • (g.horizontalOffset z,g.height))).sum = 1
    rw [map_list_sum,List.map_map]
    change (g.steps.map (fun _ => g.upwardWeight*g.height)).sum=1
    rw [List.map_const',List.sum_replicate,nsmul_eq_mul,g.steps_count,← mul_assoc]
    exact g.upward_total_vertical

/-- Every site in a layer has the same full list of horizontal roots. -/
def layerContactForce (w : ℝ) : Point :=
  ∑ z ∈ horizontalRoots, w • (asReal z,0)

theorem layerContactForce_eq (w : ℝ) : layerContactForce w=0 := by
  apply Prod.ext
  · funext i
    have hz : ∑ z ∈ horizontalRoots, z i = 0 := by
      fin_cases i <;> decide +kernel
    have hr : ∑ z ∈ horizontalRoots, (z i:ℝ) = 0 := by exact_mod_cast hz
    change pointHorizontal i (∑ z ∈ horizontalRoots, w • (asReal z,0)) = 0
    rw [map_sum]
    change (∑ z ∈ horizontalRoots, w*(z i:ℝ)) = 0
    rw [← Finset.mul_sum,hr,mul_zero]
  · change pointVertical (∑ z ∈ horizontalRoots, w • (asReal z,0))=0
    rw [map_sum]
    simp [pointVertical]

/-- The same positive horizontal weight and the two reciprocal-height
vertical weights give zero total force at every site of every mixture. -/
theorem Stacking.contact_stress_equilibrium (S : Stacking) (i : ℤ) (w : ℝ) (hw : 0<w) :
    0<w ∧ 0<(S.mark i).upwardWeight ∧ 0<(S.mark (i-1)).upwardWeight ∧
    layerContactForce w + (S.mark i).upwardForce - (S.mark (i-1)).upwardForce = 0 := by
  refine ⟨hw,Gap.upwardWeight_pos _,Gap.upwardWeight_pos _,?_⟩
  rw [layerContactForce_eq,Gap.upwardForce_eq,Gap.upwardForce_eq,zero_add,sub_self]

#print axioms Stacking.contact_stress_equilibrium

end
end TSStack
