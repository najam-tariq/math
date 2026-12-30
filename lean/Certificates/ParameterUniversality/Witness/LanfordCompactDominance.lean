import Mathlib.Analysis.Normed.Operator.Compact
import Mathlib.Analysis.Normed.Operator.Extend

namespace FeigenbaumTangency
open Set Function
noncomputable section

/-- Domination by the norm of a compact linear operator
forces another linear operator to be compact: factor
through the closure of the compact operator's range. -/
theorem isCompactOperator_of_compact_norm_control
    {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {T : X→L[ℝ] Y} {P : X→L[ℝ] Z} (hp : IsCompactOperator (P : X→Z))
    {C : ℝ} (hT : ∀ x : X, ‖T x‖≤C*‖P x‖) :
    IsCompactOperator (T : X→Y) := by
  let V := P.toLinearMap.range.topologicalClosure
  have hV (x : X) : P x∈V := Submodule.le_topologicalClosure _
    (LinearMap.mem_range_self P.toLinearMap x)
  let Q : X→L[ℝ] V := P.codRestrict V hV
  have hQ : IsCompactOperator (Q : X→V) := hp.codRestrict hV
    P.toLinearMap.range.isClosed_topologicalClosure
  have hDense : DenseRange Q := by
    intro x
    have hx : x.val∈closure (Set.range P) := x.property
    have he : Subtype.val '' Set.range Q = Set.range P := by
      rw [←Set.range_comp]
      rfl
    exact closure_subtype.mpr (he.symm ▸ hx)
  let R := T.toLinearMap.extendOfNorm Q.toLinearMap
  have hR (x : X) : R (Q x)=T x := by
    exact LinearMap.extendOfNorm_eq (f:=T.toLinearMap) (e:=Q.toLinearMap)
      hDense ⟨C,hT⟩ x
  exact (show (T:X→Y)=((R.comp Q):X→Y) by
    funext x; exact (hR x).symm) ▸ (hQ.clm_comp R)

#print axioms isCompactOperator_of_compact_norm_control
end
end FeigenbaumTangency
