module

public import Witness.ProjectiveFourThreeSinger
public import Witness.SocleOuter

set_option backward.privateInPublic true

@[expose] public section

open Matrix
open scoped MatrixGroups

namespace HS.AlmostSimple.TernaryRankOne.PSL43Pair

private theorem transpose_twice (g : Four) : g.transpose.transpose=g :=
  Subtype.ext (Matrix.transpose_transpose g.val)

private theorem transpose_product (g h : Four) :
    (g*h).transpose=h.transpose*g.transpose := Subtype.ext (Matrix.transpose_mul _ _)

private def slGraph : MulAut Four where
  toFun g := g⁻¹.transpose
  invFun g := g.transpose⁻¹
  left_inv g := by dsimp only; rw [transpose_twice,inv_inv]
  right_inv g := by dsimp only; rw [inv_inv,transpose_twice]
  map_mul' g h := by rw [_root_.mul_inv_rev,transpose_product]

private theorem slGraph_sq (g : Four) : slGraph (slGraph g)=g := by
  have hh : (g⁻¹.transpose)⁻¹=g.transpose := by
    have H : g⁻¹.transpose*g.transpose=1 := by
      rw [←transpose_product,mul_inv_cancel]
      exact Subtype.ext Matrix.transpose_one
    exact (eq_inv_of_mul_eq_one_right H).symm
  change (g⁻¹.transpose)⁻¹.transpose=g
  rw [hh,transpose_twice]

def pslGraph : MulAut (PSL(4,K)) :=
  QuotientGroup.congr (Subgroup.center Four) (Subgroup.center Four) slGraph
    (Subgroup.characteristic_iff_map_eq.mp inferInstance slGraph)

theorem pslGraph_sq : pslGraph^2=1 := by
  ext x
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center Four) x
  change project 4 (slGraph (slGraph g))=project 4 g
  rw [slGraph_sq]

private theorem trace_conj (g x : Four) : (MulAut.conj g x).val.trace=x.val.trace := by
  change (g.val*x.val*(g⁻¹).val).trace=x.val.trace
  rw [Matrix.trace_mul_cycle]
  change ((g⁻¹*g*x).val : Mat 4).trace=x.val.trace
  rw [inv_mul_cancel,one_mul]

private theorem trace_graph_zero : (slGraph A).val.trace=0 := by
  have he : Ainv=A⁻¹ := opposite_inv 0
  change (A⁻¹ : Four).val.transpose.trace=0
  rw [←he]
  decide +kernel

/-- Projective scalar ambiguity cannot change whether the trace is zero. -/
private theorem zero_trace_eq_of_project (x y : Four) (h : project 4 x=project 4 y)
    (hy : y.val.trace=0) : x.val.trace=0 := by
  have hp : project 4 (y⁻¹*x)=1 := by rw [map_mul,map_inv,h,inv_mul_cancel]
  have hz : y⁻¹*x ∈ Subgroup.center Four := (QuotientGroup.eq_one_iff _).mp hp
  obtain ⟨c,_,hc⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hz
  have he : y.val*Matrix.scalar (Fin 4) c=x.val := calc
    _ = y.val*(y⁻¹*x).val := by rw [hc]
    _ = x.val := by
      change (y*(y⁻¹*x)).val=x.val
      rw [←mul_assoc,mul_inv_cancel,one_mul]
  have hs : y.val*Matrix.scalar (Fin 4) c=c • y.val := by
    ext i j
    simp [Matrix.scalar_apply,Matrix.mul_diagonal,mul_comm]
  rw [←he,hs,Matrix.trace_smul,hy,smul_zero]

theorem psl_four_three_graph_not_inner : pslGraph ∉ innerAut (PSL(4,K)) := by
  rintro ⟨x,hx⟩
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center Four) x
  have he := congrArg (fun f : MulAut (PSL(4,K)) => f AP) hx
  change MulAut.conj (project 4 g) (project 4 A)=project 4 (slGraph A) at he
  rw [MulAut.conj_apply,←map_inv,←map_mul,←map_mul] at he
  change project 4 (MulAut.conj g A)=project 4 (slGraph A) at he
  have h0 := zero_trace_eq_of_project _ _ he trace_graph_zero
  rw [trace_conj] at h0
  exact (by decide +kernel : A.val.trace≠0) h0

#print axioms psl_four_three_graph_not_inner
#print axioms pslGraph_sq
end HS.AlmostSimple.TernaryRankOne.PSL43Pair
