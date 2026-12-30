module

public import Witness.ProjectiveThreeThreeOuterReduction

@[expose] public section

open Matrix
open scoped MatrixGroups

namespace HS.AlmostSimple

private abbrev Mat := Matrix (Fin 3) (Fin 3) (ZMod 3)

private theorem transpose_twice (g : SLThreeThree) : g.transpose.transpose = g :=
  Subtype.ext (Matrix.transpose_transpose g.val)

private theorem transpose_product (g h : SLThreeThree) :
    (g*h).transpose = h.transpose*g.transpose := Subtype.ext (Matrix.transpose_mul _ _)

/-- Inverse-transpose is the graph automorphism of the actual matrix group. -/
def slThreeThreeGraph : MulAut SLThreeThree where
  toFun g := g⁻¹.transpose
  invFun g := g.transpose⁻¹
  left_inv g := by dsimp only; rw [transpose_twice,inv_inv]
  right_inv g := by dsimp only; rw [inv_inv,transpose_twice]
  map_mul' g h := by rw [_root_.mul_inv_rev,transpose_product]

private theorem trace_conj (g x : SLThreeThree) : (MulAut.conj g x).val.trace = x.val.trace := by
  change (g.val*x.val*(g⁻¹).val).trace = x.val.trace
  rw [Matrix.trace_mul_cycle]
  change ((g⁻¹*g*x).val : Mat).trace = x.val.trace
  rw [inv_mul_cancel,one_mul]

theorem slThreeThree_graph_not_inner : slThreeThreeGraph ∉ innerAut SLThreeThree := by
  rintro ⟨g,hg⟩
  have he := congrArg (fun f : MulAut SLThreeThree => (f slThreeThreeSinger).val.trace) hg
  change (MulAut.conj g slThreeThreeSinger).val.trace =
    (slThreeThreeGraph slThreeThreeSinger).val.trace at he
  rw [trace_conj] at he
  exact (by decide +kernel : slThreeThreeSinger.val.trace ≠
    (slThreeThreeGraph slThreeThreeSinger).val.trace) he

theorem slThreeThree_outer_nontrivial : Nontrivial (OuterAut SLThreeThree) := by
  let q := QuotientGroup.mk' (innerAut SLThreeThree)
  exact ⟨q slThreeThreeGraph,1,fun h =>
    slThreeThree_graph_not_inner ((QuotientGroup.eq_one_iff _).mp h)⟩

#print axioms slThreeThree_graph_not_inner
#print axioms slThreeThree_outer_nontrivial

end HS.AlmostSimple
