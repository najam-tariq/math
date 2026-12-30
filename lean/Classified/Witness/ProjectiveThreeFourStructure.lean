module

public import Witness.ProjectiveThreeFourOrders
public import Witness.ProjectiveFieldThreeSimple

@[expose] public section

open Matrix
open scoped MatrixGroups

namespace HS.AlmostSimple

private local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The literal determinant-one projective quotient over the field of
order four is simple, with no appeal to an isomorphic table entry. -/
theorem pslThreeFour_isSimpleGroup : IsSimpleGroup (PSL(3,FourField)) :=
  FieldRankOne.projective_field_three_isSimpleGroup

theorem pslThreeFour_faithful_plane : FaithfulSMul (PSL(3,FourField)) FourPlane :=
  FieldRankOne.faithful_projective 3

theorem pslThreeFour_double_transitive :
    MulAction.IsMultiplyPretransitive (PSL(3,FourField)) FourPlane 2 :=
  FieldRankOne.projective_two_pretransitive 3

#print axioms pslThreeFour_isSimpleGroup
#print axioms pslThreeFour_faithful_plane
#print axioms pslThreeFour_double_transitive
end HS.AlmostSimple
