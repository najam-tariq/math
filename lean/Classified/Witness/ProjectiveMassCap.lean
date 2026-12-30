module

public import Witness.FieldTailCases

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators Pointwise commutatorElement
namespace HS.AlmostSimple.FieldGeometry

open FieldRankOne
variable {K : Type} [Field K] {n : ℕ}

set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

theorem cap_six (i : Fin 148) : quotientMassBound (2*i.val) ≤ 6 := by
  revert i
  decide +kernel

theorem cap_two (t : ℕ) (ht : t ≤ 6) : quotientMassBound t ≤ 2 := by
  interval_cases t <;> decide +kernel

#print axioms cap_six
#print axioms cap_two

end HS.AlmostSimple.FieldGeometry
