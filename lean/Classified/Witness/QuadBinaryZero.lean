module

public import Witness.QuadOuterPlane
public import Witness.QuadEightProject

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1600000

open QuadraticMap

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
section Finite
variable [Finite K] [Finite E]

/-- In the binary zero-residual case the six-dimensional model has derived
index two, transported from the alternating group in `S₈`. -/
theorem omega_index_form_three_le_two_of_card_two (hK : Nat.card K = 2)
    (hE : Module.finrank K E = 0) {Q : QuadraticForm K E} (h : Q.Anisotropic) :
    (Omega (form Q 3)).index ≤ 2 := by
  let e : Equiv.Perm Eight.Label ≃* orth (form Q 3) :=
    Eight.groupEquiv Q hK hE h
  have hmap : commutator (orth (form Q 3)) =
      (commutator (Equiv.Perm Eight.Label)).map e.toMonoidHom := by
    rw [map_commutator_eq, MonoidHom.range_eq_top.mpr e.surjective]
    rfl
  have hΩ : Omega (form Q 3) =
      (alternatingGroup Eight.Label).map e.toMonoidHom := by
    rw [show Omega (form Q 3) = commutator (orth (form Q 3)) from rfl, hmap,
      alternatingGroup.commutator_perm_eq (show 5 ≤ Nat.card Eight.Label by rw [Nat.card_eq_fintype_card]; decide)]
  have hidxeq : (Omega (form Q 3)).index = (alternatingGroup Eight.Label).index := by
    rw [hΩ]
    exact Subgroup.index_map_equiv (H := alternatingGroup Eight.Label) e
  haveI : Nontrivial Eight.Label := inferInstance
  rw [hidxeq, alternatingGroup.index_eq_two]

/-- Every paired model with at least three planes and binary zero residual has
derived index at most two. -/
theorem omega_index_form_le_two_of_card_zero (hK : Nat.card K = 2)
    (hE : Module.finrank K E = 0) {Q : QuadraticForm K E} (h : Q.Anisotropic)
    {d : ℕ} (hd : 3 ≤ d) : (Omega (form Q d)).index ≤ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 3 := ⟨d - 3, by omega⟩
  clear hd
  induction k with
  | zero => exact omega_index_form_three_le_two_of_card_two hK hE h
  | succ k ih =>
      exact (omega_index_step (Q := Q) h (d := k + 3) (by omega)).trans ih


#print axioms omega_index_form_three_le_two_of_card_two
#print axioms omega_index_form_le_two_of_card_zero

end Finite
end
end HS.AlmostSimple.Quadratic
