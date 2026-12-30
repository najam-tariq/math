module

public import Witness.QuadPaired

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {d : ℕ} (Q : QuadraticForm K E)


open BinaryMass

theorem ambient [Finite K] [Finite E] :
    Nat.card (project (orth Q)) ∣ linearSize (Nat.card K) (Module.finrank K E) := by
  letI := Fintype.ofFinite K
  let e := (Matrix.GeneralLinearGroup.toLin' (Module.finBasis K E)).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv K E)
  let f := e.symm.toMonoidHom.comp (orth Q).subtype
  have hi : Function.Injective f := e.symm.injective.comp (orth Q).subtype_injective
  have he := Subgroup.card_dvd_of_injective f hi
  rw [Matrix.card_GL_field,←Nat.card_eq_fintype_card] at he
  exact (Subgroup.center (commutator (orth Q))).card_quotient_dvd_card.trans
    ((commutator (orth Q)).card_subgroup_dvd_card.trans he)

theorem ambient_size [Finite K] [Finite E] (d : ℕ) :
    Nat.card (POmega Q d) ∣ linearSize (Nat.card K) (2*d+Module.finrank K E) := by
  have h := ambient (form Q d)
  simpa [Space,Coords,Module.finrank_prod,Module.finrank_pi,two_mul,add_assoc] using h

theorem transfer_index {X G : Type} [Group X] [Group G] [Finite G] [IsSimpleGroup X]
    (e : X ≃* G) {m : ℕ}
    (h : ∀ Y : Type, [Finite Y] → [MulAction G Y] → [FaithfulSMul G Y] → m≤Nat.card Y)
    (H : Subgroup X) (hH : H≠⊤) : m≤H.index := by
  letI : IsSimpleGroup G := e.symm.isSimpleGroup
  let L := H.map e.toMonoidHom
  have hl : L≠⊤ := fun he =>
    hH (Subgroup.index_eq_one.mp ((H.index_map_equiv e).symm.trans (Subgroup.index_eq_one.mpr he)))
  letI : FaithfulSMul G (G ⧸ L) :=
    ⟨fun he => cosetAction_injective_of_simple L hl (Equiv.ext he)⟩
  exact (h (G ⧸ L)).trans_eq (H.index_map_equiv e)

theorem index_bound [Finite K] [Finite E] {X : Type} [Group X] [IsSimpleGroup X]
    (e : X ≃* POmega Q d) (hd : 3≤d) (H : Subgroup X) (hH : H≠⊤) :
    Nat.card K^(d-1) ≤ H.index := by
  exact transfer_index e (degree Q hd) H hH

#print axioms ambient_size
#print axioms index_bound

end
end HS.AlmostSimple.Quadratic
