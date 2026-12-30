module

public import Witness.QuadModel

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {d : ℕ} (Q : QuadraticForm K E)


def paired (d : ℕ) : SL(d,K) →* orth (form Q d) where
  toFun g := ⟨{
    toFun := move g
    invFun := move g⁻¹
    left_inv := fun x => by rw [←move_mul,inv_mul_cancel,move_one]
    right_inv := fun x => by rw [←move_mul,mul_inv_cancel,move_one]
    map_add' := fun x y => by simp [move,mulVec_add]
    map_smul' := fun r x => by simp [move,mulVec_smul] }, move_form Q g⟩
  map_one' := Subtype.ext (LinearEquiv.ext (fun x => move_one x))
  map_mul' g h := Subtype.ext (LinearEquiv.ext (fun x => move_mul g h x))

theorem paired_inj (d : ℕ) : Function.Injective (paired Q d) := by
  intro g h he
  apply Subtype.ext
  apply Matrix.mulVec_injective
  funext x
  exact congrArg (fun k : orth (form Q d) => (k.val (x,0,0)).1) he

theorem degree [Finite K] (hd : 3≤d) (X : Type) [Finite X]
    [MulAction (POmega Q d) X] [FaithfulSMul (POmega Q d) X] :
    Nat.card K^(d-1) ≤ Nat.card X := by
  obtain ⟨r,rfl⟩ : ∃ r, d=r+3 := ⟨d-3,by omega⟩
  letI := FieldRankOne.projective_field_nontrivial (K:=K) (n:=r)
  exact degree_transfer (FieldRankOne.projective_field_perfect (K:=K) (n:=r))
    (FieldRankOne.projective_index hd) _ (paired_inj Q (r+3)) X

#print axioms degree

end
end HS.AlmostSimple.Quadratic
