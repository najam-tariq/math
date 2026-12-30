module

public import Witness.QuadPlane

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {d : ℕ} (Q : QuadraticForm K E)

open QuadraticMap


abbrev Null (Q : QuadraticForm K E) := {x : E // Q x=0}
abbrev Singular (Q : QuadraticForm K E) := {x : E // Q x=0 ∧ x≠0}

def nonzeroNull : Singular Q ≃ {x : Null Q // x.val≠0} where
  toFun x := ⟨⟨x.val,x.property.1⟩,x.property.2⟩
  invFun x := ⟨x.val.val,x.val.property,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem singular_card [Finite E] : Nat.card (Singular Q)+1=Nat.card (Null Q) := by
  classical
  let P : Null Q → Prop := fun x => x.val=0
  letI : Unique {x // P x} := {
    default := ⟨⟨0,Q.map_zero⟩,rfl⟩
    uniq x := Subtype.ext (Subtype.ext x.property) }
  rw [Nat.card_congr (nonzeroNull Q),←Nat.card_congr (Equiv.sumCompl P),Nat.card_sum,
    show Nat.card {x // P x}=1 from Nat.card_unique,add_comm]

def freeNull :
    ({x : Null (plane Q) // x.val.1≠0}) ≃ Kˣ × E where
  toFun x := (Units.mk0 x.val.val.1 x.property,x.val.val.2.2)
  invFun p := ⟨⟨(p.1.val,-Q p.2/p.1.val,p.2),by
    simp [plane_eval,mul_div_cancel₀ _ p.1.ne_zero]⟩,p.1.ne_zero⟩
  left_inv := by
    rintro ⟨⟨⟨a,b,x⟩,hx⟩,ha⟩
    change a≠0 at ha
    change a*b+Q x=0 at hx
    have hb : -Q x/a=b := (div_eq_iff ha).mpr (by rw [mul_comm]; exact (eq_neg_of_add_eq_zero_left hx).symm)
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext rfl (Prod.ext hb rfl)
  right_inv p := Prod.ext (Units.ext rfl) rfl

def zeroNull :
    ({x : Null (plane Q) // x.val.1=0}) ≃ K × Null Q where
  toFun x := (x.val.val.2.1,⟨x.val.val.2.2,by simpa [plane_eval,x.property] using x.val.property⟩)
  invFun p := ⟨⟨(0,p.1,p.2.val),by simp [plane_eval,p.2.property]⟩,rfl⟩
  left_inv x := Subtype.ext (Subtype.ext (Prod.ext x.property.symm rfl))
  right_inv _ := rfl

theorem null_step [Finite K] [Finite E] :
    Nat.card (Null (plane Q)) =
      Nat.card K * Nat.card (Null Q) + (Nat.card K-1)*Nat.card E := by
  classical
  let P : Null (plane Q) → Prop := fun x => x.val.1=0
  rw [←Nat.card_congr (Equiv.sumCompl P),Nat.card_sum]
  unfold P
  rw [Nat.card_congr (zeroNull Q),
    Nat.card_congr (freeNull Q),Nat.card_prod,Nat.card_prod,Nat.card_units]

#print axioms null_step
#print axioms singular_card

end
end HS.AlmostSimple.Quadratic
