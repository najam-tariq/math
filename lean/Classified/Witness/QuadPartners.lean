module

public import Witness.QuadRestriction

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {d : ℕ} (Q : QuadraticForm K E)

open QuadraticMap


def pairEquiv : FixPair Q ≃ orth Q where
  toFun := lower Q
  invFun := lift Q
  left_inv g := by
    apply Subtype.ext
    apply ortho_ext
    intro x
    have hx : x=x.1 • left K E + x.2.1 • right K E + mid K x.2.2 := by
      ext <;> simp [left,right,mid]
    generalize x.1=c, x.2.1=b, x.2.2=y at hx
    rw [hx,map_add,map_add,map_smul,map_smul,map_add g.val.val,map_add g.val.val,
      map_smul g.val.val,map_smul g.val.val,g.property.1,g.property.2,
      (lift Q (lower Q g)).property.1,(lift Q (lower Q g)).property.2]
    exact congrArg (_+·) (on_mid Q g y).symm
  right_inv g := by
    apply ortho_ext
    intro x
    rfl

def partnerVec (x : E) : PlaneSpace K E := (-Q x,1,x)

theorem unique_partner (x : PlaneSpace K E) (hx : plane Q x=0)
    (hp : polar (plane Q) (left K E) x=1) : x=partnerVec Q x.2.2 := by
  rw [left_pair] at hp
  rw [plane_eval,hp,mul_one] at hx
  exact Prod.ext (eq_neg_of_add_eq_zero_left hx) (Prod.ext hp rfl)

def push (x : E) : orth (plane Q) := shear (plane Q) (left K E) (mid K x)

theorem push_left (x : E) : (push Q x).val (left K E)=left K E := by
  rw [push,shear_apply _ (left_zero Q) (by simp [mid]),shift,←polar_comm _ (left K E) (mid K x)]
  simp [left,mid,plane_pair,plane_eval]

theorem push_right (x : E) : (push Q x).val (right K E)=partnerVec Q x := by
  rw [push,shear_apply _ (left_zero Q) (by simp [mid]),shift]
  ext <;> simp [plane_pair,left,right,mid,partnerVec,plane_eval]

#print axioms pairEquiv
#print axioms push_right

end
end HS.AlmostSimple.Quadratic
