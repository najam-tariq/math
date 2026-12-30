module

public import Witness.QuadCount

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {d : ℕ} (Q : QuadraticForm K E)

open QuadraticMap
variable {u v w z : E}


def shift (v w x : E) :=
  x + polar Q v x • w - (polar Q w x + Q w * polar Q v x) • v

theorem null_self (hv : Q v=0) : polar Q v v=0 := by rw [polar_self,hv,smul_zero]

theorem shift_form (hv : Q v=0) (hw : polar Q v w=0) (x : E) :
    Q (shift Q v w x)=Q x := by
  have hh : polar Q w v=0 := by rw [polar_comm,hw]
  unfold shift
  rw [sub_eq_add_neg,QuadraticMap.map_add Q,QuadraticMap.map_add Q x,Q.map_neg,
    Q.map_smul,Q.map_smul,hv,smul_zero,polar_neg_right,polar_smul_right,polar_add_left,
    polar_smul_left,polar_smul_right,polar_smul_right,hh,polar_comm Q x w,polar_comm Q x v]
  simp only [smul_eq_mul]
  ring

theorem shift_mul (hv : Q v=0) (hw : polar Q v w=0) (hz : polar Q v z=0) (x : E) :
    shift Q v w (shift Q v z x)=shift Q v (w+z) x := by
  have hh : polar Q w v=0 := by rw [polar_comm,hw]
  unfold shift
  simp only [polar_sub_right,polar_add_right,polar_smul_right,polar_add_left,
    null_self Q hv,hh,hz,QuadraticMap.map_add Q w z,smul_eq_mul,mul_zero,add_zero,sub_zero]
  module

def shearOf (hv : Q v=0) (hw : polar Q v w=0) : orth Q := by
  have he (x) : shift Q v 0 x=x := by simp [shift]
  have hn : polar Q v (-w)=0 := by simp [hw]
  refine ⟨{ toFun := shift Q v w
            invFun := shift Q v (-w)
            left_inv := fun x => by rw [shift_mul Q hv hn hw,neg_add_cancel,he]
            right_inv := fun x => by rw [shift_mul Q hv hw hn,add_neg_cancel,he]
            map_add' := ?_
            map_smul' := ?_ },shift_form Q hv hw⟩
  · intro x y
    simp only [shift,polar_add_right]
    module
  intro a x
  simp only [shift,polar_smul_right,smul_eq_mul,RingHom.id_apply]
  module

#print axioms shearOf

end
end HS.AlmostSimple.Quadratic
