module

public import Witness.QuadShear

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {d : ℕ} (Q : QuadraticForm K E)

open QuadraticMap
variable {u v w z : E}


open Classical in
def shear (v w : E) : orth Q :=
  if h : Q v=0 ∧ polar Q v w=0 then shearOf Q h.1 h.2 else 1

theorem shear_apply (hv : Q v=0) (hw : polar Q v w=0) (x : E) :
    (shear Q v w).val x=shift Q v w x := by rw [shear,dif_pos ⟨hv,hw⟩]; rfl

theorem ortho_ext {g k : orth Q} (h : ∀ x, g.val x=k.val x) : g=k :=
  Subtype.ext (LinearEquiv.ext h)

@[simp] theorem act_mul (g k : orth Q) (x : E) : (g*k).val x=g.val (k.val x) := rfl

theorem shear_add (hv : Q v=0) (hw : polar Q v w=0) (hz : polar Q v z=0) :
    shear Q v (w+z)=shear Q v w*shear Q v z := by
  apply ortho_ext Q
  intro x
  rw [act_mul,shear_apply Q hv (by rw [polar_add_right,hw,hz,add_zero]),
    shear_apply Q hv hw,shear_apply Q hv hz,shift_mul Q hv hw hz]

theorem shear_zero (hv : Q v=0) : shear Q v 0=1 := by
  apply ortho_ext Q
  intro x
  rw [shear_apply Q hv (polar_zero_right _ _)]
  simp [shift]

theorem shear_comm (hv : Q v=0) (hw : polar Q v w=0) (hz : polar Q v z=0) :
    Commute (shear Q v w) (shear Q v z) := by
  rw [commute_iff_eq,←shear_add Q hv hw hz,←shear_add Q hv hz hw,add_comm]

theorem preserve (g : orth Q) (x y : E) : polar Q (g.val x) (g.val y)=polar Q x y := by
  rw [polar,←map_add,g.property,g.property,g.property]; rfl

theorem shear_conj (g : orth Q) (hv : Q v=0) (hw : polar Q v w=0) :
    g*shear Q v w*g⁻¹=shear Q (g.val v) (g.val w) := by
  rw [mul_inv_eq_iff_eq_mul]
  apply ortho_ext Q
  intro x
  rw [act_mul,act_mul,shear_apply Q hv hw,shear_apply Q ((g.property _).trans hv)
    ((preserve Q g _ _).trans hw)]
  simp only [shift,preserve Q,map_add,map_sub,map_smul,g.property w]

#print axioms shear_add
#print axioms shear_conj

end
end HS.AlmostSimple.Quadratic
