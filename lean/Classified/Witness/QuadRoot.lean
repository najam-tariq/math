module

public import Witness.QuadAction

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {d : ℕ} (Q : QuadraticForm K E)

open QuadraticMap
variable {u v w z : E}


theorem axis_fixed (hu : Q u=0) (hw : polar Q u w=0) (hv : polar Q v u=0)
    (hvw : polar Q v w=0) : (shear Q u w).val v=v := by
  rw [shear_apply Q hu hw,shift,polar_comm Q u v,polar_comm Q w v,hv,hvw]
  simp

theorem shifted_mem (hu : Q u=0) (hv : Q v=0) (hvu : polar Q v u=0)
    (hw : polar Q u w=0) (hvw : polar Q v w=0) (hz : polar Q v z=0) :
    shear Q v (polar Q u z • w - (polar Q w z + Q w * polar Q u z) • u) ∈
      commutator (orth Q) := by
  let r := polar Q u z • w - (polar Q w z + Q w * polar Q u z) • u
  have hr : polar Q v r=0 := by simp [r,hvw,hvu]
  have he := shear_conj Q (shear Q u w) hv hz
  rw [axis_fixed Q hu hw hvu hvw,shear_apply Q hu hw,shift,add_sub_assoc,
    add_comm z,shear_add Q hv hr hz] at he
  have ht : ⁅shear Q u w,shear Q v z⁆=shear Q v r := by
    rw [commutatorElement_def,he,mul_inv_cancel_right]
  rw [←ht]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

theorem root_mem (hu : Q u=0) (hv : Q v=0) (hvu : polar Q v u=0)
    (hw : polar Q u w=0) (hvw : polar Q v w=0) (hz : polar Q v z=0)
    (huz : polar Q u z=0) (hwz : polar Q w z=1) (t : K) :
    shear Q v (t • u) ∈ commutator (orth Q) := by
  have hh := shifted_mem Q hu hv hvu hw hvw (z:=(-t) • z) (by simp [hz])
  simpa [huz,hwz,smul_eq_mul] using hh

#print axioms root_mem

end
end HS.AlmostSimple.Quadratic
