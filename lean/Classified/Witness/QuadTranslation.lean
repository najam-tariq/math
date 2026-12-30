module

public import Witness.QuadSimple

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {d : ℕ} (Q : QuadraticForm K E)

open QuadraticMap
variable {u v w z : E}


def TwoPairs (Q : QuadraticForm K E) : Prop :=
  ∃ u b w z, Q u=0 ∧ Q b=0 ∧ polar Q u b=1 ∧
    polar Q u w=0 ∧ polar Q u z=0 ∧ polar Q b w=0 ∧ polar Q b z=0 ∧ polar Q w z=1

theorem twoPairs_form (d : ℕ) : TwoPairs (form Q (d+2)) := by
  let F := standardFrame Q d
  exact ⟨F.v,F.a,F.u,F.b,F.qv,F.qa,F.va,F.vu,F.vb,F.au,F.ab,F.ub⟩

theorem mid_pair (x y : E) : polar (plane Q) (mid K x) (mid K y)=polar Q x y := by
  simp [plane_pair,mid]

theorem push_add (x y : E) : push Q (x+y)=push Q x * push Q y := by
  unfold push
  rw [show mid K (x+y)=mid K x+mid K y by simp [mid]]
  exact shear_add _ (left_zero _) (by simp [mid]) (by simp [mid])

theorem push_mem (h : TwoPairs Q) (x : E) : push Q x ∈ commutator (orth (plane Q)) := by
  obtain ⟨u,b,w,z,hu,hb,hub,huw,huz,hbw,hbz,hwz⟩ := h
  have H (a : E) (ha : Q a=0) (haw : polar Q a w=0) (haz : polar Q a z=0) (t : K) :=
    root_mem (plane Q) (u:=mid K a) (v:=left K E) (w:=mid K w) (z:=mid K z)
      (by simpa using ha) (left_zero Q) (by simp [mid]) (by rwa [mid_pair])
      (by simp [mid]) (by simp [mid]) (by rwa [mid_pair]) (by rwa [mid_pair]) t
  let t := polar Q u x
  have hm : push Q (x-t • b)∈commutator (orth (plane Q)) := by
    apply wing _ (u:=mid K u) (z:=mid K b) (by simpa using hu) (left_zero Q)
      (by simp [mid]) _ (by simp [mid]) (by simp [mid]) (by rwa [mid_pair]) (H u hu huw huz)
    rw [mid_pair,polar_sub_right,polar_smul_right,hub,smul_eq_mul,mul_one,sub_self]
  have hn : push Q (t • b)∈commutator (orth (plane Q)) := by
    unfold push
    rw [show mid K (t • b)=t • mid K b by simp [mid]]
    exact H b hb hbw hbz t
  simpa only [←push_add,sub_add_cancel] using (commutator _).mul_mem hm hn

theorem push_eval (x : E) (y : PlaneSpace K E) :
    (push Q x).val y=(y.1-(polar Q x y.2.2+Q x*y.2.1),y.2.1,y.2.2+y.2.1 • x) := by
  rw [push,shear_apply _ (left_zero Q) (by simp [mid]),shift,left_pair,mid_eval]
  ext <;> simp [plane_pair,left,mid]

theorem push_second (x y : E) (v : PlaneSpace K E) :
    (push Q x).val ((push Q y).val v-v)-((push Q y).val v-v)=
      (-(v.2.1 * polar Q x y)) • left K E := by
  ext <;> simp [push_eval,left,smul_eq_mul]

#print axioms twoPairs_form
#print axioms push_mem
#print axioms push_second

end
end HS.AlmostSimple.Quadratic
