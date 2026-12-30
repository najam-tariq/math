module

public import Witness.QuadBoundary

@[expose] public section

open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {d : ℕ} (Q : QuadraticForm K E)

open QuadraticMap
variable {u v w z : E}

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1600000


theorem sim_pair {A : E ≃+ E} {σ : K ≃+* K} {c : K} (h : Similitude Q A σ c) (x y : E) :
    polar Q (A x) (A y)=c * σ (polar Q x y) := by
  rw [polar,←map_add A,h.2.2,h.2.2,h.2.2,polar,map_sub,map_sub,mul_sub,mul_sub]

theorem sim_perp {A : E ≃+ E} {σ : K ≃+* K} {c : K} (h : Similitude Q A σ c) (x y : E) :
    polar Q (A x) (A y)=0 ↔ polar Q x y=0 := by
  rw [sim_pair _ h,mul_eq_zero,or_iff_right h.1,σ.map_eq_zero_iff]

theorem shift_partner (z x : E) :
    (push Q z).val (partnerVec Q x)=partnerVec Q (z+x) := by
  rw [←push_right,←act_mul,←push_add,push_right]

theorem extend_parameters {A : E ≃+ E} {σ : K ≃+* K} {c : K}
    (h : Similitude Q A σ c) (z : E) :
    ∃ L : PlaneSpace K E ≃+ PlaneSpace K E,
      Similitude (plane Q) L σ c ∧
      (∀ x, L (partnerVec Q x)=partnerVec Q (z+A x)) ∧
      ∀ v, (L v).2.1=σ v.2.1 := by
  let D : PlaneSpace K E ≃+ PlaneSpace K E := {
    toFun v := (c*σ v.1,σ v.2.1,A v.2.2)
    invFun v := (σ.symm (v.1/c),σ.symm v.2.1,A.symm v.2.2)
    left_inv v := by simp [mul_div_cancel_left₀ _ h.1]
    right_inv v := by simp [mul_div_cancel₀ _ h.1]
    map_add' v w := by simp [mul_add] }
  refine ⟨D.trans (push Q z).val.toAddEquiv,⟨h.1,?_,?_⟩,?_,?_⟩
  · intro t v
    change (push Q z).val (D _)=_ • (push Q z).val (D _)
    rw [←map_smul]
    apply (push Q z).val.injective
    simp [D,smul_eq_mul,h.2.1,mul_left_comm]
  · intro v
    change plane Q ((push Q z).val (D v))=_
    rw [(push Q z).property,plane_eval,plane_eval]
    simp [D,h.2.2,mul_add,mul_assoc]
  · intro x
    change (push Q z).val (D _)=_
    rw [←shift_partner]
    apply (push Q z).val.injective
    simp [D,partnerVec,h.2.2]
  intro v
  change ((push Q z).val (D v)).2.1=_
  rw [push_eval]
  rfl

#print axioms extend_parameters

end
end HS.AlmostSimple.Quadratic
