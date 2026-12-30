module

public import Witness.QuadOrbit

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {d : ℕ} (Q : QuadraticForm K E)

open QuadraticMap


variable {D : Type} [AddCommGroup D] [Module K D] (R : QuadraticForm K D)
  (e : E ≃ₗ[K] D) (h : ∀ x, R (e x)=Q x)
include h

theorem change_regular (hr : Regular Q) : Regular R := by
  intro y hy he
  obtain ⟨x,rfl⟩ := e.surjective y
  have hx : x=0 := hr x ((h x).symm.trans hy) (fun z => by
    have ht := he (e z)
    rw [polar,←map_add,h,h,h] at ht
    exact ht)
  rw [hx,map_zero]

theorem change_null : Nat.card (Null Q)=Nat.card (Null R) := by
  apply Nat.card_congr
  exact e.toEquiv.subtypeEquiv (fun x => by change Q x=0 ↔ R (e x)=0; rw [h])

def changeMap (h : ∀ x, R (e x)=Q x) (g : orth Q) : orth R :=
  ⟨(e.symm.trans g.val).trans e,fun y => by
    change R (e (g.val (e.symm y)))=R y
    rw [h,g.property,←h,e.apply_symm_apply]⟩

def changeOrth (h : ∀ x, R (e x)=Q x) : orth Q ≃* orth R where
  toFun := changeMap Q R e h
  invFun := changeMap R Q e.symm (fun y => by rw [←h,e.apply_symm_apply])
  left_inv g := by apply ortho_ext; intro x; simp [changeMap]
  right_inv g := by apply ortho_ext; intro x; simp [changeMap]
  map_mul' g k := by apply ortho_ext; intro x; simp [changeMap]

#print axioms change_regular
#print axioms changeOrth

end
end HS.AlmostSimple.Quadratic
