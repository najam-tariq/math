module

public import Witness.QuadPairCount

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {d : ℕ} (Q : QuadraticForm K E)

open QuadraticMap
variable {u v w z : E}

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1600000


theorem push_remove (a : K) (x : E) :
    shear (plane Q) (left K E) (a,0,x)=push Q x := by
  apply ortho_ext
  intro v
  rw [shear_apply _ (left_zero Q) (by simp),shift,left_pair,push_eval]
  ext <;> simp [left,plane_eval,plane_pair]
  ring

theorem push_stab (g : orth (plane Q)) (he : g.val (left K E)=left K E) (x : E) :
    ∃ y, g*push Q x*g⁻¹=push Q y := by
  have ht := preserve _ g (left K E) (mid K x)
  rw [he,left_pair,left_pair] at ht
  let v := g.val (mid K x)
  refine ⟨v.2.2,?_⟩
  rw [push,shear_conj _ _ (left_zero Q) (by simp [mid]),he,
    show g.val (mid K x)=(v.1,0,v.2.2) from Prod.ext rfl (Prod.ext ht rfl),push_remove]

theorem point_stab (h : TwoPairs Q) (g : Omega (plane Q))
    (he : g.val.val (left K E)=left K E) :
    ∀ a∈pointGroup Q h, bar _ g*a*(bar _ g)⁻¹∈pointGroup Q h := by
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,hy⟩ := push_stab Q g.val he x.toAdd
  refine ⟨Multiplicative.ofAdd y,?_⟩
  change bar _ _=bar _ g*bar _ _*(bar _ g)⁻¹
  rw [←map_inv,←map_mul,←map_mul]
  exact congrArg (bar _) (Subtype.ext hy.symm)

#print axioms point_stab

end
end HS.AlmostSimple.Quadratic
