module

public import Witness.QuadChange

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {d : ℕ} (Q : QuadraticForm K E)

open QuadraticMap


def emptyBlock : E ≃ₗ[K] Space K E 0 where
  toFun z := (0,0,z)
  invFun x := x.2.2
  left_inv _ := rfl
  right_inv x := Prod.ext (Subsingleton.elim _ _) (Prod.ext (Subsingleton.elim _ _) rfl)
  map_add' x y := by simp
  map_smul' r x := by simp

theorem empty_eval (z : E) : form Q 0 (emptyBlock z)=Q z := by simp [form_apply,emptyBlock]

def insertPair (K E : Type) [Field K] [AddCommGroup E] [Module K E] (d : ℕ) :
    PlaneSpace K (Space K E d) ≃ₗ[K] Space K E (d+1) where
  toFun x := (Fin.cons x.1 x.2.2.1,Fin.cons x.2.1 x.2.2.2.1,x.2.2.2.2)
  invFun x := (x.1 0,x.2.1 0,Fin.tail x.1,Fin.tail x.2.1,x.2.2)
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) rfl)
    all_goals cases i using Fin.cases <;> simp
  map_smul' r x := by
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) rfl)
    all_goals cases i using Fin.cases <;> simp

theorem insert_eval (x : PlaneSpace K (Space K E d)) :
    form Q (d+1) (insertPair K E d x)=plane (form Q d) x := by
  simp [insertPair,form_apply,plane_eval,dotProduct,Fin.sum_univ_succ,add_assoc]

theorem form_regular (h : Regular Q) (d : ℕ) : Regular (form Q d) := by
  induction d with
  | zero => exact change_regular Q _ emptyBlock (empty_eval Q) h
  | succ d ih => exact change_regular _ _ (insertPair K E d) (insert_eval Q) (plane_regular _ ih)

#print axioms form_regular

end
end HS.AlmostSimple.Quadratic
