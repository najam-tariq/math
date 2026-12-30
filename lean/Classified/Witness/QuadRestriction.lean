module

public import Witness.QuadReflect

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {d : ℕ} (Q : QuadraticForm K E)

open QuadraticMap


abbrev FixPair := {g : orth (plane Q) // g.val (left K E)=left K E ∧ g.val (right K E)=right K E}

def lift (g : orth Q) : FixPair Q :=
  ⟨⟨(LinearEquiv.refl K K).prodCongr ((LinearEquiv.refl K K).prodCongr g.val),fun x => by
    change x.1*x.2.1+Q (g.val x.2.2)=x.1*x.2.1+Q x.2.2
    rw [g.property]⟩,by simp [left,right]⟩

theorem on_mid (g : FixPair Q) (x : E) :
    g.val.val (mid K x)=mid K (g.val.val (mid K x)).2.2 := by
  have h1 := preserve _ g.val (left K E) (mid K x)
  have h2 := preserve _ g.val (right K E) (mid K x)
  rw [g.property.1,left_pair,left_pair] at h1
  rw [g.property.2,right_pair,right_pair] at h2
  exact Prod.ext h2 (Prod.ext h1 rfl)

def lower (g : FixPair Q) : orth Q := by
  let k : FixPair Q := ⟨g.val⁻¹,
    g.val.val.symm_apply_eq.mpr g.property.1.symm,g.val.val.symm_apply_eq.mpr g.property.2.symm⟩
  refine ⟨{ toFun := fun x => (g.val.val (mid K x)).2.2
            invFun := fun x => (k.val.val (mid K x)).2.2
            left_inv := ?_, right_inv := ?_, map_add' := ?_, map_smul' := ?_ },?_⟩
  · intro x y
    rw [show mid K (x+y)=mid K x+mid K y by simp [mid],map_add]
    rfl
  · intro a x
    rw [show mid K (a • x)=a • mid K x by simp [mid],map_smul]
    rfl
  · intro x
    dsimp only
    rw [←on_mid]
    exact congrArg (fun t : PlaneSpace K E => t.2.2) (g.val.val.symm_apply_apply _)
  · intro x
    dsimp only
    rw [←on_mid]
    exact congrArg (fun t : PlaneSpace K E => t.2.2) (g.val.val.apply_symm_apply _)
  intro x
  change Q (g.val.val (mid K x)).2.2=Q x
  rw [←mid_eval,←on_mid,g.val.property,mid_eval]

#print axioms lower

end
end HS.AlmostSimple.Quadratic
