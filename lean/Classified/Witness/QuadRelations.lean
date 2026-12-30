module

public import Witness.QuadCenter

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {d : ℕ} (Q : QuadraticForm K E)

open QuadraticMap
variable {u v w z : E}

variable {D : Type} [AddCommGroup D] [Module K D]

variable (F : Frame Q D) [Nontrivial D]


theorem base_add (a b : K) : centerStep Q F (a+b)=centerStep Q F a*centerStep Q F b := by
  apply Subtype.ext
  change shear Q F.v ((a+b) • F.u)=shear Q F.v (a • F.u)*shear Q F.v (b • F.u)
  rw [add_smul,shear_add Q F.qv (by simp [F.vu]) (by simp [F.vu])]

theorem base_zero : centerStep Q F 0=1 := by
  apply Subtype.ext
  change shear Q F.v ((0:K) • F.u)=1
  rw [zero_smul,shear_zero Q F.qv]

theorem first_add (x y : D) : first Q F (x+y)=first Q F x*first Q F y := by
  apply Subtype.ext
  change shear Q F.v (F.L (x+y))=_
  rw [map_add,shear_add Q F.qv (F.vl x) (F.vl y)]
  rfl

theorem second_add (x y : D) : second Q F (x+y)=second Q F x*second Q F y := by
  apply Subtype.ext
  change shear Q F.u (F.L (x+y))=_
  rw [map_add,shear_add Q F.qu (F.ul x) (F.ul y)]
  rfl

theorem base_first (a : K) (x : D) : Commute (centerStep Q F a) (first Q F x) :=
  Subtype.ext (shear_comm Q F.qv (w:=a • F.u) (by simp [F.vu]) (F.vl x)).eq

theorem base_second (a : K) (x : D) : Commute (centerStep Q F a) (second Q F x) := by
  apply Commute.symm
  rw [commute_iff_eq,←mul_inv_eq_iff_eq_mul]
  apply Subtype.ext
  change shear Q F.u (F.L x)*shear Q F.v (a • F.u)*(shear Q F.u (F.L x))⁻¹=_
  rw [shear_conj Q _ F.qv (by simp [F.vu]),axis_fixed Q F.qu (F.ul _) F.vu (F.vl _),
    map_smul,axis_fixed Q F.qu (F.ul _) (null_self Q F.qu) (F.ul _)]
  rfl

theorem exchange (x y : D) :
    second Q F x*first Q F y=centerStep Q F (-polar Q (F.L x) (F.L y))*(first Q F y*second Q F x) := by
  rw [←mul_assoc,←mul_inv_eq_iff_eq_mul]
  apply Subtype.ext
  change shear Q F.u (F.L x)*shear Q F.v (F.L y)*(shear Q F.u (F.L x))⁻¹=_
  rw [shear_conj Q _ F.qv (F.vl _),axis_fixed Q F.qu (F.ul _) F.vu (F.vl _),
    shear_apply Q F.qu (F.ul x),shift,F.ul,zero_smul,add_zero,mul_zero,add_zero,
    sub_eq_add_neg,←neg_smul,add_comm,shear_add Q F.qv (by simp [F.vu]) (F.vl _)]
  rfl

#print axioms exchange

end
end HS.AlmostSimple.Quadratic
