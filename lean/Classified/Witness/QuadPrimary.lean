module

public import Witness.QuadScalars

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

variable (h : TwoPairs Q)

def translation (h : TwoPairs Q) : Multiplicative E →* Omega (plane Q) where
  toFun x := ⟨_,push_mem Q h x.toAdd⟩
  map_one' := Subtype.ext (by
    change push Q 0=1
    rw [push,show mid K (0:E)=0 by rfl,shear_zero _ (left_zero Q)])
  map_mul' x y := Subtype.ext (push_add Q x.toAdd y.toAdd)

abbrev bar (Q : QuadraticForm K E) := centralProjection (Omega Q)

abbrev pointMap (h : TwoPairs Q) := (bar (plane Q)).comp (translation Q h)
abbrev pointGroup (h : TwoPairs Q) := (pointMap Q h).range

theorem central_div {G : Type} [Group G] {a b : G} (he : centralProjection G a=centralProjection G b) :
    a*b⁻¹ ∈ Subgroup.center G := (QuotientGroup.eq_one_iff _).mp (by
  change centralProjection G (a*b⁻¹)=1
  rw [map_mul,map_inv,he,mul_inv_cancel])

theorem point_injective : Function.Injective (pointMap Q h) := by
  intro x y he
  have hz : translation Q h x * (translation Q h y)⁻¹∈Subgroup.center (Omega (plane Q)) := central_div he
  obtain ⟨c,_,hc⟩ := plane_center Q h hz
  have ht := hc ((push Q y.toAdd).val (right K E))
  rw [Subgroup.coe_mul,act_mul,show ((translation Q h y)⁻¹).val.val
    ((push Q y.toAdd).val (right K E))=right K E from (push Q y.toAdd).val.symm_apply_apply _] at ht
  change (push Q x.toAdd).val _=_ at ht
  rw [push_right,push_right] at ht
  have hc1 : c=1 := by simpa [partnerVec] using congrArg (fun t => t.2.1) ht.symm
  rw [hc1,one_smul] at ht
  exact Multiplicative.toAdd.injective (congrArg (fun t => t.2.2) ht)

variable (p : ℕ) [Fact p.Prime] [CharP K p]

omit [Fact p.Prime] in
theorem translation_pow (x : Multiplicative E) : (translation Q h x)^p=1 := by
  have ht : x^p=1 := by
    apply Multiplicative.toAdd.injective
    simpa using (show p • x.toAdd=(0:E) by rw [←Nat.cast_smul_eq_nsmul K,CharP.cast_eq_zero,zero_smul])
  rw [←map_pow,ht,map_one]

include h in
theorem primary_equal {a b : Omega (plane Q)} (ha : a^p=1) (hb : b^p=1)
    (he : bar (plane Q) a=bar (plane Q) b) : a=b := by
  have hz : a*b⁻¹∈Subgroup.center (Omega (plane Q)) := central_div he
  have ht : Commute (a*b⁻¹) b := (Subgroup.mem_center_iff.mp hz b).symm
  apply mul_inv_eq_one.mp
  apply center_primary Q h p hz (n:=1)
  rw [pow_one]
  have hpow := ht.mul_pow p
  rw [inv_mul_cancel_right,ha,hb,mul_one] at hpow
  exact hpow.symm

#print axioms point_injective
#print axioms translation_pow
#print axioms primary_equal

end
end HS.AlmostSimple.Quadratic
