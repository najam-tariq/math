module

public import Witness.UnitSkew

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Matrix
variable {n d q p : ℕ} {v w z : Vec K n}

variable {g k : SU K n}

theorem step.neg (hg : step v w g) (hv : lengthSq v=0) (hw : pair v w=0) :
    step v (-w) g⁻¹ := by
  obtain ⟨t,ht⟩ := hg
  have hw' : pair w v=0 := by rw [←flip,hw,star_zero]
  refine ⟨-t-pair w w,fun x => ?_⟩
  have hz : pair (-w) x= -pair w x := by simp [pair]
  rw [hz]
  apply Function.LeftInverse.injective (show Function.LeftInverse
    (Matrix.mulVec (g⁻¹).val) (Matrix.mulVec g.val) from act_inv g)
  rw [←act_mul,mul_inv_cancel,act_one,ht]
  simp only [right_add,right_smul,show pair v v=0 from hv,hw,hw',smul_neg,
    show ∀ a b : Vec K n, pair a (-b)= -pair a b by intros; simp [pair],neg_zero,mul_zero,add_zero]
  module

theorem tr_step (hv : lengthSq v=0) (a : traceZero K) : step v 0 (transvection hv a) :=
  ⟨a.val,fun x => by simp [tr_apply]⟩

theorem step.exch (hg : step v w g) (hk : step v z k) (hv : lengthSq v=0)
    (hw : pair v w=0) (hz : pair v z=0) :
    g*k=transvection hv (skewForm w z)*(k*g) := by
  obtain ⟨a,ha⟩ := hg
  obtain ⟨b,hb⟩ := hk
  have hq := step_prod (show pair v v=0 from hv) hz hw hb ha
  have ht (x) : (transvection hv (skewForm w z)).val *ᵥ x =
      x+pair v x • (0:Vec K n)+((pair z w-pair w z)*pair v x-pair 0 x) • v := by
    rw [tr_apply,smul_zero,add_zero,left_zero,sub_zero]; rfl
  have hr := step_prod (show pair v v=0 from hv) (right_zero _) (show pair v (z+w)=0 by simp [hz,hw]) ht hq
  apply Subtype.ext
  apply mulVec_injective
  funext x
  rw [step_prod (show pair v v=0 from hv) hw hz ha hb,hr,zero_add,add_comm z w,left_zero,sub_zero,
    show pair z w-pair w z+(b+a-pair z w)=a+b-pair w z by ring]

theorem step.comm (hg : step v w g) (hv : lengthSq v=0) (hw : pair v w=0)
    (a : traceZero K) : Commute g (transvection hv a) := by
  have he : g.val *ᵥ v=v := by
    obtain ⟨t,ht⟩ := hg
    have hh : pair w v=0 := by rw [←flip,hw,star_zero]
    simp [ht,hh,show pair v v=0 from hv]
  rw [commute_iff_eq,←mul_inv_eq_iff_eq_mul]
  exact tr_scale hv g 1 (by rw [one_smul,he]) a a (by simp [norm])

#print axioms step.neg
#print axioms step.exch

end
end HS.AlmostSimple.Hermitian
