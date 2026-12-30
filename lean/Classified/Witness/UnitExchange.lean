module

public import Witness.UnitSteps

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Matrix
variable {n q p : ℕ} {v u x y w : Vec K n}

variable [CharP K 2] {g k : SU K n} {z : Vec K n}

omit [StarRing K] in
theorem twice_zero (x : Vec K n) : x+x=0 := by ext i; exact CharTwo.add_self_eq_zero (x i)

theorem step.inv (hg : step v w g) (hv : lengthSq v=0) (hw : pair v w=0) :
    step v w g⁻¹ := by
  have hh := hg.mul hg hv hw hw
  rw [twice_zero] at hh
  have ht : (g*g)*(g*g)=1 := by
    obtain ⟨t,ht⟩ := hh
    apply Subtype.ext
    apply mulVec_injective
    funext x
    rw [step_prod (show pair v v=0 from hv) (right_zero _) (right_zero _) ht ht,act_one]
    simp [CharTwo.add_self_eq_zero]
  have he : g⁻¹=g*g*g := inv_eq_of_mul_eq_one_left (by rw [mul_assoc (g*g)]; exact ht)
  rw [he]
  simpa only [zero_add] using hh.mul hg hv (right_zero _) hw

theorem step.exchange (hg : step v w g) (hk : step v z k) (hv : lengthSq v=0)
    (hw : pair v w=0) (hz : pair v z=0) (he : cross w z=1) :
    g*k=toggle hv*(k*g) := by
  obtain ⟨a,ha⟩ := hg
  obtain ⟨b,hb⟩ := hk
  have hp := step_prod (show pair v v=0 from hv) hw hz ha hb
  have hq := step_prod (show pair v v=0 from hv) hz hw hb ha
  have ht (x) : (toggle hv).val *ᵥ x=x+pair v x • (0:Vec K n)+(1*pair v x-pair 0 x) • v := by
    simp [toggle,tr_apply]
  have hr := step_prod (show pair v v=0 from hv) (right_zero _) (show pair v (z+w)=0 by simp [hz,hw]) ht hq
  apply Subtype.ext
  apply mulVec_injective
  funext x
  rw [hp,hr,zero_add,add_comm z w,left_zero,sub_zero]
  have hh : a+b-pair w z=1+(b+a-pair z w) := by
    unfold cross at he
    rw [sub_eq_add_neg,sub_eq_add_neg,CharTwo.neg_eq,CharTwo.neg_eq,←he]
    linear_combination -(CharTwo.add_self_eq_zero (pair z w))
  rw [hh]

#print axioms step.exchange

end
end HS.AlmostSimple.Hermitian
