module

public import Witness.UnitOrthCount

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Matrix
variable {n q p : ℕ} {v u x y w : Vec K n}

variable [CharP K 2]

def step (v w : Vec K n) (g : SU K n) :=
  ∃ t : K, ∀ z : Vec K n, g.val *ᵥ z=z+pair v z • w+(t*pair v z-pair w z) • v

omit [CharP K 2] in
theorem step_prod {g k : SU K n} {z : Vec K n}
    (hv : pair v v=0) (hw : pair v w=0) (hz : pair v z=0)
    {a b : K} (hg : ∀ x, g.val *ᵥ x=x+pair v x • w+(a*pair v x-pair w x) • v)
    (hk : ∀ x, k.val *ᵥ x=x+pair v x • z+(b*pair v x-pair z x) • v) (x : Vec K n) :
    (g*k).val *ᵥ x=x+pair v x • (w+z)+((a+b-pair w z)*pair v x-pair (w+z) x) • v := by
  have hw' : pair w v=0 := by rw [←flip,hw,star_zero]
  rw [act_mul,hk,hg]
  simp only [right_add,right_smul,left_add,hv,hw',hz,mul_zero,add_zero]
  module

omit [CharP K 2] in
theorem step.mul {g k : SU K n} {z : Vec K n}
    (hg : step v w g) (hk : step v z k) (hv : pair v v=0) (hw : pair v w=0) (hz : pair v z=0) :
    step v (w+z) (g*k) := by
  obtain ⟨a,ha⟩ := hg
  obtain ⟨b,hb⟩ := hk
  exact ⟨_,step_prod hv hw hz ha hb⟩

def toggle (hv : lengthSq v=0) := transvection hv
  ⟨1,by change star (1:K)= -1; rw [star_one,CharTwo.neg_eq]⟩

theorem toggle_step (hv : lengthSq v=0) : step v 0 (toggle hv) :=
  ⟨1,fun x => by simp [toggle,tr_apply]⟩

theorem toggle_sq (hv : lengthSq v=0) : toggle hv*toggle hv=1 := by
  apply Subtype.ext
  apply mulVec_injective
  funext x
  rw [act_mul,act_one]
  simp [toggle,tr_apply,show pair v v=0 from hv,add_assoc,←add_smul,CharTwo.add_self_eq_zero]

#print axioms step_prod
#print axioms toggle_sq

end
end HS.AlmostSimple.Hermitian
