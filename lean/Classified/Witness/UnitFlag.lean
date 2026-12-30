module

public import Witness.UnitPair

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Matrix
variable {n q p : ℕ} {v u x y w : Vec K n}

@[simp] theorem act_mul (g k : SU K n) (x : Vec K n) :
    (g*k).val *ᵥ x=g.val *ᵥ (k.val *ᵥ x) := (mulVec_mulVec _ _ _).symm
@[simp] theorem act_one (x : Vec K n) : (1:SU K n).val *ᵥ x=x := one_mulVec _
@[simp] theorem act_inv (g : SU K n) (x : Vec K n) : (g⁻¹).val *ᵥ (g.val *ᵥ x)=x := by
  rw [←act_mul,inv_mul_cancel,act_one]

theorem act_ne (g : SU K n) (hx : x≠0) : g.val *ᵥ x≠0 := by
  intro e
  apply hx
  rw [←act_inv g x,e,mulVec_zero]

def flag (v : Vec K n) : Subgroup (SU K n) where
  carrier := {g | g.val *ᵥ v=v ∧ ∀ x, pair v x=0 → ∃ t : K, g.val *ᵥ x=x+t • v}
  one_mem' := ⟨act_one _,fun x _ => ⟨0,by simp⟩⟩
  mul_mem' := by
    rintro g k ⟨hg,hg'⟩ ⟨hk,hk'⟩
    refine ⟨by rw [act_mul,hk,hg],fun x hx => ?_⟩
    obtain ⟨a,ha⟩ := hg' x hx
    obtain ⟨b,hb⟩ := hk' x hx
    exact ⟨a+b,by rw [act_mul,hb,mulVec_add,mulVec_smul,hg,ha,add_smul,add_assoc]⟩
  inv_mem' := by
    rintro g ⟨hg,hg'⟩
    have he : (g⁻¹).val *ᵥ v=v := (congrArg ((g⁻¹).val *ᵥ ·) hg).symm.trans (act_inv g v)
    refine ⟨he,fun x hx => ?_⟩
    obtain ⟨a,ha⟩ := hg' x hx
    have hh := act_inv g x
    rw [ha,mulVec_add,mulVec_smul,he] at hh
    exact ⟨-a,by rw [neg_smul,←sub_eq_add_neg]; exact eq_sub_of_add_eq hh⟩

theorem cube_zero {g : SU K n} (hg : g∈flag v) : (g.val-1)^3=0 := by
  apply Matrix.mulVec_injective
  funext z
  have he := preserve g v z
  rw [hg.1] at he
  obtain ⟨a,ha⟩ := hg.2 (g.val *ᵥ z-z) (by rw [right_sub,he,sub_self])
  rw [pow_succ,pow_two,←mulVec_mulVec,←mulVec_mulVec,show (g.val-1) *ᵥ z=g.val *ᵥ z-z by rw [sub_mulVec,one_mulVec]]
  have hz : (g.val-1) *ᵥ (g.val *ᵥ z-z)=a • v := by
    rw [sub_mulVec,one_mulVec,ha,add_sub_cancel_left]
  rw [hz,sub_mulVec,mulVec_smul,hg.1,one_mulVec,sub_self,zero_mulVec]

#print axioms cube_zero

end
end HS.AlmostSimple.Hermitian
