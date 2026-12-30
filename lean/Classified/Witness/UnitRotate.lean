module

public import Witness.UnitLayers

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Matrix
variable {n d : ℕ} [CharP K 2] (W : Window K n d)
variable {α : Type} [MulAction (SU K n) α]

omit [CharP K 2] in
theorem rotated {g k : SU K n} {z : Vec K d} (hk : step W.v (W.L z) k)
    (hg : g.val *ᵥ W.v=W.v) :
    step W.v (g.val *ᵥ W.L z) (g*k*g⁻¹) := by
  obtain ⟨a,ha⟩ := hk
  refine ⟨a,fun x => ?_⟩
  have hx : g.val *ᵥ ((g⁻¹).val *ᵥ x)=x := by rw [←act_mul,mul_inv_cancel,act_one]
  have hv := preserve g W.v ((g⁻¹).val *ᵥ x)
  have hz := preserve g (W.L z) ((g⁻¹).val *ᵥ x)
  rw [hx,hg] at hv
  rw [hx] at hz
  rw [act_mul,act_mul,ha,mulVec_add,mulVec_add,mulVec_smul,mulVec_smul,hx,hg,←hv,←hz]

omit [CharP K 2] in
theorem rotate_held {g : SU K n} {x : α} {z w : Vec K d}
    (hz : held W x z) (hg : g.val *ᵥ W.v=W.v) (he : g.val *ᵥ W.L z=W.L w) :
    held W (g • x) w := by
  obtain ⟨k,hk,ht⟩ := hz
  exact ⟨g*k*g⁻¹,he ▸ rotated W hk hg,by simp [SemigroupAction.mul_smul,ht]⟩

theorem rotate_moved {g : SU K n} {x : α}
    (hx : toggle W.null • x≠x) (hg : g.val *ᵥ W.v=W.v) : toggle W.null • (g • x)≠g • x := by
  have he : g*toggle W.null=toggle W.null*g := by
    unfold toggle
    rw [←mul_inv_eq_iff_eq_mul]
    exact tr_scale W.null g 1 (by rw [one_smul,hg]) _ _ (by simp [norm])
  rw [←SemigroupAction.mul_smul,←he,SemigroupAction.mul_smul]
  exact (MulAction.injective _).ne hx

#print axioms rotate_held

end
end HS.AlmostSimple.Hermitian
