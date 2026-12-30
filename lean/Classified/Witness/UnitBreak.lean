module

public import Witness.UnitDegreeAll

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Matrix
variable {n d q : ℕ} (W : Window K n d)
variable {α : Type} [MulAction (SU K n) α]


def zone (x : α) := {y : α | centralFix W y=centralFix W x}

def Breaker (W : Window K n d) :=
  ∀ (M : AddSubgroup (traceZero K)), M≠⊤ → ∀ a : Vec K d, a≠0 →
    ∃ g : SU K n, ∃ c : K, ∃ b : Vec K d,
      Matrix.mulVec g.val W.v=c • W.v ∧ star c • Matrix.mulVec g.val (W.L a)=W.L b ∧
      (norm c=1 ∨ M=⊥) ∧ skewForm a b∉M

theorem moved_label {c : K} {a b : Vec K d} {g : SU K n} {x : α}
    (hg : g.val *ᵥ W.v=c • W.v) (he : star c • (g.val *ᵥ W.L a)=W.L b)
    (ha : a∈labels W x) : b∈labels W (g • x) := by
  obtain ⟨k,⟨t,ht⟩,hk⟩ := ha
  refine ⟨g*k*g⁻¹,⟨t*star c*c,fun y => ?_⟩,by simp [SemigroupAction.mul_smul,hk]⟩
  have hy : g.val *ᵥ ((g⁻¹).val *ᵥ y)=y := by rw [←act_mul,mul_inv_cancel,act_one]
  have hv := preserve g W.v ((g⁻¹).val *ᵥ y)
  have hz := preserve g (W.L a) ((g⁻¹).val *ᵥ y)
  rw [hy,hg,left_smul] at hv
  rw [hy] at hz
  rw [act_mul,act_mul,ht,mulVec_add,mulVec_add,mulVec_smul,mulVec_smul,hy,hg,←hv,←hz,
    ←he,left_smul,star_star]
  module

theorem stable_center {c : K} {g : SU K n} {x : α}
    (hg : g.val *ᵥ W.v=c • W.v) (hc : norm c=1 ∨ centralFix W x=⊥) :
    centralFix W (g • x)=centralFix W x := by
  have hc0 : c≠0 := fun e => act_ne g W.ne (by rw [hg,e,zero_smul])
  ext a
  let r : RealPart K := ⟨norm c,norm_fixed c⟩
  let b := dil r⁻¹ a
  have htr := tr_scale W.null g c hg b a (by
    change (norm c)⁻¹*a.val*norm c=a.val
    rw [mul_right_comm,inv_mul_cancel₀ (norm_ne hc0),one_mul])
  change transvection _ _ • (g • x)=g • x ↔ a∈centralFix W x
  rw [←SemigroupAction.mul_smul,←mul_inv_eq_iff_eq_mul.mp htr,SemigroupAction.mul_smul,
    (MulAction.injective g).eq_iff]
  change b∈centralFix W x ↔ _
  rcases hc with he|he
  · have hb : b=a := Subtype.ext (by
      change (norm c)⁻¹*a.val=a.val
      rw [he,inv_one,one_mul])
    rw [hb]
  rw [he,AddSubgroup.mem_bot,AddSubgroup.mem_bot]
  have e : dil r⁻¹ 0=0 := Subtype.ext (by rw [dil_val]; exact mul_zero _)
  exact (dil_inj r⁻¹ (inv_ne_zero (norm_ne hc0))).eq_iff' e

#print axioms moved_label
#print axioms stable_center

end
end HS.AlmostSimple.Hermitian
