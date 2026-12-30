module

public import Witness.ProjectiveFourThreeDetColor
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

open Matrix
open scoped MatrixGroups

namespace HS.AlmostSimple.ProjectiveFourThree

abbrev V := Fin 2 → K

def reach (M : Small) : Set Small :=
  {X | ∃ P Q : SL(2,K), X=P.val*M*Q.val}

private def pair (u v : V) : Small := !![u 0,v 0;u 1,v 1]

private theorem pairExtension : ∀ u : V, u≠0 →
    ∃ v : V, (pair u v).det=1 := by decide +kernel

private theorem moveFirst (u : V) (hu : u≠0) : ∃ g : SL(2,K), g.val *ᵥ (Pi.single 0 1)=u := by
  obtain ⟨w,hw⟩ := pairExtension u hu
  refine ⟨⟨pair u w,hw⟩,?_⟩
  rw [Matrix.mulVec_single_one]
  change (pair u w).col 0=u
  ext i
  fin_cases i <;> rfl

private theorem move (x y : V) (hx : x≠0) (hy : y≠0) :
    ∃ g : SL(2,K), g.val *ᵥ x=y := by
  obtain ⟨a,ha⟩ := moveFirst x hx
  obtain ⟨b,hb⟩ := moveFirst y hy
  refine ⟨b*a⁻¹,?_⟩
  have hi : (a⁻¹).val*a.val=(1:Small) := by
    change (a⁻¹*a).val=(1:SL(2,K)).val
    rw [inv_mul_cancel]
  change (b.val*(a⁻¹).val) *ᵥ x = y
  rw [← ha,Matrix.mulVec_mulVec,Matrix.mul_assoc,hi,Matrix.mul_one,hb]

set_option maxRecDepth 12000 in
private theorem singular_split :
    ∀ M : Small, M≠0 → M.det=0 →
      ∃ u v : V, u≠0 ∧ v≠0 ∧ M=vecMulVec u v := by decide +kernel

theorem singular_reach {M X : Small} (hm : M≠0) (hd : M.det=0) (hx : X≠0) (hxd : X.det=0) :
    X ∈ reach M := by
  obtain ⟨u,v,hu,hv,rfl⟩ := singular_split M hm hd
  obtain ⟨u',v',hu',hv',rfl⟩ := singular_split X hx hxd
  obtain ⟨P,hP⟩ := move u u' hu hu'
  obtain ⟨Q,hQ⟩ := move v v' hv hv'
  refine ⟨P,Q.transpose,?_⟩
  change vecMulVec u' v'=P.val*(vecMulVec u v)*Q.val.transpose
  rw [Matrix.mul_vecMulVec,hP,Matrix.vecMulVec_mul,Matrix.vecMul_transpose,hQ]

theorem same_det_reach {M X : Small} (hm : M.det≠0) (h : X.det=M.det) :
    X ∈ reach M := by
  let P := X*M⁻¹
  have hP : P*M=X := by
    change (X*M⁻¹)*M=X
    rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hm),Matrix.mul_one]
  have he := congrArg Matrix.det hP
  rw [Matrix.det_mul,h] at he
  have hd : P.det=1 := mul_right_cancel₀ hm (he.trans (one_mul _).symm)
  refine ⟨⟨P,hd⟩,1,?_⟩
  change X=P*M*1
  rw [Matrix.mul_one,hP]

theorem rank_one_orbit_card_lower {M : Small} (hm : M≠0) (hd : M.det=0) :
    32 ≤ (reach M).ncard := by
  let f (X : {X : Small // X≠0 ∧ X.det=0}) : reach M :=
    ⟨X.val,singular_reach hm hd X.property.1 X.property.2⟩
  have hi : Function.Injective f := fun _ _ h => Subtype.ext
    (congrArg (fun X : reach M => X.val) h)
  have h := Nat.card_le_card_of_injective f hi
  rwa [singular_nonzero_card,Nat.card_coe_set_eq] at h

theorem determinant_orbit_card_lower {M : Small} (hm : M.det≠0) :
    24 ≤ (reach M).ncard := by
  let f (X : {X : Small // X.det=M.det}) : reach M :=
    ⟨X.val,same_det_reach hm X.property⟩
  have hi : Function.Injective f := fun _ _ h => Subtype.ext
    (congrArg (fun X : reach M => X.val) h)
  have h := Nat.card_le_card_of_injective f hi
  rwa [det_color_card M.det hm,Nat.card_coe_set_eq] at h

#print axioms rank_one_orbit_card_lower
#print axioms determinant_orbit_card_lower
end HS.AlmostSimple.ProjectiveFourThree
