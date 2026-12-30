module

public import Witness.FieldRootOrbit

set_option backward.privateInPublic true

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators Pointwise commutatorElement
namespace HS.AlmostSimple.FieldGeometry

open FieldRankOne
variable {K : Type} [Field K] {n : ℕ}

def Same (u v : V K n) : Prop := ∃ c : K, c≠0 ∧ u=c • v

variable {x y : PSL(n,K)} {u v a b r s : V K n}

theorem Same.refl (u : V K n) : Same u u := ⟨1,one_ne_zero,(one_smul _ _).symm⟩

theorem Same.symm (h : Same u v) : Same v u := by
  obtain ⟨c,hc,rfl⟩ := h
  exact ⟨c⁻¹,inv_ne_zero hc,by rw [smul_smul,inv_mul_cancel₀ hc,one_smul]⟩

theorem Same.trans (h : Same u v) (h' : Same v a) : Same u a := by
  obtain ⟨c,hc,rfl⟩ := h
  obtain ⟨d,hd,rfl⟩ := h'
  exact ⟨c*d,mul_ne_zero hc hd,by rw [smul_smul]⟩

theorem vec_coord (hu : u≠0) : ∃ i, u i≠0 := by
  by_contra! h
  exact hu (funext h)

theorem separate (hu : u≠0) (hv : v≠0) (hne : ¬Same u v) :
    ∃ z : V K n, u ⬝ᵥ z≠0 ∧ v ⬝ᵥ z=0 := by
  obtain ⟨i,hi⟩ := vec_coord hv
  by_contra! h
  have he : u=(u i/v i) • v := by
    funext j
    have hw := h (Pi.single j 1-Pi.single i (v j/v i))
    rw [dotProduct_sub,dotProduct_sub,dotProduct_single_one,dotProduct_single_one,
      dotProduct_single,dotProduct_single,mul_div_cancel₀ _ hi,sub_self] at hw
    have hh := sub_eq_zero.mp (not_not.mp (fun hn => hw hn rfl))
    rw [hh,Pi.smul_apply,smul_eq_mul]
    ring
  exact hne ⟨_,fun e => hu (by rwa [e,zero_smul] at he),he⟩

theorem Edge.comm_orth (hx : Edge x u v) (hy : Edge y a b)
    (h1 : v ⬝ᵥ a=0) (h2 : b ⬝ᵥ u=0) : Commute x y := by
  have he : Commute (element u v hx.orth) (element a b hy.orth) := by
    apply Subtype.ext
    change T u v*T a b=T a b*T u v
    simp only [T,Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,Matrix.one_mul,
      vecMulVec_mul_vecMulVec,h1,h2,zero_smul,vecMulVec_zero,add_zero]
    abel
  exact hx.value ▸ hy.value ▸ he.map (project n)

theorem Edge.comm_left (hx : Edge x u v) (hy : Edge y a b)
    (h : Same u a) : Commute x y := by
  obtain ⟨c,hc,he⟩ := h
  obtain ⟨d,hd,he'⟩ := Same.symm ⟨c,hc,he⟩
  apply hx.comm_orth hy
  · rw [he',dotProduct_smul,hx.orth,smul_zero]
  · rw [he,dotProduct_smul,hy.orth,smul_zero]

theorem Edge.comm_right (hx : Edge x u v) (hy : Edge y a b)
    (h : Same v b) : Commute x y := by
  obtain ⟨d,_,he'⟩ := h.symm
  obtain ⟨c,_,he⟩ := h
  apply hx.comm_orth hy
  · rw [he,smul_dotProduct,hy.orth,smul_zero]
  · rw [he',smul_dotProduct,hx.orth,smul_zero]

def Tiny (x : PSL(n,K)) := ∃ u v : V K n, ∃ h : v ⬝ᵥ u=0, project n (element u v h)=x

theorem Root.tiny (h : Root x) : Tiny x := by
  obtain ⟨u,v,h⟩ := h
  exact ⟨u,v,h.orth,h.value⟩

theorem tiny_one : Tiny (1:PSL(n,K)) := by
  have h : (0:V K n) ⬝ᵥ (0:V K n)=0 := by simp
  have he : element 0 0 h=1 := Subtype.ext (by
    change T 0 0=(1:Mat K n)
    simp [T])
  exact ⟨0,0,h,by rw [he,map_one]⟩

theorem Edge.raw_comm (hx : Edge x u v) (hy : Edge y a b) (hc : Commute x y) :
    Commute (element u v hx.orth) (element a b hy.orth) := by
  apply comm_lift _ _ _ _ hy.left
  rw [hx.value,hy.value]
  exact hc

private theorem fixed_point (hx : Edge x u v) (hy : Edge y a b) (hc : Commute x y) :
    ∃ w : V K n, w≠0 ∧ (element u v hx.orth * element a b hy.orth).val *ᵥ w=w := by
  let A := element u v hx.orth
  let B := element a b hy.orth
  have hfix : A.val *ᵥ u=u := by rw [mulVec_element,hx.orth,zero_smul,add_zero]
  by_cases h : B.val *ᵥ u=u
  · refine ⟨u,hx.left,?_⟩
    change (A.val*B.val) *ᵥ u=u
    rw [←mulVec_mulVec,h,hfix]
  · have hB : B.val *ᵥ (B.val *ᵥ u-u)=B.val *ᵥ u-u := by
      have he : B.val *ᵥ u-u=(b ⬝ᵥ u) • a := by rw [mulVec_element,add_sub_cancel_left]
      rw [he,Matrix.mulVec_smul,mulVec_element,hy.orth,zero_smul,add_zero]
    refine ⟨B.val *ᵥ u-u,sub_ne_zero.mpr h,?_⟩
    have he : A.val*B.val=B.val*A.val := congrArg Subtype.val (hx.raw_comm hy hc).eq
    change (A.val*B.val) *ᵥ _ = _
    rw [←mulVec_mulVec,hB,Matrix.mulVec_sub,mulVec_mulVec,he,←mulVec_mulVec,hfix]

private theorem first_factor (hx : Edge x u v) (hy : Edge y a b) (hc : Commute x y)
    (ho : s ⬝ᵥ r=0) (hp : project n (element r s ho)=x*y) (hne : ¬Same v b) :
    Same u r := by
  obtain ⟨w,hw,hf⟩ := fixed_point hx hy hc
  have hE := lift_eq hw hf (element_sq r s ho)
    (by rw [hp,map_mul,hx.value,hy.value])
  obtain ⟨z,hz,hz'⟩ := separate hx.right hy.right hne
  have he := congrArg (fun g : SL(n,K) => g.val *ᵥ z) hE
  change (element r s ho).val *ᵥ z =
    ((element u v hx.orth).val*(element a b hy.orth).val) *ᵥ z at he
  rw [←mulVec_mulVec,mulVec_element,mulVec_element a b,hz',zero_smul,add_zero,mulVec_element] at he
  have hh := add_left_cancel he
  have heq : u=((v ⬝ᵥ z)⁻¹ * (s ⬝ᵥ z)) • r := by
    rw [SemigroupAction.mul_smul,hh,inv_smul_smul₀ hz]
  exact ⟨_,fun h => hx.left (by rwa [h,zero_smul] at heq),heq⟩

theorem Edge.share (hx : Edge x u v) (hy : Edge y a b) (hc : Commute x y)
    (ht : Tiny (x*y)) : Same u a ∨ Same v b := by
  obtain ⟨r,s,ho,hp⟩ := ht
  by_cases h : Same v b
  · exact Or.inr h
  · exact Or.inl ((first_factor hx hy hc ho hp h).trans
      (first_factor hy hx hc.symm ho (hp.trans hc.eq) (fun e => h e.symm)).symm)

#print axioms Edge.share
#print axioms Edge.comm_left
#print axioms Edge.comm_right

end HS.AlmostSimple.FieldGeometry
