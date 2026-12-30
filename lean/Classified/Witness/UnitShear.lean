module

public import Witness.UnitPrimary

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Matrix
variable {n q p : ℕ} {v u x y w : Vec K n}

theorem trace_surj [Finite K] (h : FieldSize K q) {a : K} (ha : star a=a) :
    ∃ b, star b+b=a := by
  obtain ⟨x,hx⟩ : ∃ x : K, star x+x≠0 := by
    by_contra! he
    have ht : traceZero K=⊤ := top_unique fun x _ => eq_neg_of_add_eq_zero_left (he x)
    have hc := trace_card h
    rw [ht,AddSubgroup.card_top,h.card] at hc
    have := h.two
    nlinarith
  refine ⟨a/(star x+x)*x,?_⟩
  rw [StarMul.star_mul,star_div₀,ha,star_add,star_star,add_comm x,mul_comm (star x),
    ←mul_add,div_mul_cancel₀ _ hx]

def shearMat (v w : Vec K n) (t : K) :=
  (1+vecMulVec w (star v))*(1+vecMulVec v (star (star t • v-w)))

theorem shear_apply (hv : pair v v=0) (w : Vec K n) (t : K) (x : Vec K n) :
    shearMat v w t *ᵥ x=x+pair v x • w+(t*pair v x-pair w x) • v := by
  rw [shearMat,←mulVec_mulVec,add_mulVec,one_mulVec,add_mulVec,one_mulVec,
    outer_vec,outer_vec,right_add,right_smul,hv,mul_zero,add_zero,
    left_sub,left_smul,star_star,add_right_comm]

theorem shear_preserve (hv : pair v v=0) (hw : pair v w=0)
    {t : K} (ht : star t+t= -pair w w) (x y : Vec K n) :
    pair (shearMat v w t *ᵥ x) (shearMat v w t *ᵥ y)=pair x y := by
  have hw' : pair w v=0 := by rw [←flip,hw,star_zero]
  have hh : pair w w= -(star t+t) := by rw [ht,neg_neg]
  rw [shear_apply hv,shear_apply hv]
  simp only [left_add,right_add,left_smul,right_smul,star_sub,StarMul.star_mul,flip,hv,hw,hw',hh]
  ring

theorem mat_unitary (M : Matrix (Fin n) (Fin n) K) (h : ∀ x y, pair (M *ᵥ x) (M *ᵥ y)=pair x y) :
    M ∈ U K n := by
  rw [mem_unitaryGroup_iff']
  ext i j
  have he := h (Pi.single i 1) (Pi.single j 1)
  rw [mulVec_single_one,mulVec_single_one,pair,pair,dotProduct_single_one] at he
  rw [Matrix.mul_apply]
  simpa [star_eq_conjTranspose,dotProduct,Matrix.one_apply,Pi.single_apply,
    apply_ite star,eq_comm] using he

theorem shear_exists [Finite K] (h : FieldSize K q) (hv : pair v v=0) (hw : pair v w=0) :
    ∃ g∈flag v, ∃ t : K, ∀ x, g.val *ᵥ x=x+pair v x • w+(t*pair v x-pair w x) • v := by
  obtain ⟨t,ht⟩ := trace_surj h (a:= -pair w w) (by rw [star_neg,flip])
  have hw' : pair w v=0 := by rw [←flip,hw,star_zero]
  have hd : (shearMat v w t).det=1 := by
    rw [shearMat,det_mul,det_outer,det_outer,show star v ⬝ᵥ w=0 from hw,
      show star (star t • v-w) ⬝ᵥ v=pair (star t • v-w) v from rfl,
      left_sub,left_smul,hv,hw']
    simp
  let g : SU K n := ⟨shearMat v w t,mat_unitary _ (shear_preserve hv hw ht),hd⟩
  have he (x) : g.val *ᵥ x=x+pair v x • w+(t*pair v x-pair w x) • v := shear_apply hv w t x
  refine ⟨g,⟨by simp [he,hv,hw'],fun x hx => ⟨-pair w x,by simp [he,hx]⟩⟩,t,he⟩

#print axioms shear_exists

end
end HS.AlmostSimple.Hermitian
