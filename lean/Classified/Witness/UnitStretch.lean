module

public import Witness.UnitOdd

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Matrix
variable {n d q p : ℕ} {v w z : Vec K n}

def stretch (v w : Vec K n) (c : K) : Matrix (Fin n) (Fin n) K :=
  1+(c-1) • vecMulVec v (star w)

theorem stretch_det (hw : pair w v=1) (c : K) : (stretch v w c).det=c := by
  rw [stretch,←smul_vecMulVec,det_outer,dotProduct_smul,show star w ⬝ᵥ v=1 from hw,
    smul_eq_mul,mul_one,add_sub_cancel]

theorem stretch_act (v w z : Vec K n) (c : K) :
    stretch v w c *ᵥ z=z+((c-1)*pair w z) • v := by
  rw [stretch,add_mulVec,one_mulVec,smul_mulVec,outer_vec,smul_smul]

theorem stretch_mul (hw : pair w v=1) (c b : K) :
    stretch v w c*stretch v w b=stretch v w (c*b) := by
  apply mulVec_injective
  funext z
  rw [←mulVec_mulVec,stretch_act,stretch_act,stretch_act,right_add,right_smul,hw]
  module

theorem stretch_star (v w : Vec K n) (c : K) : (stretch v w c)ᴴ=stretch w v (star c) := by
  simp [stretch]

theorem stretch_comm (hv : pair v v=0) (hw : pair w w=0) (c b : K) :
    stretch v w c*stretch w v b=stretch w v b*stretch v w c := by
  apply mulVec_injective
  funext z
  rw [←mulVec_mulVec,←mulVec_mulVec,stretch_act,stretch_act,stretch_act,stretch_act,
    right_add,right_smul,hw,right_add,right_smul,hv]
  module

theorem stretch_unit (hv : pair v v=0) (hw : pair w w=0) (he : pair w v=1)
    {c : K} (hc : c≠0) :
    stretch v w c*stretch w v (star c)⁻¹∈U K n := by
  have he' : pair v w=1 := by rw [←flip,he,star_one]
  rw [mem_unitaryGroup_iff,star_eq_conjTranspose,conjTranspose_mul,stretch_star,stretch_star,
    star_inv₀,star_star,←Matrix.mul_assoc,Matrix.mul_assoc (stretch v w c),
    stretch_comm hw hv,←Matrix.mul_assoc,stretch_mul he,mul_inv_cancel₀ hc,
    Matrix.mul_assoc,stretch_mul he',inv_mul_cancel₀ (by simpa using hc)]
  simp [stretch]

#print axioms stretch_unit

end
end HS.AlmostSimple.Hermitian
