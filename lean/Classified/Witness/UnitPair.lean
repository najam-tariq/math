module

public import Witness.UnitDegree

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Matrix
variable {n q p : ℕ} {v u x y w : Vec K n}

def pair (x y : Vec K n) := star x ⬝ᵥ y

theorem flip (x y : Vec K n) : star (pair x y)=pair y x := (star_dotProduct y x).symm

@[simp] theorem right_add (x y z : Vec K n) : pair x (y+z)=pair x y+pair x z :=
  dotProduct_add _ _ _
@[simp] theorem right_sub (x y z : Vec K n) : pair x (y-z)=pair x y-pair x z :=
  dotProduct_sub _ _ _
@[simp] theorem right_smul (x y : Vec K n) (a : K) : pair x (a • y)=a*pair x y :=
  dotProduct_smul _ _ _
@[simp] theorem left_add (x y z : Vec K n) : pair (x+y) z=pair x z+pair y z := by
  simp only [pair,star_add,add_dotProduct]
@[simp] theorem left_sub (x y z : Vec K n) : pair (x-y) z=pair x z-pair y z := by
  simp only [pair,star_sub,sub_dotProduct]
@[simp] theorem left_smul (x y : Vec K n) (a : K) : pair (a • x) y=star a*pair x y := by
  simp only [pair,star_smul,smul_dotProduct,smul_eq_mul]
@[simp] theorem left_zero (x : Vec K n) : pair 0 x=0 := by simp [pair]
@[simp] theorem right_zero (x : Vec K n) : pair x 0=0 := by simp [pair]

theorem partner (hv : v≠0) : ∃ u, pair v u=1 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  change v i≠0 at hi
  refine ⟨Pi.single i (star (v i))⁻¹,?_⟩
  rw [pair,dotProduct_single,Pi.star_apply,mul_inv_cancel₀ (by simpa using hi)]

theorem pair_ext (h : ∀ z, pair x z=pair y z) : x=y := by
  funext i
  simpa [pair,dotProduct_single_one] using h (Pi.single i 1)

theorem perp_scalar (hu : pair v u=1) (hz : ∀ z, pair v z=0 → pair x z=0) :
    x=pair u x • v := by
  apply pair_ext
  intro z
  have he := hz (z-pair v z • u) (by simp [hu])
  rw [right_sub,right_smul,sub_eq_zero] at he
  rw [left_smul,flip,he,mul_comm]

theorem preserve (g : SU K n) (x y : Vec K n) : pair (g.val *ᵥ x) (g.val *ᵥ y)=pair x y := by
  rw [pair,star_mulVec,←dotProduct_mulVec,mulVec_mulVec,←star_eq_conjTranspose,
    mem_unitaryGroup_iff'.mp g.property.1,one_mulVec]
  rfl

theorem outer_vec (v w x : Vec K n) : vecMulVec v (star w) *ᵥ x=pair w x • v := by
  rw [vecMulVec_mulVec]
  ext i
  exact mul_comm _ _

#print axioms perp_scalar
#print axioms preserve

end
end HS.AlmostSimple.Hermitian
