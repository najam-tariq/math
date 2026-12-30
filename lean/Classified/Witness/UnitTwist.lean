module

public import Witness.UnitFieldAct

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Matrix
variable {n q p : ℕ} {v u x y w : Vec K n}

def push (σ : RingAut K) (x : Vec K n) : Vec K n := fun i => σ (x i)

theorem push_pair (h : FieldSize K q) (σ : RingAut K) (x y : Vec K n) :
    pair (push σ x) (push σ y)=σ (pair x y) := by
  simp [pair,dotProduct,push,map_sum,star_map h]

theorem push_null (h : FieldSize K q) (σ : RingAut K) (hx : lengthSq x=0) :
    lengthSq (push σ x)=0 := by
  change pair _ _=0
  rw [push_pair h,show pair x x=0 from hx,map_zero]

theorem twist_root (h : FieldSize K q) (σ : RingAut K) (hx : lengthSq x=0)
    (a b : Parameter K) (he : σ (par a)=par b) :
    twist h n σ (root hx a)=root (push_null h σ hx) b := by
  apply congrArg (π K n)
  apply Subtype.ext
  change σ.toRingHom.mapMatrix (1+par a • vecMulVec x (star x))=
    1+par b • vecMulVec (push σ x) (star (push σ x))
  rw [map_add,map_one]
  apply congrArg (1+·)
  ext i j
  change σ (par a*(x i * star (x j)))=par b*(σ (x i)*star (σ (x j)))
  rw [map_mul,map_mul,he,star_map h]

theorem star_align (h : FieldSize K q) {F : MulAut (PSU K n)} (hy : Aligned F x y)
    {c : K} (hc : norm c= -1) :
    Aligned (twist h n starRingAut*F) x (c • star y) := by
  let σ : RingAut K := starRingAut
  have hz : lengthSq (star y)=0 := push_null h σ hy.target
  refine ⟨hy.source,null_smul hz c,fun a => ?_⟩
  rw [MulAut.mul_apply,hy.param,root_scaled hz]
  refine twist_root h σ hy.target a (scaled c a) ?_
  change star (par a)=par a*norm c
  rw [hc,mul_neg_one]
  exact a.toAdd.property

#print axioms twist_root
#print axioms star_align

end
end HS.AlmostSimple.Hermitian
