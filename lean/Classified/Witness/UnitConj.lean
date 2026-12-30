module

public import Witness.UnitGenerate

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Matrix
variable {n q p : ℕ} {v u x y w : Vec K n}

def incl : SU K n →* U K n where
  toFun g := ⟨g.val,g.property.1⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem incl_inj : Function.Injective (incl (K:=K) (n:=n)) :=
  fun _ _ e => Subtype.ext (congrArg (fun z : U K n => z.val) e)

def castConj (g : U K n) (x : SU K n) : SU K n :=
  ⟨(g*incl x*g⁻¹).val,(g*incl x*g⁻¹).property,by
    change (g.val*x.val*(g⁻¹).val).det=1
    rw [det_mul,det_mul,show x.val.det=1 from x.property.2,mul_one,←det_mul,
      ←UnitaryGroup.mul_val,mul_inv_cancel,UnitaryGroup.one_val,det_one]⟩

theorem incl_cast (g : U K n) (x : SU K n) : incl (castConj g x)=g*incl x*g⁻¹ := rfl

def unitAut (g : U K n) : MulAut (SU K n) where
  toFun := castConj g
  invFun := castConj g⁻¹
  left_inv x := by apply incl_inj; rw [incl_cast,incl_cast]; group
  right_inv x := by apply incl_inj; rw [incl_cast,incl_cast]; group
  map_mul' x y := by apply incl_inj; rw [map_mul,incl_cast,incl_cast,incl_cast,map_mul]; group

def descend (f : MulAut (SU K n)) : MulAut (PSU K n) :=
  QuotientGroup.congr _ _ f (Subgroup.characteristic_iff_map_eq.mp inferInstance f)

def unitAction (K : Type) [Field K] [StarRing K] (n : ℕ) : U K n →* MulAut (PSU K n) where
  toFun g := descend (unitAut g)
  map_one' := by
    apply MulEquiv.ext
    intro z
    obtain ⟨x,rfl⟩ := (show Function.Surjective (π K n) from QuotientGroup.mk'_surjective _) z
    change π K n (castConj 1 x)=π K n x
    exact congrArg (π K n) (incl_inj (by rw [incl_cast,one_mul,inv_one,mul_one]))
  map_mul' g k := by
    apply MulEquiv.ext
    intro z
    obtain ⟨x,rfl⟩ := (show Function.Surjective (π K n) from QuotientGroup.mk'_surjective _) z
    change π K n (castConj (g*k) x)=π K n (castConj g (castConj k x))
    apply congrArg (π K n)
    apply incl_inj
    rw [incl_cast,incl_cast,incl_cast]
    group

theorem unit_root (g : U K n) (hx : lengthSq x=0) (hy : lengthSq y=0)
    (he : g.val *ᵥ x=y) (a : Parameter K) :
    unitAction K n g (root hx a)=root hy a := by
  change π K n (castConj g (transvection hx a.toAdd))=π K n (transvection hy a.toAdd)
  apply congrArg (π K n)
  apply Subtype.ext
  change g.val*(1+par a • vecMulVec x (star x))*star g.val=
    1+par a • vecMulVec y (star y)
  rw [mul_add,mul_one,add_mul,mem_unitaryGroup_iff.mp g.property,mul_smul_comm,
    smul_mul_assoc,mul_vecMulVec,vecMulVec_mul,star_eq_conjTranspose,←star_mulVec,he]

#print axioms unitAction
#print axioms unit_root

end
end HS.AlmostSimple.Hermitian
