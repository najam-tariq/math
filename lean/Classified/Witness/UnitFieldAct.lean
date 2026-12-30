module

public import Witness.UnitPositive

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Matrix
variable {n q p : ℕ} {v u x y w : Vec K n}

theorem star_map (h : FieldSize K q) (σ : RingAut K) (a : K) :
    σ (star a)=star (σ a) := by rw [h.conj,h.conj,map_pow]

theorem matrix_map_star (h : FieldSize K q) (σ : RingAut K) (M : Matrix (Fin n) (Fin n) K) :
    σ.toRingHom.mapMatrix (star M)=star (σ.toRingHom.mapMatrix M) := by
  ext i j
  exact star_map h σ (M j i)

def twistU (h : FieldSize K q) (σ : RingAut K) : U K n →* U K n where
  toFun g := ⟨σ.toRingHom.mapMatrix g.val,mem_unitaryGroup_iff'.mpr (by
    rw [←matrix_map_star h,←map_mul,mem_unitaryGroup_iff'.mp g.property,map_one])⟩
  map_one' := Subtype.ext (map_one σ.toRingHom.mapMatrix)
  map_mul' g k := Subtype.ext (map_mul σ.toRingHom.mapMatrix g.val k.val)

def twistS (h : FieldSize K q) (σ : RingAut K) (g : SU K n) : SU K n :=
  ⟨σ.toRingHom.mapMatrix g.val,(twistU h σ (incl g)).property,by
    change (σ.mapMatrix g.val).det=1
    rw [←σ.map_det,show g.val.det=1 from g.property.2,map_one]⟩

def fieldS (h : FieldSize K q) (σ : RingAut K) : MulAut (SU K n) where
  toFun := twistS h σ
  invFun := twistS h σ.symm
  left_inv _ := Subtype.ext (Matrix.ext fun _ _ => σ.symm_apply_apply _)
  right_inv _ := Subtype.ext (Matrix.ext fun _ _ => σ.apply_symm_apply _)
  map_mul' g k := Subtype.ext (map_mul σ.toRingHom.mapMatrix g.val k.val)

def twist (h : FieldSize K q) (n : ℕ) : RingAut K →* MulAut (PSU K n) where
  toFun σ := descend (fieldS h σ)
  map_one' := by
    apply MulEquiv.ext
    intro x
    obtain ⟨x,rfl⟩ := (show Function.Surjective (π K n) from QuotientGroup.mk'_surjective _) x
    rfl
  map_mul' σ τ := by
    apply MulEquiv.ext
    intro x
    obtain ⟨x,rfl⟩ := (show Function.Surjective (π K n) from QuotientGroup.mk'_surjective _) x
    rfl

theorem twist_unit (h : FieldSize K q) (σ : RingAut K) (g : U K n) :
    twist h n σ * unitAction K n g=unitAction K n (twistU h σ g)*twist h n σ := by
  apply MulEquiv.ext
  intro x
  obtain ⟨x,rfl⟩ := (show Function.Surjective (π K n) from QuotientGroup.mk'_surjective _) x
  apply congrArg (π K n)
  apply incl_inj
  change twistU h σ (incl (castConj g x))=incl (castConj (twistU h σ g) (twistS h σ x))
  rw [incl_cast,incl_cast,map_mul,map_mul,map_inv]
  rfl

#print axioms twist_unit

end
end HS.AlmostSimple.Hermitian
