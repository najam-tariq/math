module

public import Witness.PolarCoordinates

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Polar
noncomputable section


open Matrix
variable {K L : Type} [Field K] [Field L] {d : ℕ}

def symMap (σ : K ≃+* L) (x : Sym K d) : Sym L d := by
  let f := σ.toRingHom.mapMatrix (m:=Fin d ⊕ Fin d)
  have hj : f (J (Fin d) K)=J (Fin d) L := by
    ext i j
    change σ (J (Fin d) K i j)=_
    cases i <;> cases j <;> simp [J,Matrix.one_apply,apply_ite σ]
  refine ⟨f x.val,SymplecticGroup.mem_iff'.mpr ?_⟩
  have h := congrArg f (SymplecticGroup.mem_iff'.mp x.property)
  rw [map_mul,map_mul,hj] at h
  exact h

def symEquiv (d : ℕ) (σ : K ≃+* L) : Sym K d ≃* Sym L d where
  toFun := symMap σ
  invFun := symMap σ.symm
  left_inv g := by
    apply Subtype.ext
    ext i j
    exact σ.symm_apply_apply _
  right_inv g := by
    apply Subtype.ext
    ext i j
    exact σ.apply_symm_apply _
  map_mul' a b := Subtype.ext (map_mul σ.toRingHom.mapMatrix a.val b.val)

def projectiveChange (d : ℕ) (σ : K ≃+* L) : Projective K d ≃* Projective L d := by
  let e := symEquiv d σ
  apply QuotientGroup.congr _ _ e
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (Subgroup.centerCongr e ⟨y,hy⟩).property
  · intro h
    exact ⟨e.symm x,(Subgroup.centerCongr e.symm ⟨x,h⟩).property,e.apply_symm_apply _⟩

#print axioms projectiveChange

end
end HS.AlmostSimple.Polar
