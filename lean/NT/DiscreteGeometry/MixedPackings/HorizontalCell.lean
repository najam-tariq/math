import NT.DiscreteGeometry.MixedPackings.Euclidean
import Mathlib.Algebra.Module.ZLattice.Basic

open Set Real MeasureTheory MeasureTheory.Measure Module
open scoped ENNReal

namespace TSStack
noncomputable section

/-- The real linear extension of the checked integer FCC basis. -/
def basisReal : R3 ≃ₗ[ℝ] R3 where
  toFun x := ![x 0+x 1,x 0+x 2,x 1+x 2]
  invFun y := ![(y 0+y 1-y 2)/2,(y 0+y 2-y 1)/2,(y 1+y 2-y 0)/2]
  left_inv x := by
    funext i
    fin_cases i
    · change ((x 0+x 1)+(x 0+x 2)-(x 1+x 2))/2=x 0; ring
    · change ((x 0+x 1)+(x 1+x 2)-(x 0+x 2))/2=x 1; ring
    · change ((x 0+x 2)+(x 1+x 2)-(x 0+x 1))/2=x 2; ring
  right_inv y := by
    funext i
    fin_cases i
    · change (y 0+y 1-y 2)/2+(y 0+y 2-y 1)/2=y 0; ring
    · change (y 0+y 1-y 2)/2+(y 1+y 2-y 0)/2=y 1; ring
    · change (y 0+y 2-y 1)/2+(y 1+y 2-y 0)/2=y 2; ring
  map_add' x y := by
    funext i
    fin_cases i
    · change x 0+y 0+(x 1+y 1)=(x 0+x 1)+(y 0+y 1); ring
    · change x 0+y 0+(x 2+y 2)=(x 0+x 2)+(y 0+y 2); ring
    · change x 1+y 1+(x 2+y 2)=(x 1+x 2)+(y 1+y 2); ring
  map_smul' r x := by
    funext i
    fin_cases i
    · change r*x 0+r*x 1=r*(x 0+x 1); ring
    · change r*x 0+r*x 2=r*(x 0+x 2); ring
    · change r*x 1+r*x 2=r*(x 1+x 2); ring

theorem basisReal_cast (z : Z3) : basisReal (asReal z)=asReal (basisVector z) := by
  funext i
  fin_cases i
  · change (z 0:ℝ)+z 1 = ((z 0+z 1:ℤ):ℝ); norm_cast
  · change (z 0:ℝ)+z 2 = ((z 0+z 2:ℤ):ℝ); norm_cast
  · change (z 1:ℝ)+z 2 = ((z 1+z 2:ℤ):ℝ); norm_cast

def fccBasis : Basis (Fin 3) ℝ R3 :=
  (Pi.basisFun ℝ (Fin 3)).map basisReal

abbrev fccSpan : Submodule ℤ R3 := Submodule.span ℤ (Set.range fccBasis)

def horizontalCell : Set R3 := ZSpan.fundamentalDomain fccBasis

theorem horizontalCell_measurable : MeasurableSet horizontalCell :=
  ZSpan.fundamentalDomain_measurableSet fccBasis

theorem horizontalCell_isFundamentalDomain :
    IsAddFundamentalDomain fccSpan horizontalCell (volume : Measure R3) :=
  ZSpan.isAddFundamentalDomain fccBasis volume

theorem fccBasis_repr (x : R3) (i : Fin 3) :
    fccBasis.repr x i = basisReal.symm x i := by
  simp [fccBasis, Basis.map_repr]

theorem fccSpan_iff (x : R3) : x∈fccSpan ↔ ∃ z : {v : Z3 // D3 v}, asReal z.1=x := by
  constructor
  · intro h
    have he : ∀ i, ∃ z : ℤ, (z:ℝ)=fccBasis.repr x i := by
      intro i
      obtain ⟨z,hz⟩ := (fccBasis.mem_span_iff_repr_mem ℤ x).mp h i
      exact ⟨z,by simpa using hz⟩
    choose z hz using he
    have hb : asReal z=basisReal.symm x := by funext i; rw [← fccBasis_repr]; exact hz i
    exact ⟨⟨basisVector z,(D3_basis _).mpr ⟨z,rfl⟩⟩,by
      rw [← basisReal_cast,hb,LinearEquiv.apply_symm_apply]⟩
  · rintro ⟨⟨v,hv⟩,rfl⟩
    obtain ⟨z,rfl⟩ := (D3_basis v).mp hv
    apply (fccBasis.mem_span_iff_repr_mem ℤ _).mpr
    intro i
    refine ⟨z i,?_⟩
    rw [fccBasis_repr,← basisReal_cast,LinearEquiv.symm_apply_apply]
    simp [asReal]

theorem asReal_injective : Function.Injective asReal := by
  intro x y he
  funext i
  have h := congrFun he i
  change (x i:ℝ)=(y i:ℝ) at h
  exact_mod_cast h

def fccIndex : {v : Z3 // D3 v} ≃ fccSpan :=
  Equiv.ofBijective (fun z => ⟨asReal z.1,(fccSpan_iff _).mpr ⟨z,rfl⟩⟩)
    ⟨fun _ _ h => Subtype.ext (asReal_injective (congrArg Subtype.val h)),
      fun x => by
        obtain ⟨z,h⟩ := (fccSpan_iff x.1).mp x.2
        exact ⟨z,Subtype.ext h⟩⟩

theorem fccIndex_value (z : {v : Z3 // D3 v}) : (fccIndex z).1=asReal z.1 := rfl

theorem fccBasis_det : (Matrix.of fccBasis).det = -2 := by
  have he : Matrix.of fccBasis = !![(1:ℝ),1,0;1,0,1;0,1,1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [fccBasis,basisReal,Basis.map_apply,Pi.basisFun_apply,Pi.single_apply] <;> decide
  rw [he,Matrix.det_fin_three]
  change (1:ℝ)*0*1-1*1*1-1*1*1+1*1*0+0*1*1-0*0*0 = -2
  norm_num

/-- A genuine fundamental cell of the checked FCC lattice has
three-dimensional volume 2. Uniform translation is restriction of
Lebesgue measure to this cell, divided by two. -/
theorem horizontalCell_volume : volume horizontalCell = 2 := by
  rw [horizontalCell,ZSpan.volume_fundamentalDomain,fccBasis_det]
  norm_num

def horizontalLaw : Measure R3 := (1/2:ℝ≥0∞) • volume.restrict horizontalCell

instance : IsProbabilityMeasure horizontalLaw where
  measure_univ := by
    rw [horizontalLaw,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ,horizontalCell_volume]
    rw [one_div,ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

#print axioms fccSpan_iff
#print axioms horizontalCell_volume

end
end TSStack
