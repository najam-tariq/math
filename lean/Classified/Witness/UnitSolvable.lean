module

public import Witness.UnitOuter
public import Witness.FieldDerived

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Matrix
variable {n q p : ℕ} {v u x y w : Vec K n}

open scoped commutatorElement

theorem unit_inner (g : SU K n) :
    MulAut.conj (π K n g)=unitAction K n (incl g) := by
  apply MulEquiv.ext
  intro x
  obtain ⟨x,rfl⟩ := (show Function.Surjective (π K n) from QuotientGroup.mk'_surjective _) x
  rw [MulAut.conj_apply,←map_inv,←map_mul,←map_mul]
  apply congrArg (π K n)
  apply incl_inj
  change incl (g*x*g⁻¹)=incl (castConj (incl g) x)
  rw [incl_cast,map_mul,map_mul,map_inv]

theorem derived_inner [Finite K] [IsSimpleGroup (PSU K n)] (h : FieldSize K q) (hn : 3≤n) :
    Subgroup.derivedSeries (MulAut (PSU K n)) 2 ≤ innerAut (PSU K n) := by
  letI := unit_normal h hn
  have h1 : Subgroup.derivedSeries (MulAut (PSU K n)) 1 ≤ (unitAction K n).range := by
    rw [Subgroup.derivedSeries_succ,Subgroup.derivedSeries_zero]
    apply Subgroup.commutator_le.mpr
    intro x _ y _
    let ρ := QuotientGroup.mk' (unitAction K n).range
    obtain ⟨σ,hσ⟩ := twist_surj h hn (ρ x)
    obtain ⟨τ,hτ⟩ := twist_surj h hn (ρ y)
    apply (QuotientGroup.eq_one_iff _).mp
    change ρ ⁅x,y⁆=1
    rw [map_commutatorElement,←hσ,←hτ,←map_commutatorElement,
      commutatorElement_eq_one_iff_mul_comm.mpr (show σ*τ=τ*σ from FieldGeometry.ring_comm σ τ),map_one]
  rw [Subgroup.derivedSeries_succ]
  apply Subgroup.commutator_le.mpr
  intro x hx y hy
  obtain ⟨g,rfl⟩ := h1 hx
  obtain ⟨k,rfl⟩ := h1 hy
  have hd : (⁅g,k⁆.val).det=1 := by
    rw [commutatorElement_def,UnitaryGroup.mul_val,UnitaryGroup.mul_val,UnitaryGroup.mul_val,
      det_mul,det_mul,det_mul,mul_right_comm g.val.det k.val.det,←det_mul,←UnitaryGroup.mul_val,mul_inv_cancel,
      UnitaryGroup.one_val,det_one,one_mul,←det_mul,←UnitaryGroup.mul_val,mul_inv_cancel,
      UnitaryGroup.one_val,det_one]
  let z : SU K n := ⟨⁅g,k⁆.val,⁅g,k⁆.property,hd⟩
  exact ⟨π K n z,by rw [unit_inner,←map_commutatorElement]; rfl⟩

theorem outer_solvable [Finite K] [IsSimpleGroup (PSU K n)] (h : FieldSize K q)
    (hn : 3≤n) : Group.IsSolvable (OuterAut (PSU K n)) := by
  refine ⟨2,?_⟩
  have hs := map_derivedSeries_eq (QuotientGroup.mk'_surjective (innerAut (PSU K n))) 2
  refine hs.symm.trans ?_
  apply bot_unique
  rintro _ ⟨a,ha,rfl⟩
  exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff a).mpr (derived_inner h hn ha))

#print axioms outer_solvable

end
end HS.AlmostSimple.Hermitian
