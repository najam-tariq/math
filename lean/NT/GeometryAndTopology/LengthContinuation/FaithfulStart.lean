import NT.GeometryAndTopology.LengthContinuation.RealConjugacy

namespace FGLength

open Matrix Complex
open scoped MatrixGroups UpperHalfPlane

noncomputable section

theorem complex_center_acts_trivially (g : SLR)
    (h : complexify g ∈ Subgroup.center SLC) :
    realAction g = 1 := by
  have he := Matrix.SpecialLinearGroup.scalar_eq_self_of_mem_center h (0 : Fin 2)
  have hu (i j : Fin 2) := congrFun (congrFun he i) j
  have h₀₁ : g.val 0 1=0 := by
    have hh := hu 0 1
    simp [complexify,Matrix.scalar,Matrix.diagonal_apply] at hh
    exact_mod_cast hh.symm
  have h₁₀ : g.val 1 0=0 := by
    have hh := hu 1 0
    simp [complexify,Matrix.scalar,Matrix.diagonal_apply] at hh
    exact_mod_cast hh.symm
  have h₁₁ : g.val 1 1=g.val 0 0 := by
    have hh := hu 1 1
    simp [complexify,Matrix.scalar] at hh
    exact_mod_cast hh.symm
  have hc : (g.val 0 0:ℂ) ≠ 0 := by
    have hd := g.property
    rw [Matrix.det_fin_two,h₀₁,h₁₀,h₁₁] at hd
    exact_mod_cast (show g.val 0 0≠0 from by intro hz; rw [hz] at hd; norm_num at hd)
  apply Equiv.ext
  intro z
  change g • z=z
  apply UpperHalfPlane.coe_injective
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [h₀₁,h₁₀,h₁₁,hc]

def realLift : FreeGroup Bool →* SLR := FreeGroup.lift realGenerators

def realProjLift : FreeGroup Bool →* PLC := (project.comp complexify).comp realLift

theorem realProjLift_injective : Function.Injective realProjLift := by
  apply (injective_iff_map_eq_one realProjLift).mpr
  intro w h
  have hc : complexify (realLift w)∈Subgroup.center SLC :=
    (QuotientGroup.eq_one_iff _).mp h
  have ha := complex_center_acts_trivially _ hc
  have hh : realAction.comp realLift=FreeGroup.lift (fun i=>realAction (realGenerators i)) := by
    apply FreeGroup.ext_hom
    intro i
    simp [realLift]
  change (realAction.comp realLift) w=1 at ha
  rw [hh] at ha
  exact real_action_faithful (ha.trans (map_one _).symm)

theorem conjugateGenerators (i : Bool) :
    project (complexify (realGenerators i)) =
      (MulAut.conj (project conjugator)) (if i then project explicitB else project explicitA) := by
  have hgA : project (complexify realA) * project conjugator =
      project conjugator * project explicitA := by
    simpa only [map_mul] using congrArg project conj_realA
  have hgB : project (complexify realB) * project conjugator =
      project conjugator * project explicitB := by
    simpa only [map_mul] using congrArg project conj_realB
  cases i
  · simpa [realGenerators,MulAut.conj_apply,mul_assoc] using
      congrArg (fun x : PLC=>x*(project conjugator)⁻¹) hgA
  · simpa [realGenerators,MulAut.conj_apply,mul_assoc] using
      congrArg (fun x : PLC=>x*(project conjugator)⁻¹) hgB

theorem explicit_base_faithful : Function.Injective (representation explicitA explicitB) := by
  have h : realProjLift =
      ((MulAut.conj (project conjugator)).toMonoidHom).comp (representation explicitA explicitB) := by
    apply FreeGroup.ext_hom
    intro i
    simpa [realProjLift,realLift,representation] using conjugateGenerators i
  intro x y hx
  apply realProjLift_injective
  rw [h,MonoidHom.comp_apply,MonoidHom.comp_apply,hx]

theorem start_to_end_faithfulness :
    Function.Injective (representation explicitA (Bpath startTime)) ∧
      ¬ Function.Injective (representation explicitA (Bpath endTime)) :=
  ⟨Bpath_start.symm ▸ explicit_base_faithful,Bpath_end_nonfaithful⟩

#print axioms explicit_base_faithful
#print axioms start_to_end_faithfulness

end
end FGLength
