import NT.GeometryAndTopology.LengthContinuation.ModularCover
import NT.GeometryAndTopology.LengthContinuation.FaithfulStart

namespace FGLength

open Matrix Complex ModularGroup
open scoped MatrixGroups UpperHalfPlane

noncomputable section

def realify : SLZ →* SLR := Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)

theorem realify_A : realify integralA=realA := by
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [realify,integralA,realA]

theorem realify_B : realify integralB=realB := by
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [realify,integralB,realB]

theorem realify_act (g : SLZ) (z : ℍ) : realify g • z = g • z := by
  apply UpperHalfPlane.coe_injective
  rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [realify]

theorem negIntegral_trivial : realAction (realify negIntegral)=1 := by
  apply Equiv.ext
  intro z
  change realify negIntegral • z = z
  rw [realify_act]
  apply UpperHalfPlane.coe_injective
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [negIntegral]

theorem integral_group_in_action_image (g : SLZ) (hg : g∈integralGroup) :
    ∃ w : FreeGroup Bool, realAction (realify g)=realAction (realLift w) := by
  let J := (MonoidHom.range (realAction.comp realLift)).comap (realAction.comp realify)
  have hLe : integralGroup ≤ J := by
    apply (Subgroup.closure_le _).mpr
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl
    · refine ⟨FreeGroup.of false,?_⟩
      simp [realLift,realGenerators,realify_A]
    · refine ⟨FreeGroup.of true,?_⟩
      simp [realLift,realGenerators,realify_B]
    · refine ⟨1,?_⟩
      simp [negIntegral_trivial]
  obtain ⟨w,hw⟩ := hLe hg
  exact ⟨w,hw.symm⟩

/-- Six modular tiles cover the real starting action. This refers to the
same free group and generators that are conjugated to the chart start. -/
theorem real_start_six_tiles (z : ℍ) :
    ∃ (i : Fin 6) (w : FreeGroup Bool) (y : ℍ),
      y ∈ ModularGroup.fd ∧ z=realLift w • (T^i.val • y) := by
  obtain ⟨i,g,hg,y,hy,he⟩ := six_domain_cover z
  obtain ⟨w,hw⟩ := integral_group_in_action_image g hg
  have hb : realify g • (T^i.val • y) = realLift w • (T^i.val • y) := by
    have hh := congrArg (fun f : Equiv.Perm ℍ=>f (T^i.val • y)) hw
    exact hh
  refine ⟨i,w,y,hy,?_⟩
  rw [he,←realify_act g]
  exact hb

#print axioms real_start_six_tiles

end
end FGLength
