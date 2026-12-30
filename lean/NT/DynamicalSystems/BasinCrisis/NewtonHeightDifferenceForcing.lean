import NT.DynamicalSystems.BasinCrisis.NewtonKernelRestriction
import NT.DynamicalSystems.BasinCrisis.NewtonRotationInverseBounds

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

set_option synthInstance.maxHeartbeats 140000

/-- The upper-width part of the fourth-row forcing for the
difference of two actual corrections. -/
def newtonHeightDifferenceSource {s H : ℝ}
    (J L : NewtonDirections (NewtonAnalytic s) →ₗ[ℂ] NewtonAnalytic H)
    (g f : NewtonAnalytic H) (q : NewtonDirections (NewtonAnalytic s)) : NewtonAnalytic H :=
  g-f-(J q-L q)

/-- The scale solution at the older angle contributes a translation
difference on its own width, in addition to the upper-width data. -/
def newtonHeightDifferenceAt {s H U : ℝ} (α β : ℝ)
    (J L : NewtonDirections (NewtonAnalytic s) →ₗ[ℂ] NewtonAnalytic H)
    (g f : NewtonAnalytic H) (q : NewtonDirections (NewtonAnalytic s)) (ζ : NewtonAnalytic U) (hUH : U ≤ H) :
    NewtonAnalytic U :=
  newtonRestrict hUH (newtonHeightDifferenceSource J L g f q)+
    (newtonShiftAlg U α ζ-newtonShiftAlg U β ζ)

/-- Subtract the actual solved fourth rows. The old scale
cohomology term causes the indicated translation difference,
which is independent of the ambient log-column mismatch. -/
theorem newton_actual_height_difference_eq {s H U α β : ℝ}
    (J L : NewtonDirections (NewtonAnalytic s) →ₗ[ℂ] NewtonAnalytic H)
    (g f : NewtonAnalytic H) (p q : NewtonDirections (NewtonAnalytic s)) (η ζ : NewtonAnalytic U)
    (hUH : U ≤ H)
    (hp : newtonCohomology U α η+newtonRestrict hUH (J p) = newtonRestrict hUH g)
    (hq : newtonCohomology U β ζ+newtonRestrict hUH (L q) = newtonRestrict hUH f) :
    newtonCohomology U α (η-ζ)+newtonRestrict hUH (J (p-q)) =
      newtonHeightDifferenceAt α β J L g f q ζ hUH := by
  let r := newtonRestrict hUH
  have he :
      newtonCohomology U α ζ-newtonCohomology U β ζ =
        -(newtonShiftAlg U α ζ-newtonShiftAlg U β ζ) := by
    change ζ-newtonShiftAlg U α ζ-(ζ-newtonShiftAlg U β ζ) = _
    abel
  rw [map_sub,map_sub,map_sub]
  unfold newtonHeightDifferenceAt newtonHeightDifferenceSource
  simp only [map_sub]
  calc
    _ = (newtonCohomology U α η+r (J p))-(newtonCohomology U β ζ+r (L q))-
        ((newtonCohomology U α ζ-newtonCohomology U β ζ)+(r (J q)-r (L q))) := by abel
    _ = _ := by
      rw [he]
      change newtonCohomology U α η+r (J p)-(newtonCohomology U β ζ+r (L q))-
        (-(newtonShiftAlg U α ζ-newtonShiftAlg U β ζ)+(r (J q)-r (L q))) = _
      rw [hp,hq]
      abel

theorem newton_actual_height_difference_mean {s H U α β : ℝ}
    (J L : NewtonDirections (NewtonAnalytic s) →ₗ[ℂ] NewtonAnalytic H)
    (g f : NewtonAnalytic H) (q : NewtonDirections (NewtonAnalytic s))
    (ζ : NewtonAnalytic U) (hUH : U ≤ H) (hU : 0 < U) :
    newtonMean hU (newtonHeightDifferenceAt α β J L g f q ζ hUH) =
      newtonMean (hU.trans_le hUH) (newtonHeightDifferenceSource J L g f q) := by
  have hα : newtonMean hU (newtonShiftAlg U α ζ) = newtonMean hU ζ := by
    have he : newtonMean hU (ζ-newtonShiftAlg U α ζ) = 0 := stripMean_cohomology (α:=α) hU ζ.property.2
    rw [map_sub] at he
    exact (sub_eq_zero.mp he).symm
  have hβ : newtonMean hU (newtonShiftAlg U β ζ) = newtonMean hU ζ := by
    have he : newtonMean hU (ζ-newtonShiftAlg U β ζ) = 0 := stripMean_cohomology (α:=β) hU ζ.property.2
    rw [map_sub] at he
    exact (sub_eq_zero.mp he).symm
  simp only [newtonHeightDifferenceAt,map_add,map_sub,hα,hβ,sub_self,add_zero]
  exact newtonRestrict_mean hUH hU (hU.trans_le hUH) _

/-- The exact mixed fourth-row forcing costs a Cauchy gap only for
the translation of the older scale solution. -/
theorem newton_actual_height_difference_bound {s H U t α β A B P : ℝ}
    (J L : NewtonDirections (NewtonAnalytic s) →ₗ[ℂ] NewtonAnalytic H)
    (g f : NewtonAnalytic H) (q : NewtonDirections (NewtonAnalytic s))
    (ζ : NewtonAnalytic U) (hUH : U ≤ H) (h : t < U)
    (hA : ‖(g-f).val‖ ≤ A) (hB : ‖(J q-L q).val‖ ≤ B) (hP : ‖ζ.val‖ ≤ P) :
    ‖(newtonRestrict h.le (newtonHeightDifferenceAt α β J L g f q ζ hUH)).val‖ ≤
      A+B+(P/((U-t)/2))*|α-β| := by
  unfold newtonHeightDifferenceAt
  rw [map_add]
  have hu : ‖(newtonHeightDifferenceSource J L g f q).val‖ ≤ A+B :=
    (norm_sub_le _ _).trans (add_le_add hA hB)
  have hr := (newtonRestrict_val_norm_le h.le _).trans
    ((newtonRestrict_val_norm_le hUH _).trans hu)
  have hS := (newton_restricted_shift_variation h α β ζ).trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hP (half_pos (sub_pos.mpr h)).le) (abs_nonneg _))
  exact (norm_add_le _ _).trans (add_le_add hr hS)

#print axioms newton_actual_height_difference_eq
#print axioms newton_actual_height_difference_mean
#print axioms newton_actual_height_difference_bound

end
end CoupledNewtonData
end BasinCrisis
