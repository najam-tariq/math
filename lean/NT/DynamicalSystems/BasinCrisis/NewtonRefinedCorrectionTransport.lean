import NT.DynamicalSystems.BasinCrisis.NewtonWitnessedStageMovement
import NT.DynamicalSystems.BasinCrisis.NewtonActualMeshLinearComparison

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

/-- Restriction of the direction coordinates commutes with the
difference of two retained corrections. -/
theorem newtonDirectionRestrict_sub {T t : ℝ} (h : t ≤ T)
    (p q : NewtonDirections (NewtonAnalytic T)) :
    newtonDirectionRestrict h (p-q) =
      newtonDirectionRestrict h p-newtonDirectionRestrict h q := by
  rcases p with ⟨a,b,c,d,e⟩
  rcases q with ⟨f,g,j,k,l⟩
  simp only [newtonDirectionRestrict,Prod.mk_sub_mk,map_sub]

/-- The physical variation of a literal correction, including both
parameters, is the one stored in the old log operator. -/
theorem NewtonOldState.logInputs_phys_eq {R S T H α : ℝ}
    {I : NewtonAdmissiblePath R} {h : S < R} (X : NewtonOldState I h α)
    (ht : T ≤ S) (hh : H ≤ S) (p : NewtonDirections (NewtonAnalytic T)) :
    (X.logInputs ht hh).phys p = (X.correctionVector ht p,p.2.2.2.1,p.2.2.2.2) := rfl

/-- Restricting the physical correction is the same as restricting
its direction coordinates before applying the original frame. -/
theorem NewtonOldState.correctionVector_restrict {R S T t α : ℝ}
    {I : NewtonAdmissiblePath R} {h : S < R} (X : NewtonOldState I h α)
    (ht : T ≤ S) (hr : t ≤ T) (p : NewtonDirections (NewtonAnalytic T)) :
    X.correctionVector (hr.trans ht) (newtonDirectionRestrict hr p) =
      newtonAnalyticVectorRestrict hr (X.correctionVector ht p) := by
  have he := (X.logInputs ht ht).embed_restrict hr (le_refl T) p
  rw [X.logInputs_restrict ht ht hr (le_refl T)] at he
  exact he

/-- The two components of the observation may be restricted using
different original widths. Differentiating the refined displacement
on the common smaller strip gives the same observed tangent. -/
theorem newtonCorrectionObservation_restrict {T U t u : ℝ}
    (hUT : U < T) (ht : t ≤ T) (hu : u ≤ U) (hut : u < t)
    (c : NewtonAnalyticVector T) (η : NewtonAnalytic U) (m v : ℂ) :
    newtonActiveRestrict hu (newtonCorrectionObservation hUT c η m v) =
      newtonCorrectionObservation hut (newtonAnalyticVectorRestrict ht c) (newtonRestrict hu η) m v := by
  have hd (f : NewtonAnalytic T) := newtonAnalyticDerivative_cross_restrict ht hu hUT hut f
  have hv : newtonVectorLinearMap (newtonAnalyticDerivative hut) (newtonAnalyticVectorRestrict ht c) =
      newtonAnalyticVectorRestrict hu (newtonVectorLinearMap (newtonAnalyticDerivative hUT) c) :=
    Prod.ext (hd c.1) (Prod.ext (hd c.2.1) (hd c.2.2))
  refine Prod.ext (BoundedContinuousFunction.ext (fun _ => rfl)) (Prod.ext ?_ rfl)
  change _ = newtonVectorBounded (newtonVectorLinearMap (newtonAnalyticDerivative hut) (newtonAnalyticVectorRestrict ht c))
  rw [hv]
  exact BoundedContinuousFunction.ext (fun _ => rfl)

set_option maxHeartbeats 1000000 in
/-- Observe an actual saved step from a refined direction strip and
a refined scale strip before making the last restriction to the next
active strip. This preserves the exact movement, including both
physical parameter increments. -/
theorem NewtonLiteralStepWitness.observed_refined_movement
    {A : NewtonDeckAmbient} {s w α L E E' δ ε ρ K t u : ℝ} {hw : 0 < w} {i : ℕ}
    {X : NewtonLiteralStage A s w α L E hw i} {Y : NewtonLiteralStage A s w α L E' hw (i+1)}
    (N : NewtonLiteralStepWitness X Y δ ε ρ K)
    (ht : t ≤ newtonFiveWork s w i 2) (hu : u ≤ newtonFiveWork s w i 4)
    (hut : u < t) (hv : newtonFiveWork s w (i+1) 0 ≤ u) :
    Y.view-newtonActiveRestrict (newtonWorkAtStep_restart_le hw i) X.view =
      newtonActiveRestrict hv (newtonCorrectionObservation hut
        (X.old.correctionVector (ht.trans N.directionWidth) (newtonDirectionRestrict ht N.p))
        (newtonRestrict hu N.η) N.p.2.2.2.1 N.p.2.2.2.2) := by
  let c := X.old.correctionVector N.directionWidth N.p
  let obs := newtonCorrectionObservation N.residualWidth c N.η N.p.2.2.2.1 N.p.2.2.2.2
  have hR := N.observed_movement
  have hc := X.old.correctionVector_restrict N.directionWidth ht N.p
  have h₁ := newtonActiveRestrict_comp hu hv obs
  have h₂ := newtonCorrectionObservation_restrict N.residualWidth ht hu hut c N.η N.p.2.2.2.1 N.p.2.2.2.2
  have h₃ := congrArg (newtonActiveRestrict hv) h₂
  have h₄ := hR.trans (h₁.symm.trans h₃)
  dsimp only [c] at h₄
  rw [← hc] at h₄
  exact h₄

#print axioms newtonDirectionRestrict_sub
#print axioms NewtonOldState.correctionVector_restrict
#print axioms newtonCorrectionObservation_restrict
#print axioms NewtonLiteralStepWitness.observed_refined_movement

end
end CoupledNewtonData
end BasinCrisis
