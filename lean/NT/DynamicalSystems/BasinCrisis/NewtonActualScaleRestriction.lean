import NT.DynamicalSystems.BasinCrisis.NewtonScaleRowsRealized
import NT.DynamicalSystems.BasinCrisis.NewtonOldStateSampling

namespace BasinCrisis

noncomputable section

theorem newtonDirectionRestrict_id {s : ℝ} (p : NewtonDirections (NewtonAnalytic s)) :
    CoupledNewtonData.newtonDirectionRestrict (le_refl s) p = p := by
  rcases p with ⟨x,y,t,m,v⟩
  have e (f : NewtonAnalytic s) : newtonRestrict (le_refl s) f = f := by
    apply Subtype.ext
    ext z
    rfl
  simp only [CoupledNewtonData.newtonDirectionRestrict,e]

theorem newtonSampleScaleDefect_restrict {R s α : ℝ} (h : s ≤ R)
    (F : NewtonSlowOperatorFrame R α) (u : NewtonAnalytic R) :
    newtonRestrict h (CoupledNewtonData.newtonSampleScaleDefect F u) =
      CoupledNewtonData.newtonSampleScaleDefect (F.restrict h) (newtonRestrict h u) := by
  apply Subtype.ext
  ext z
  change (CoupledNewtonData.newtonSampleScaleDefect F u).val (stripInclusion h z) =
    (CoupledNewtonData.newtonSampleScaleDefect (F.restrict h) (newtonRestrict h u)).val z
  rw [CoupledNewtonData.newtonSampleScaleDefect_eval,CoupledNewtonData.newtonSampleScaleDefect_eval]
  rfl

theorem NewtonAmbientLogInputs.response_restrict_height {T H U α : ℝ}
    (J : NewtonAmbientLogInputs T H α) (hHT : H < T) (hUH : U ≤ H)
    (p : NewtonDirections (NewtonAnalytic T)) :
    newtonRestrict hUH (J.response hHT p) =
      (J.restrict (le_refl T) hUH).response (lt_of_le_of_lt hUH hHT) p := by
  have e := J.response_restrict (le_refl T) hUH hHT (lt_of_le_of_lt hUH hHT) p
  rw [newtonDirectionRestrict_id] at e
  exact e.symm

namespace CoupledNewtonData

/-- Restrict the frozen log datum and its exact response together.
Only the height width shrinks; the solved physical direction is the
same one used on the intermediate strip. -/
theorem literal_scale_row_at_residual {T H U α : ℝ}
    (J : NewtonAmbientLogInputs T H α) (hHT : H < T) (hUH : U ≤ H)
    (p : NewtonDirections (NewtonAnalytic T)) (u : NewtonAnalytic H) (η : NewtonAnalytic U)
    (hrow : newtonCohomology U α η + newtonRestrict hUH (J.response hHT p) =
      newtonRestrict hUH (-newtonSampleScaleDefect J.F u)) :
    let J₀ := J.restrict (le_refl T) hUH
    let hUT := lt_of_le_of_lt hUH hHT
    let u₀ := newtonRestrict hUH u
    newtonCohomology U α η + J₀.response hUT p = -newtonSampleScaleDefect J₀.F u₀ := by
  have he := J.response_restrict_height hHT hUH p
  rw [he,map_neg,newtonSampleScaleDefect_restrict] at hrow
  exact hrow

#print axioms literal_scale_row_at_residual

end CoupledNewtonData

#print axioms newtonSampleScaleDefect_restrict
#print axioms NewtonAmbientLogInputs.response_restrict_height

end
end BasinCrisis
