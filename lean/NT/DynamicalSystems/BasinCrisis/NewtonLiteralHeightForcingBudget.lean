import NT.DynamicalSystems.BasinCrisis.NewtonLiteralAmbientLogMismatch
import NT.DynamicalSystems.BasinCrisis.NewtonRefinedHeightBudget

namespace BasinCrisis
namespace CoupledNewtonData

open Set Metric

noncomputable section

/-- The actual mixed forcing needs the ambient log comparison only on
its final working strip. In contrast, the old log-scale translate
still uses its wider input before applying the Cauchy estimate. -/
theorem newton_local_height_difference_bound {T H U u α β E B P : ℝ}
    (J L : NewtonDirections (NewtonAnalytic T) →ₗ[ℂ] NewtonAnalytic H)
    (g f : NewtonAnalytic H) (p : NewtonDirections (NewtonAnalytic T))
    (ζ : NewtonAnalytic U) (hUH : U ≤ H) (hu : u < U)
    (hData : ‖(g-f).val‖ ≤ E)
    (hLog : ‖(newtonRestrict (hu.le.trans hUH) (J p-L p)).val‖ ≤ B)
    (hScale : ‖ζ.val‖ ≤ P) :
    ‖(newtonRestrict hu.le (newtonHeightDifferenceAt α β J L g f p ζ hUH)).val‖ ≤
      E+B+P/((U-u)/2)*|α-β| := by
  unfold newtonHeightDifferenceAt newtonHeightDifferenceSource
  rw [map_add,newtonRestrict_comp_apply,map_sub]
  have hR := (norm_sub_le
    (newtonRestrict (hu.le.trans hUH) (g-f)).val
    (newtonRestrict (hu.le.trans hUH) (J p-L p)).val).trans
    (add_le_add ((newtonRestrict_val_norm_le _ _).trans hData) hLog)
  have hS := (newton_restricted_shift_variation hu α β ζ).trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hScale (half_pos (sub_pos.mpr hu)).le) (abs_nonneg _))
  exact (norm_add_le _ _).trans (add_le_add hR hS)

#print axioms newton_local_height_difference_bound

end
end CoupledNewtonData
end BasinCrisis
