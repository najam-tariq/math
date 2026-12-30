import NT.DynamicalSystems.BasinCrisis.CoupledNewtonBudget
import NT.DynamicalSystems.BasinCrisis.SlowProjectiveEstimates

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

/-- Compare two actual mean divisions. The common inner strip can be
used to measure both inputs because restriction preserves the mean. -/
theorem newtonMean_pivot_variation {R T s D : ℝ} (hs : 0 < s)
    (hR : s ≤ R) (hT : s ≤ T) (hD : 0 < D)
    (f a : NewtonAnalytic R) (g b : NewtonAnalytic T)
    (ha : D ≤ ‖newtonMean (hs.trans_le hR) a‖)
    (hb : D ≤ ‖newtonMean (hs.trans_le hT) b‖) :
    ‖newtonMean (hs.trans_le hR) f / newtonMean (hs.trans_le hR) a -
      newtonMean (hs.trans_le hT) g / newtonMean (hs.trans_le hT) b‖ ≤
    ‖(newtonRestrict hR f-newtonRestrict hT g).val‖/D +
      ‖(newtonRestrict hT g).val‖ *
        ‖(newtonRestrict hT b-newtonRestrict hR a).val‖/D^2 := by
  rw [← newtonRestrict_mean hR hs (hs.trans_le hR)] at ha
  rw [← newtonRestrict_mean hT hs (hs.trans_le hT)] at hb
  rw [← newtonRestrict_mean hR hs (hs.trans_le hR) f,
      ← newtonRestrict_mean hR hs (hs.trans_le hR) a,
      ← newtonRestrict_mean hT hs (hs.trans_le hT) g,
      ← newtonRestrict_mean hT hs (hs.trans_le hT) b]
  have hn := newtonMean_norm_le hs (newtonRestrict hR f-newtonRestrict hT g)
  have hd := newtonMean_norm_le hs (newtonRestrict hT b-newtonRestrict hR a)
  rw [map_sub] at hn hd
  exact (norm_quotient_variation hD ha hb).trans (add_le_add
    (div_le_div_of_nonneg_right hn hD.le)
    (div_le_div_of_nonneg_right (mul_le_mul (newtonMean_norm_le hs _) hd
      (norm_nonneg _) (norm_nonneg _)) (sq_nonneg _)))

/-- The same bound applies to the actual formula for eliminating the
height scalar, with each row evaluated on its own original strip. -/
theorem newtonHeight_pivot_variation {R T s D : ℝ} (hs : 0 < s)
    (hR : s ≤ R) (hT : s ≤ T) (hD : 0 < D)
    (gα uα vα : NewtonAnalytic R) (gβ uβ vβ : NewtonAnalytic T)
    (ha : D ≤ ‖newtonMean (hs.trans_le hR) vα‖)
    (hb : D ≤ ‖newtonMean (hs.trans_le hT) vβ‖) :
    ‖newtonMean (hs.trans_le hR) (gα-uα) / newtonMean (hs.trans_le hR) vα -
      newtonMean (hs.trans_le hT) (gβ-uβ) / newtonMean (hs.trans_le hT) vβ‖ ≤
    (‖(newtonRestrict hR gα-newtonRestrict hT gβ).val‖ +
      ‖(newtonRestrict hR uα-newtonRestrict hT uβ).val‖)/D +
      ‖(newtonRestrict hT (gβ-uβ)).val‖ *
        ‖(newtonRestrict hT vβ-newtonRestrict hR vα).val‖/D^2 := by
  apply (newtonMean_pivot_variation hs hR hT hD (gα-uα) vα (gβ-uβ) vβ ha hb).trans
  refine add_le_add ?_ le_rfl
  apply div_le_div_of_nonneg_right _ hD.le
  have he : newtonRestrict hR (gα-uα)-newtonRestrict hT (gβ-uβ) =
      (newtonRestrict hR gα-newtonRestrict hT gβ) -
        (newtonRestrict hR uα-newtonRestrict hT uβ) := by
    rw [map_sub,map_sub]
    abel
  rw [he]
  exact norm_sub_le _ _

#print axioms newtonMean_pivot_variation
#print axioms newtonHeight_pivot_variation

end
end CoupledNewtonData
end BasinCrisis
