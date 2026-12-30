import NT.DynamicalSystems.BasinCrisis.NewtonRotationInverseBounds
import NT.DynamicalSystems.BasinCrisis.NewtonCohomologyUniqueness
import NT.DynamicalSystems.BasinCrisis.NewtonCohomologyLoss

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

/-- The scalar Cauchy loss bounds the restriction of any actual
mean-zero cohomology solution, by the uniqueness of the normalized
solution constructed on the smaller strip. -/
theorem newton_cohomology_solution_restricted_bound {R s γ τ α : ℝ}
    (hs : 0 < s) (h : s < R) (hgap : R-s ≤ 1) (hγ : 0 < γ) (hα : α ∈ diophantineAngles γ τ)
    {n : ℕ} (hn : τ ≤ n) {u f : NewtonAnalytic R}
    (hm : newtonMean (hs.trans h) u = 0) (he : newtonCohomology R α u = f) :
    ‖(newtonRestrict h.le u).val‖ ≤ newtonGapCost R s n γ*‖f.val‖ := by
  have hf : newtonMean (hs.trans h) f = 0 := by
    rw [← he]
    exact stripMean_cohomology (α:=α) (hs.trans h) u.property.2
  obtain ⟨v,hvm,hve,hvb⟩ := newton_cohomology_of_budget hs h hgap hγ hα hn le_rfl f hf
  have hEq : v = newtonRestrict h.le u := newton_normalized_response_restrict hs h.le hγ hα
    (by rw [he]; exact hve) (hvm.trans hm.symm)
  rwa [hEq] at hvb

/-- Resolvent comparison of two actual normalized cohomological
solutions. The old solution is translated on an intermediate strip;
the inverse at the new angle then costs its own inner gap. -/
theorem newton_cohomology_rotation_variation {R t s α β γ τ : ℝ}
    (hs : 0 < s) (hst : s < t) (htR : t < R) (hgap : t-s ≤ 1)
    (hγ : 0 < γ) (hα : α ∈ diophantineAngles γ τ) {n : ℕ} (hn : τ ≤ n)
    {u v f g : NewtonAnalytic R}
    (hmu : newtonMean (hs.trans (hst.trans htR)) u = 0)
    (hmv : newtonMean (hs.trans (hst.trans htR)) v = 0)
    (hu : newtonCohomology R α u = f) (hv : newtonCohomology R β v = g) :
    ‖(newtonRestrict (hst.trans htR).le (u-v)).val‖ ≤ newtonGapCost t s n γ*
      (‖(f-g).val‖+(‖v.val‖/((R-t)/2))*|α-β|) := by
  let r := newtonRestrict htR.le
  let q := newtonRestrict hst.le
  let A := newtonShiftAlg R α
  let B := newtonShiftAlg R β
  let res := r (f-g)+r (A v-B v)
  have hEq : newtonCohomology t α (r (u-v)) = res := by
    change u-A u = f at hu
    change v-B v = g at hv
    change r (u-v)-r (A (u-v)) = r (f-g)+r (A v-B v)
    rw [map_sub A]
    simp only [map_sub r,← hu,← hv]
    ring
  have hm : newtonMean (hs.trans hst) (r (u-v)) = 0 := by
    rw [newtonRestrict_mean htR.le (hs.trans hst) (hs.trans (hst.trans htR))]
    simp only [map_sub,hmu,hmv,sub_zero]
  have hsol := newton_cohomology_solution_restricted_bound hs hst hgap hγ hα hn hm hEq
  have hNorm : ‖res.val‖ ≤ ‖(f-g).val‖+(‖v.val‖/((R-t)/2))*|α-β| := by
    change ‖(r (f-g)).val+(r (A v-B v)).val‖ ≤ _
    exact (norm_add_le _ _).trans (add_le_add (newtonRestrict_val_norm_le htR.le _)
      (newton_restricted_shift_variation htR α β v))
  have hg : 0 ≤ newtonGapCost t s n γ := by
    unfold newtonGapCost newtonCohomologyLossConstant
    have hδ := sub_pos.mpr hst
    positivity
  exact hsol.trans (mul_le_mul_of_nonneg_left hNorm hg)

#print axioms newton_cohomology_solution_restricted_bound
#print axioms newton_cohomology_rotation_variation

end
end CoupledNewtonData
end BasinCrisis
