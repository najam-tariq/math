import NT.DynamicalSystems.InformationDimension.SlidingFrequency

open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology BigOperators ENNReal

namespace FOY
noncomputable section

theorem prefix_mem_cylinder (n : ℕ) (x : Address) :
    x ∈ Strips.addressCylinder (prefixWord n x) := by
  change prefixWord (prefixWord n x).length x = prefixWord n x
  rw [prefixWord_length]

theorem prefix_eq_of_cylinder_at {n : ℕ} {w : List Bool} (hw : w ∈ wordsAtLength n)
    {x : Address} (hx : x ∈ Strips.addressCylinder w) : prefixWord n x = w := by
  have he : prefixWord w.length x=w := hx
  rwa [mem_wordsAtLength.mp hw] at he

theorem prefix_as_sum (n : ℕ) (f : List Bool → ℝ) (x : Address) :
    f (prefixWord n x) =
      ∑ w ∈ wordsAtLength n, (Strips.addressCylinder w).indicator (fun _ => f w) x := by
  classical
  have hs : prefixWord n x ∈ wordsAtLength n :=
    mem_wordsAtLength.mpr (prefixWord_length _ _)
  symm
  rw [Finset.sum_eq_single_of_mem (prefixWord n x) hs]
  · exact Set.indicator_of_mem (prefix_mem_cylinder n x) _
  · intro w hw hne
    exact Set.indicator_of_notMem (fun hx => hne (prefix_eq_of_cylinder_at hw hx).symm) _

theorem prefix_as_wordHit_sum (n j : ℕ) (f : List Bool → ℝ) (x : Address) :
    f (prefixWord n (tailAddress j x)) =
      ∑ w ∈ wordsAtLength n, wordHit w j x * f w := by
  rw [prefix_as_sum n f (tailAddress j x)]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  by_cases h : tailAddress j x ∈ Strips.addressCylinder w <;>
    simp [wordHit,Set.indicator_apply,h]

theorem prefixReadout_expectation (P : Params) (n : ℕ) (f : List Bool → ℝ) :
    (∫ x, f (prefixWord n x) ∂P.addressLaw) =
      ∑ w ∈ wordsAtLength n, P.addressLaw.real (Strips.addressCylinder w) * f w := by
  simp_rw [prefix_as_sum n f]
  rw [integral_finset_sum]
  · refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [integral_indicator (Strips.addressCylinder_measurable w),setIntegral_const,smul_eq_mul]
  · exact fun w _ =>
      (integrable_const (f w)).indicator (Strips.addressCylinder_measurable w)

theorem prefixReadout_time_average {P : Params} {x : Address}
    (hx : ∀ w : List Bool, Tendsto (finiteAverage (fun j => wordHit w j x)) atTop
      (𝓝 (P.addressLaw.real (Strips.addressCylinder w))))
    (n : ℕ) (f : List Bool → ℝ) :
    Tendsto (finiteAverage (fun j => f (prefixWord n (tailAddress j x)))) atTop
      (𝓝 (∫ a, f (prefixWord n a) ∂P.addressLaw)) := by
  have hsum := tendsto_finset_sum (wordsAtLength n)
    (fun w _ => (hx w).mul_const (f w))
  rw [← prefixReadout_expectation] at hsum
  apply hsum.congr
  intro m
  unfold finiteAverage
  simp only [prefix_as_wordHit_sum n _ f x]
  calc
    _ = (∑ w ∈ wordsAtLength n, ∑ j ∈ Finset.range m, wordHit w j x * f w)/(m:ℝ) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro w _
      rw [← Finset.sum_mul]
      ring
    _ = _ := by rw [Finset.sum_comm]

namespace Params

variable (P : Params)

theorem addressCylinder_mass_width (w : List Bool) :
    P.addressLaw.real (Strips.addressCylinder w) = P.phaseWordWidth w := by
  rw [measureReal_def,← P.phaseCylinder_mass_matches_addressLaw,P.phaseCylinder_mass,
    ENNReal.toReal_ofReal (P.phaseWordWidth_pos w).le]

theorem cylinderMass_append (u v : List Bool) :
    P.addressLaw.real (Strips.addressCylinder (u++v)) =
      P.addressLaw.real (Strips.addressCylinder u)*P.addressLaw.real (Strips.addressCylinder v) := by
  simp only [P.addressCylinder_mass_width,P.phaseWordWidth_eq_exp,List.map_append,List.sum_append,
    neg_add,Real.exp_add]

theorem cylinderMass_reverse (w : List Bool) :
    P.addressLaw.real (Strips.addressCylinder w.reverse) = P.addressLaw.real (Strips.addressCylinder w) := by
  simp only [P.addressCylinder_mass_width,P.phaseWordWidth_eq_exp,List.map_reverse,List.sum_reverse]

end Params

#print axioms prefixReadout_time_average

end
end FOY
