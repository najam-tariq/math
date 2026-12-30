import Witness.LanfordBulkBand108To142
import Witness.LanfordPhysicalUniqueWithBand

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology
noncomputable section

/-- The currently joined physical band uses the same shape as the
unique finite bracketed centers, whose gaps have the square-root law. -/
theorem exists_lanford_physical_unique_with_band_108_to_142 :
    ∃ (lam : ℝ) (A : ℝ→ℝ) (l : ℝ),
      (4669201609101:ℝ)/10^12≤lam ∧ lam≤(4669201609105:ℝ)/10^12 ∧
      l∈Ioo (0:ℝ) (89/1000) ∧ A l=A lanfordDepth32High*(Real.sqrt lam)⁻¹ ∧
      ∀ᶠ eps in 𝓝[>] (0:ℝ), ∃ pStar∈Ioo (0:ℝ) 1,
        ∃ f critical cutoff, AppendixAShape f critical cutoff ∧ deriv (deriv f) critical<0 ∧
          ∃ roots : ℕ→ℝ,
            let P := fun n s => physicalParameter pStar eps (-A s*((Real.sqrt lam)⁻¹)^n)
            let B := fun n => P n (roots n)
            Tendsto B atTop (𝓝 pStar) ∧ Tendsto (gapRatio B) atTop (𝓝 (Real.sqrt lam)) ∧
            ∀ᶠ n : ℕ in atTop,
              roots n∈lanfordTrialBracket ∧ B n∈Ioo (0:ℝ) pStar ∧ B n<B (n+1) ∧
              minimalPeriod (fun x => B n*f x) critical=2^(n+33) ∧
              (∀ s∈lanfordTrialBracket,
                IsPeriodicPt (fun x => P n s*f x) (2^(n+33)) critical ↔ s=roots n) ∧
              (∀ s∈(Icc l ((8923:ℝ)/100000) ∪ (Icc ((218:ℝ)/1000) ((222:ℝ)/1000) ∪
                Icc ((32393621:ℝ)/10^8) ((413:ℝ)/1000))),
                ¬IsPeriodicPt (fun x => P n s*f x) (2^(n+34)) critical) ∧
              (∀ s∈lanfordExtendedCrossing,
                IsPeriodicPt (fun x => P n s*f x) (2^(n+34)) critical ↔
                IsPeriodicPt (fun x => P n s*f x) (2^(n+33)) critical) :=
  lanford_bulk_band_108_to_142.physical_unique_with_band (by norm_num) (by norm_num)
    (by norm_num [lanfordDepth32High])

#print axioms exists_lanford_physical_unique_with_band_108_to_142

end
end FeigenbaumTangency
