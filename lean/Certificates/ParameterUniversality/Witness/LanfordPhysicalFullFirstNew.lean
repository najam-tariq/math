import Witness.LanfordPhysicalUniqueThrough099
import Witness.LanfordFirstNewGapFromBulk
import Witness.LanfordBulkPrefix100To102Cut12Joined
import Witness.LanfordBulkPrefix103To107Cut12Joined

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology
noncomputable section

/-- The bulk of the next-return exclusion is a contiguous closed band.
The two analytical endpoint strips remain part of the physical selection lemma. -/
theorem lanford_full_bulk_reference :
    LanfordShellReference (Icc ((8923:ℝ)/100000) ((2057:ℝ)/5000)) := by
  have hLeft : LanfordShellReference (Icc ((8921344:ℝ)/10^8) ((29893621:ℝ)/10^8)) :=
    @LanfordShellReference.join_closed _ _ _ lanford_lower_reference_through_099
      LanfordGrid.BulkPrefix100To102Cut12.reference
  have hRight : LanfordShellReference (Icc ((29893621:ℝ)/10^8) ((41149995:ℝ)/10^8)) :=
    @LanfordShellReference.join_closed _ _ _ LanfordGrid.BulkPrefix103To107Cut12.reference
      (lanford_shell_reference_of_cover lanford_bulk_band_108_to_142)
  have hWhole : LanfordShellReference (Icc ((8921344:ℝ)/10^8) ((41149995:ℝ)/10^8)) :=
    @LanfordShellReference.join_closed _ _ _ hLeft hRight
  exact @LanfordShellReference.mono _ _ hWhole (Icc_subset_Icc (by norm_num) (by norm_num))

theorem exists_lanford_physical_first_new_gap :
    ∃ lam : ℝ, (4669201609101:ℝ)/10^12≤lam ∧ lam≤(4669201609105:ℝ)/10^12 ∧
      Real.sqrt lam≠lam ∧
      ∀ᶠ eps in 𝓝[>] (0:ℝ), 0<eps ∧ ∃ pStar∈Ioo (0:ℝ) 1,
        ∃ f critical cutoff, AppendixAShape f critical cutoff ∧ deriv (deriv f) critical<0 ∧
          ∃ (N : ℕ) (B : ℕ→ℝ), StrictMono B ∧ Tendsto B atTop (𝓝 pStar) ∧
            Tendsto (gapRatio B) atTop (𝓝 (Real.sqrt lam)) ∧
            ∀ n, B n∈Ioo (0:ℝ) pStar ∧
              minimalPeriod (fun x => B n*f x) critical=2^(N+n+33) ∧
              firstNewAfter (fun p x => p*f x) critical (2^(N+n+34)) (B n) (B (n+1)) ∧
              ∃ δ>0, ∀ p∈Metric.ball (B n) δ, ∃ x : ℝ,
                minimalPeriod (fun y => p*f y) x=2^(N+n+33) ∧
                |deriv ((fun y => p*f y)^[2^(N+n+33)]) x|<1 :=
  exists_lanford_physical_first_new_gap_of_reference lanford_full_bulk_reference

theorem exists_lanford_seeded_multiplier_ratio :
    ∃ lam : ℝ, (4669201609101:ℝ)/10^12≤lam ∧ lam≤(4669201609105:ℝ)/10^12 ∧
      Real.sqrt lam≠lam ∧
      ∀ᶠ eps in 𝓝[>] (0:ℝ), 0<eps ∧ ∃ pStar∈Ioo (0:ℝ) 1,
        ∃ f critical cutoff, AppendixAShape f critical cutoff ∧ deriv (deriv f) critical<0 ∧
          ∃ (r : ℕ) (B : ℕ→ℝ), 0<r ∧ StrictMono B ∧ Tendsto B atTop (𝓝 pStar) ∧
            Tendsto (fun n : ℕ => (B (n+1)-B n)/(B (n+2)-B (n+1))) atTop (𝓝 (Real.sqrt lam)) ∧
            ∀ n, B n∈Ioo (0:ℝ) pStar ∧
              minimalPeriod (fun x => B n*f x) critical=r*2^n ∧
              firstNewAfter (fun p x => p*f x) critical (r*2^(n+1)) (B n) (B (n+1)) ∧
              ∃ δ>0, ∀ p∈Metric.ball (B n) δ, ∃ x : ℝ,
                minimalPeriod (fun y => p*f y) x=r*2^n ∧
                |deriv ((fun y => p*f y)^[r*2^n]) x|<1 :=
  exists_lanford_seeded_multiplier_ratio_of_reference lanford_full_bulk_reference

#print axioms lanford_full_bulk_reference
#print axioms exists_lanford_physical_first_new_gap
#print axioms exists_lanford_seeded_multiplier_ratio

end
end FeigenbaumTangency
