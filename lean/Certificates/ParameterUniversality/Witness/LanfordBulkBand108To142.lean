import Witness.LanfordBulkBand116To142
import Witness.LanfordBulkCell108Complete
import Witness.LanfordBulkCell109Complete
import Witness.LanfordBulkCell110Complete
import Witness.LanfordBulkCell111Complete
import Witness.LanfordBulkCell112Complete
import Witness.LanfordBulkCell113Complete
import Witness.LanfordBulkCell114Complete
import Witness.LanfordBulkCell115Complete

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology
open LanfordGrid
noncomputable section

/-- Join cells 108–115 to the already certified contiguous band. -/
theorem lanford_bulk_band_108_to_142 :
    LanfordBulkBand ((32393621:ℝ)/10^8) ((41149995:ℝ)/10^8) :=
  (LanfordBulkBand.of_replay_interval BulkCell108.replay BulkCell108.interval_eq).join
   ((LanfordBulkBand.of_replay_interval BulkCell109.replay BulkCell109.interval_eq).join
    ((LanfordBulkBand.of_replay_interval BulkCell110.replay BulkCell110.interval_eq).join
     ((LanfordBulkBand.of_replay_interval BulkCell111.replay BulkCell111.interval_eq).join
      ((LanfordBulkBand.of_replay_interval BulkCell112.replay BulkCell112.interval_eq).join
       ((LanfordBulkBand.of_replay_interval BulkCell113.replay BulkCell113.interval_eq).join
        ((LanfordBulkBand.of_replay_interval BulkCell114.replay BulkCell114.interval_eq).join
         ((LanfordBulkBand.of_replay_interval BulkCell115.replay BulkCell115.interval_eq).join
      lanford_bulk_band_116_to_142)))))))

/-- The new bulk band and the widened upper edge exclude every
intervening trial amplitude through 0.413 in a single physical shape. -/
theorem exists_lanford_physical_shell_edges_with_bulk_band_108_to_142 :
    ∃ (lam : ℝ) (A : ℝ → ℝ) (lower : ℝ),
      (4669201609101:ℝ)/10^12≤lam ∧ lam≤(4669201609105:ℝ)/10^12 ∧
      lower∈Ioo (0:ℝ) (89/1000) ∧
      A lower=A lanfordDepth32High*(Real.sqrt lam)⁻¹ ∧
      ∀ᶠ eps in 𝓝[>] (0:ℝ), ∃ pStar∈Ioo (0:ℝ) 1, ∃ (f : ℝ → ℝ) (critical cutoff : ℝ),
        AppendixAShape f critical cutoff ∧
        ∀ᶠ n : ℕ in atTop, ∀ d : ℝ, |d|=1 →
          (∀ s∈(Icc lower ((8923:ℝ)/100000) ∪ Icc ((32393621:ℝ)/10^8) ((413:ℝ)/1000)),
            let k := fun x => physicalParameter pStar eps (d*A s*((Real.sqrt lam)⁻¹)^n)*f x
            ¬ IsPeriodicPt k (2^(n+34)) critical) ∧
          ∀ s∈lanfordExtendedCrossing,
            let k := fun x => physicalParameter pStar eps (d*A s*((Real.sqrt lam)⁻¹)^n)*f x
            IsPeriodicPt k (2^(n+34)) critical ↔ IsPeriodicPt k (2^(n+33)) critical :=
  lanford_bulk_band_108_to_142.physical_join_upper_sharp (by norm_num) (by norm_num)
    (by norm_num [lanfordDepth32High])

#print axioms lanford_bulk_band_108_to_142
#print axioms exists_lanford_physical_shell_edges_with_bulk_band_108_to_142

end
end FeigenbaumTangency
