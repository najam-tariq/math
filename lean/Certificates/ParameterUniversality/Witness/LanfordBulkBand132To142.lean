import Witness.LanfordBulkBand139To142
import Witness.LanfordBulkCell132Complete
import Witness.LanfordBulkCell133Complete
import Witness.LanfordBulkCell134Complete
import Witness.LanfordBulkCell135Complete
import Witness.LanfordBulkCell136Complete
import Witness.LanfordBulkCell137Complete
import Witness.LanfordBulkCell138Complete

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology
open LanfordGrid
noncomputable section

/-- Join cells 132–138 to the already certified adjacent band. -/
theorem lanford_bulk_band_132_to_142 :
    LanfordBulkBand ((40476511:ℝ)/10^8) ((41149995:ℝ)/10^8) :=
  (LanfordBulkBand.of_replay_interval BulkCell132.replay BulkCell132.interval_eq).join
   ((LanfordBulkBand.of_replay_interval BulkCell133.replay BulkCell133.interval_eq).join
    ((LanfordBulkBand.of_replay_interval BulkCell134.replay BulkCell134.interval_eq).join
     ((LanfordBulkBand.of_replay_interval BulkCell135.replay BulkCell135.interval_eq).join
      ((LanfordBulkBand.of_replay_interval BulkCell136.replay BulkCell136.interval_eq).join
       ((LanfordBulkBand.of_replay_interval BulkCell137.replay BulkCell137.interval_eq).join
        ((LanfordBulkBand.of_replay_interval BulkCell138.replay BulkCell138.interval_eq).join
         lanford_bulk_band_139_to_142))))))

/-- The new bulk band and the widened upper edge exclude every
intervening trial amplitude through 0.413 in a single physical shape. -/
theorem exists_lanford_physical_shell_edges_with_bulk_band_132_to_142 :
    ∃ (lam : ℝ) (A : ℝ → ℝ) (lower : ℝ),
      (4669201609101:ℝ)/10^12≤lam ∧ lam≤(4669201609105:ℝ)/10^12 ∧
      lower∈Ioo (0:ℝ) (89/1000) ∧
      A lower=A lanfordDepth32High*(Real.sqrt lam)⁻¹ ∧
      ∀ᶠ eps in 𝓝[>] (0:ℝ), ∃ pStar∈Ioo (0:ℝ) 1, ∃ (f : ℝ → ℝ) (critical cutoff : ℝ),
        AppendixAShape f critical cutoff ∧
        ∀ᶠ n : ℕ in atTop, ∀ d : ℝ, |d|=1 →
          (∀ s∈(Icc lower ((8923:ℝ)/100000) ∪ Icc ((40476511:ℝ)/10^8) ((413:ℝ)/1000)),
            let k := fun x => physicalParameter pStar eps (d*A s*((Real.sqrt lam)⁻¹)^n)*f x
            ¬ IsPeriodicPt k (2^(n+34)) critical) ∧
          ∀ s∈lanfordExtendedCrossing,
            let k := fun x => physicalParameter pStar eps (d*A s*((Real.sqrt lam)⁻¹)^n)*f x
            IsPeriodicPt k (2^(n+34)) critical ↔ IsPeriodicPt k (2^(n+33)) critical :=
  lanford_bulk_band_132_to_142.physical_join_upper_sharp (by norm_num) (by norm_num)
    (by norm_num [lanfordDepth32High])

#print axioms lanford_bulk_band_132_to_142
#print axioms exists_lanford_physical_shell_edges_with_bulk_band_132_to_142

end
end FeigenbaumTangency
