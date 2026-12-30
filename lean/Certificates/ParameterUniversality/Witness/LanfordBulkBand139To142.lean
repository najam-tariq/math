import Witness.LanfordBulkBand
import Witness.LanfordBulkCell139Complete
import Witness.LanfordBulkCell140Complete
import Witness.LanfordBulkCell141Complete
import Witness.LanfordBulkCell142Complete

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology
open LanfordGrid
noncomputable section

private theorem bulk_band_of_replay_interval {B : BulkCell} {k : ℕ} {a b : ℝ}
    (h : WorkingShellReplay B.mid B.width B.tube B.v B.realError k)
    (hI : Icc (B.mid-B.width) (B.mid+B.width)=Icc a b) :
    LanfordBulkBand a b := by
  intro s hs
  refine ⟨_,_,_,_,_,_,h,?_⟩
  rwa [hI]

/-- These four cells share their exact rational boundaries. The
rightmost overlaps the already excluded upper strip. -/
theorem lanford_bulk_band_139_to_142 :
    LanfordBulkBand ((40996775:ℝ)/10^8) ((41149995:ℝ)/10^8) :=
  (bulk_band_of_replay_interval BulkCell139.replay BulkCell139.interval_eq).join
    ((bulk_band_of_replay_interval BulkCell140.replay BulkCell140.interval_eq).join
      ((bulk_band_of_replay_interval BulkCell141.replay BulkCell141.interval_eq).join
        (bulk_band_of_replay_interval BulkCell142.replay BulkCell142.interval_eq)))

/-- The new bulk band and the widened upper edge exclude every
intervening trial amplitude through 0.413 in a single physical shape. -/
theorem exists_lanford_physical_shell_edges_with_bulk_band_139_to_142 :
    ∃ (lam : ℝ) (A : ℝ → ℝ) (lower : ℝ),
      (4669201609101:ℝ)/10^12≤lam ∧ lam≤(4669201609105:ℝ)/10^12 ∧
      lower∈Ioo (0:ℝ) (89/1000) ∧
      A lower=A lanfordDepth32High*(Real.sqrt lam)⁻¹ ∧
      ∀ᶠ eps in 𝓝[>] (0:ℝ), ∃ pStar∈Ioo (0:ℝ) 1, ∃ (f : ℝ → ℝ) (critical cutoff : ℝ),
        AppendixAShape f critical cutoff ∧
        ∀ᶠ n : ℕ in atTop, ∀ d : ℝ, |d|=1 →
          (∀ s∈(Icc lower ((8904:ℝ)/100000) ∪ Icc ((40996775:ℝ)/10^8) ((413:ℝ)/1000)),
            let k := fun x => physicalParameter pStar eps (d*A s*((Real.sqrt lam)⁻¹)^n)*f x
            ¬ IsPeriodicPt k (2^(n+34)) critical) ∧
          ∀ s∈lanfordExtendedCrossing,
            let k := fun x => physicalParameter pStar eps (d*A s*((Real.sqrt lam)⁻¹)^n)*f x
            IsPeriodicPt k (2^(n+34)) critical ↔ IsPeriodicPt k (2^(n+33)) critical :=
  lanford_bulk_band_139_to_142.physical_join_upper (by norm_num) (by norm_num)
    (by norm_num [lanfordDepth32High])

#print axioms lanford_bulk_band_139_to_142
#print axioms exists_lanford_physical_shell_edges_with_bulk_band_139_to_142

end
end FeigenbaumTangency
