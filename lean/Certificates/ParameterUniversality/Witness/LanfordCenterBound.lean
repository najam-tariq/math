import Witness.LanfordIntervalFullReplay
import Witness.LanfordWienerCenterReplay

namespace FeigenbaumTangency

open Set
open scoped NNReal

/-- The actual weighted infinite-dimensional operator,
not merely its formal prefix, satisfies the repaired
center displacement bound. -/
theorem lanford_weighted_center_displacement_le :
    dist (lanfordWeightedNewton lanfordWeightedCenter) lanfordWeightedCenter ≤ (59:ℝ)/1000000 := by
  obtain ⟨Q,hQ⟩ := exists_lanford_full_return_quotient
  rw [lanfordWeightedNewton_center_dist_eq Q hQ]
  have hh : (↑(lanfordCenterDisplacement Q):ℝ) ≤ (↑((59:ℚ)/1000000):ℝ) :=
    Rat.cast_le.mpr (LanfordPolyBox.center_displacement_full_upper Q hQ)
  simpa only [Rat.cast_div,Rat.cast_ofNat] using hh

/-- Center displacement is discharged: only the uniform
contraction estimate on the actual repaired ball remains
on the fixed-point side. -/
theorem exists_lanford_real_dynamics_of_weighted_lipschitz
    (hLip : LipschitzOnWith ((9:ℝ≥0)/10) lanfordWeightedNewton
      (Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))) :
    ∃ p : WienerCoeffs, dist p lanfordWeightedCenter ≤ (6:ℝ)/10000 ∧
      lanfordWeightedNewton p=p ∧
      ∃ F a ψ W U q, LanfordBranchSetup (p 0) (fun n => p (n+1)) F a ψ W U q ∧
        (∀ x∈Icc (-a) 1, F (F (-a*x))= -a*F x) ∧
        Nonempty (FeigenbaumCantorOrbitData F a (realFeigenbaumCantor F a)) :=
  exists_lanford_real_dynamics_of_weighted_contraction hLip lanford_weighted_center_displacement_le

#print axioms lanford_weighted_center_displacement_le
#print axioms exists_lanford_real_dynamics_of_weighted_lipschitz

end FeigenbaumTangency
