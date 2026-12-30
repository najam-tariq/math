import Witness.LanfordMidShellPhysical
import Witness.LanfordMidShellDir16
import Witness.LanfordMidShellPoint16
import Witness.LanfordMidShellDir17
import Witness.LanfordMidShellPoint17
import Witness.LanfordMidShellDir18
import Witness.LanfordMidShellPoint18
import Witness.LanfordMidShellDir19
import Witness.LanfordMidShellPoint19
import Witness.LanfordMidShellDir20
import Witness.LanfordMidShellPoint20
import Witness.LanfordMidShellDir21
import Witness.LanfordMidShellPoint21
import Witness.LanfordMidShellDir22
import Witness.LanfordMidShellPoint22
import Witness.LanfordMidShellDir23
import Witness.LanfordMidShellPoint23
import Witness.LanfordMidShellDir24
import Witness.LanfordMidShellPoint24
import Witness.LanfordMidShellDir25
import Witness.LanfordMidShellPoint25
import Witness.LanfordMidShellDir26
import Witness.LanfordMidShellPoint26
import Witness.LanfordMidShellDir27
import Witness.LanfordMidShellPoint27
import Witness.LanfordMidShellDir28
import Witness.LanfordMidShellPoint28
import Witness.LanfordMidShellDir29
import Witness.LanfordMidShellPoint29
import Witness.LanfordMidShellDir30
import Witness.LanfordMidShellPoint30
import Witness.LanfordMidShellDir31
import Witness.LanfordMidShellPoint31

namespace FeigenbaumTangency.LanfordGrid.MidShellPoint

open scoped Topology
open Filter

private theorem affine_step_0 :
    LanfordAffineStep (tube 0).center (Point.weightedRow (vector 0)) (tube 1).center
      (Point.weightedRow (vector 1)) (1/20000) ((rad 0:ℝ)/(unit:ℝ))
      ((error 0:ℝ)/(unit:ℝ)) ((error 1:ℝ)/(unit:ℝ)) 6
      (10*((Point.value 38 (center 0)).radius:ℝ)/(unit:ℝ))
      (((tube 0).directionError (vector 0) (vector 1):ℝ)/(unit:ℝ)) := by
  have hGuard : (tube 0).Guards := MidShellDir16.testTube_guards
  refine (tube 0).affineStep_of_grid (m:=20000) (L:=6) (by decide) (by decide)
    hGuard ?_ Step16.checkedPoint (by decide +kernel) ?_
  · intro q hq
    have hC : Metric.closedBall (Point.weightedRow (center 0)) ((rad 0:ℝ)/(unit:ℝ)) ⊆
        Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) := Point.tube_inside_of_check (by decide +kernel)
    have hq' := hC (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]))
    rw [(lanfordWeightedReturn_hasFDerivAt (lanfordUnweight_domain_of_weighted_dist hq')).fderiv]
    exact lanfordReturn_derivative_norm_le_six hq'
  · have hE : (tube 0).directionError (vector 0) (vector 1) ≤ 569770480283070566065092536923793868226645158581010 :=
      MidShellDir16.direction_budget
    have hR : (Point.value 38 (tube 0).coeff).radius=29998333454207038962326553633906061687179761237074 := Step16.value_radius
    rw [hR]
    exact (add_le_add (le_rfl : (20000:ℤ)*_≤_) hE).trans (by decide +kernel)

private theorem affine_step_1 :
    LanfordAffineStep (tube 1).center (Point.weightedRow (vector 1)) (tube 2).center
      (Point.weightedRow (vector 2)) (1/20000) ((rad 1:ℝ)/(unit:ℝ))
      ((error 1:ℝ)/(unit:ℝ)) ((error 2:ℝ)/(unit:ℝ)) 6
      (10*((Point.value 36 (center 1)).radius:ℝ)/(unit:ℝ))
      (((tube 1).directionError (vector 1) (vector 2):ℝ)/(unit:ℝ)) := by
  have hGuard : (tube 1).Guards := MidShellDir17.testTube_guards
  refine (tube 1).affineStep_of_grid (m:=20000) (L:=6) (by decide) (by decide)
    hGuard ?_ Step17.checkedPoint (by decide +kernel) ?_
  · intro q hq
    have hC : Metric.closedBall (Point.weightedRow (center 1)) ((rad 1:ℝ)/(unit:ℝ)) ⊆
        Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) := Point.tube_inside_of_check (by decide +kernel)
    have hq' := hC (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]))
    rw [(lanfordWeightedReturn_hasFDerivAt (lanfordUnweight_domain_of_weighted_dist hq')).fderiv]
    exact lanfordReturn_derivative_norm_le_six hq'
  · have hE : (tube 1).directionError (vector 1) (vector 2) ≤ 12456235650927748685513049970156494124881243233232840 :=
      MidShellDir17.direction_budget
    have hR : (Point.value 36 (tube 1).coeff).radius=372615588044234668220693865279686015859714088472640 := Step17.value_radius
    rw [hR]
    exact (add_le_add (le_rfl : (20000:ℤ)*_≤_) hE).trans (by decide +kernel)

private theorem affine_step_2 :
    LanfordAffineStep (tube 2).center (Point.weightedRow (vector 2)) (tube 3).center
      (Point.weightedRow (vector 3)) (1/20000) ((rad 2:ℝ)/(unit:ℝ))
      ((error 2:ℝ)/(unit:ℝ)) ((error 3:ℝ)/(unit:ℝ)) 6
      (10*((Point.value 36 (center 2)).radius:ℝ)/(unit:ℝ))
      (((tube 2).directionError (vector 2) (vector 3):ℝ)/(unit:ℝ)) := by
  have hGuard : (tube 2).Guards := MidShellDir18.testTube_guards
  refine (tube 2).affineStep_of_grid (m:=20000) (L:=6) (by decide) (by decide)
    hGuard ?_ Step18.checkedPoint (by decide +kernel) ?_
  · intro q hq
    have hC : Metric.closedBall (Point.weightedRow (center 2)) ((rad 2:ℝ)/(unit:ℝ)) ⊆
        Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) := Point.tube_inside_of_check (by decide +kernel)
    have hq' := hC (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]))
    rw [(lanfordWeightedReturn_hasFDerivAt (lanfordUnweight_domain_of_weighted_dist hq')).fderiv]
    exact lanfordReturn_derivative_norm_le_six hq'
  · have hE : (tube 2).directionError (vector 2) (vector 3) ≤ 272528111177854101317334653274611606174272031837029440 :=
      MidShellDir18.direction_budget
    have hR : (Point.value 36 (tube 2).coeff).radius=372615581587197985634048683807029112479673237602675 := Step18.value_radius
    rw [hR]
    exact (add_le_add (le_rfl : (20000:ℤ)*_≤_) hE).trans (by decide +kernel)

private theorem affine_step_3 :
    LanfordAffineStep (tube 3).center (Point.weightedRow (vector 3)) (tube 4).center
      (Point.weightedRow (vector 4)) (1/20000) ((rad 3:ℝ)/(unit:ℝ))
      ((error 3:ℝ)/(unit:ℝ)) ((error 4:ℝ)/(unit:ℝ)) 6
      (10*((Point.value 34 (center 3)).radius:ℝ)/(unit:ℝ))
      (((tube 3).directionError (vector 3) (vector 4):ℝ)/(unit:ℝ)) := by
  have hGuard : (tube 3).Guards := MidShellDir19.testTube_guards
  refine (tube 3).affineStep_of_grid (m:=20000) (L:=6) (by decide) (by decide)
    hGuard ?_ Step19.checkedPoint (by decide +kernel) ?_
  · intro q hq
    have hC : Metric.closedBall (Point.weightedRow (center 3)) ((rad 3:ℝ)/(unit:ℝ)) ⊆
        Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) := Point.tube_inside_of_check (by decide +kernel)
    have hq' := hC (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]))
    rw [(lanfordWeightedReturn_hasFDerivAt (lanfordUnweight_domain_of_weighted_dist hq')).fderiv]
    exact lanfordReturn_derivative_norm_le_six hq'
  · have hE : (tube 3).directionError (vector 3) (vector 4) ≤ 5968518205273353512253992303292378541257891591519810870 :=
      MidShellDir19.direction_budget
    have hR : (Point.value 34 (tube 3).coeff).radius=4762254123331628739287141218694748042611572960694344 := Step19.value_radius
    rw [hR]
    exact (add_le_add (le_rfl : (20000:ℤ)*_≤_) hE).trans (by decide +kernel)

private theorem affine_step_4 :
    LanfordAffineStep (tube 4).center (Point.weightedRow (vector 4)) (tube 5).center
      (Point.weightedRow (vector 5)) (1/20000) ((rad 4:ℝ)/(unit:ℝ))
      ((error 4:ℝ)/(unit:ℝ)) ((error 5:ℝ)/(unit:ℝ)) 6
      (10*((Point.value 34 (center 4)).radius:ℝ)/(unit:ℝ))
      (((tube 4).directionError (vector 4) (vector 5):ℝ)/(unit:ℝ)) := by
  have hGuard : (tube 4).Guards := MidShellDir20.testTube_guards
  refine (tube 4).affineStep_of_grid (m:=20000) (L:=6) (by decide) (by decide)
    hGuard ?_ Step20.checkedPoint (by decide +kernel) ?_
  · intro q hq
    have hC : Metric.closedBall (Point.weightedRow (center 4)) ((rad 4:ℝ)/(unit:ℝ)) ⊆
        Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) := Point.tube_inside_of_check (by decide +kernel)
    have hq' := hC (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]))
    rw [(lanfordWeightedReturn_hasFDerivAt (lanfordUnweight_domain_of_weighted_dist hq')).fderiv]
    exact lanfordReturn_derivative_norm_le_six hq'
  · have hE : (tube 4).directionError (vector 4) (vector 5) ≤ 130879058287668490821793228478279532851312465437291303380 :=
      MidShellDir20.direction_budget
    have hR : (Point.value 34 (tube 4).coeff).radius=4762252604026970310894583934328290383890131941293799 := Step20.value_radius
    rw [hR]
    exact (add_le_add (le_rfl : (20000:ℤ)*_≤_) hE).trans (by decide +kernel)

private theorem affine_step_5 :
    LanfordAffineStep (tube 5).center (Point.weightedRow (vector 5)) (tube 6).center
      (Point.weightedRow (vector 6)) (1/20000) ((rad 5:ℝ)/(unit:ℝ))
      ((error 5:ℝ)/(unit:ℝ)) ((error 6:ℝ)/(unit:ℝ)) 6
      (10*((Point.value 32 (center 5)).radius:ℝ)/(unit:ℝ))
      (((tube 5).directionError (vector 5) (vector 6):ℝ)/(unit:ℝ)) := by
  have hGuard : (tube 5).Guards := MidShellDir21.testTube_guards
  refine (tube 5).affineStep_of_grid (m:=20000) (L:=6) (by decide) (by decide)
    hGuard ?_ Step21.checkedPoint (by decide +kernel) ?_
  · intro q hq
    have hC : Metric.closedBall (Point.weightedRow (center 5)) ((rad 5:ℝ)/(unit:ℝ)) ⊆
        Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) := Point.tube_inside_of_check (by decide +kernel)
    have hq' := hC (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]))
    rw [(lanfordWeightedReturn_hasFDerivAt (lanfordUnweight_domain_of_weighted_dist hq')).fderiv]
    exact lanfordReturn_derivative_norm_le_six hq'
  · have hE : (tube 5).directionError (vector 5) (vector 6) ≤ 2874552652459160928798255708195873355654343757036899402450 :=
      MidShellDir21.direction_budget
    have hR : (Point.value 32 (tube 5).coeff).radius=179701579089305629162523724828563359112728111997295095 := Step21.value_radius
    rw [hR]
    exact (add_le_add (le_rfl : (20000:ℤ)*_≤_) hE).trans (by decide +kernel)

private theorem affine_step_6 :
    LanfordAffineStep (tube 6).center (Point.weightedRow (vector 6)) (tube 7).center
      (Point.weightedRow (vector 7)) (1/20000) ((rad 6:ℝ)/(unit:ℝ))
      ((error 6:ℝ)/(unit:ℝ)) ((error 7:ℝ)/(unit:ℝ)) 6
      (10*((Point.value 30 (center 6)).radius:ℝ)/(unit:ℝ))
      (((tube 6).directionError (vector 6) (vector 7):ℝ)/(unit:ℝ)) := by
  have hGuard : (tube 6).Guards := MidShellDir22.testTube_guards
  refine (tube 6).affineStep_of_grid (m:=20000) (L:=6) (by decide) (by decide)
    hGuard ?_ Step22.checkedPoint (by decide +kernel) ?_
  · intro q hq
    have hC : Metric.closedBall (Point.weightedRow (center 6)) ((rad 6:ℝ)/(unit:ℝ)) ⊆
        Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) := Point.tube_inside_of_check (by decide +kernel)
    have hq' := hC (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]))
    rw [(lanfordWeightedReturn_hasFDerivAt (lanfordUnweight_domain_of_weighted_dist hq')).fderiv]
    exact lanfordReturn_derivative_norm_le_six hq'
  · have hE : (tube 6).directionError (vector 6) (vector 7) ≤ 63263316246833215992264658648598234087660477991831092015010 :=
      MidShellDir22.direction_budget
    have hR : (Point.value 30 (tube 6).coeff).radius=3478751196176158090015262549148485217110712611479127451 := Step22.value_radius
    rw [hR]
    exact (add_le_add (le_rfl : (20000:ℤ)*_≤_) hE).trans (by decide +kernel)

private theorem affine_step_7 :
    LanfordAffineStep (tube 7).center (Point.weightedRow (vector 7)) (tube 8).center
      (Point.weightedRow (vector 8)) (1/20000) ((rad 7:ℝ)/(unit:ℝ))
      ((error 7:ℝ)/(unit:ℝ)) ((error 8:ℝ)/(unit:ℝ)) 6
      (10*((Point.value 30 (center 7)).radius:ℝ)/(unit:ℝ))
      (((tube 7).directionError (vector 7) (vector 8):ℝ)/(unit:ℝ)) := by
  have hGuard : (tube 7).Guards := MidShellDir23.testTube_guards
  refine (tube 7).affineStep_of_grid (m:=20000) (L:=6) (by decide) (by decide)
    hGuard ?_ Step23.checkedPoint (by decide +kernel) ?_
  · intro q hq
    have hC : Metric.closedBall (Point.weightedRow (center 7)) ((rad 7:ℝ)/(unit:ℝ)) ⊆
        Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) := Point.tube_inside_of_check (by decide +kernel)
    have hq' := hC (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]))
    rw [(lanfordWeightedReturn_hasFDerivAt (lanfordUnweight_domain_of_weighted_dist hq')).fderiv]
    exact lanfordReturn_derivative_norm_le_six hq'
  · have hE : (tube 7).directionError (vector 7) (vector 8) ≤ 1395869271049871979774246544174197827540188621059751905614800 :=
      MidShellDir23.direction_budget
    have hR : (Point.value 30 (tube 7).coeff).radius=3478641672162562494665488321889857122556497868058140324 := Step23.value_radius
    rw [hR]
    exact (add_le_add (le_rfl : (20000:ℤ)*_≤_) hE).trans (by decide +kernel)

private theorem affine_step_8 :
    LanfordAffineStep (tube 8).center (Point.weightedRow (vector 8)) (tube 9).center
      (Point.weightedRow (vector 9)) (1/20000) ((rad 8:ℝ)/(unit:ℝ))
      ((error 8:ℝ)/(unit:ℝ)) ((error 9:ℝ)/(unit:ℝ)) 6
      (10*((Point.value 28 (center 8)).radius:ℝ)/(unit:ℝ))
      (((tube 8).directionError (vector 8) (vector 9):ℝ)/(unit:ℝ)) := by
  have hGuard : (tube 8).Guards := MidShellDir24.testTube_guards
  refine (tube 8).affineStep_of_grid (m:=20000) (L:=6) (by decide) (by decide)
    hGuard ?_ Step24.checkedPoint (by decide +kernel) ?_
  · intro q hq
    have hC : Metric.closedBall (Point.weightedRow (center 8)) ((rad 8:ℝ)/(unit:ℝ)) ⊆
        Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) := Point.tube_inside_of_check (by decide +kernel)
    have hq' := hC (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]))
    rw [(lanfordWeightedReturn_hasFDerivAt (lanfordUnweight_domain_of_weighted_dist hq')).fderiv]
    exact lanfordReturn_derivative_norm_le_six hq'
  · have hE : (tube 8).directionError (vector 8) (vector 9) ≤ 30897949826059204170660013682891973954689246375092594349563260 :=
      MidShellDir24.direction_budget
    have hR : (Point.value 28 (tube 8).coeff).radius=32717679191489160033275514391955581811804683862638047261 := Step24.value_radius
    rw [hR]
    exact (add_le_add (le_rfl : (20000:ℤ)*_≤_) hE).trans (by decide +kernel)

private theorem affine_step_9 :
    LanfordAffineStep (tube 9).center (Point.weightedRow (vector 9)) (tube 10).center
      (Point.weightedRow (vector 10)) (1/20000) ((rad 9:ℝ)/(unit:ℝ))
      ((error 9:ℝ)/(unit:ℝ)) ((error 10:ℝ)/(unit:ℝ)) 6
      (10*((Point.value 28 (center 9)).radius:ℝ)/(unit:ℝ))
      (((tube 9).directionError (vector 9) (vector 10):ℝ)/(unit:ℝ)) := by
  have hGuard : (tube 9).Guards := MidShellDir25.testTube_guards
  refine (tube 9).affineStep_of_grid (m:=20000) (L:=6) (by decide) (by decide)
    hGuard ?_ Step25.checkedPoint (by decide +kernel) ?_
  · intro q hq
    have hC : Metric.closedBall (Point.weightedRow (center 9)) ((rad 9:ℝ)/(unit:ℝ)) ⊆
        Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) := Point.tube_inside_of_check (by decide +kernel)
    have hq' := hC (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]))
    rw [(lanfordWeightedReturn_hasFDerivAt (lanfordUnweight_domain_of_weighted_dist hq')).fderiv]
    exact lanfordReturn_derivative_norm_le_six hq'
  · have hE : (tube 9).directionError (vector 9) (vector 10) ≤ 686661988101300943114463961639874858474630700272571631012853140 :=
      MidShellDir25.direction_budget
    have hR : (Point.value 28 (tube 9).coeff).radius=32695435058145882490627511868613383233876834512430159535 := Step25.value_radius
    rw [hR]
    exact (add_le_add (le_rfl : (20000:ℤ)*_≤_) hE).trans (by decide +kernel)

private theorem affine_step_10 :
    LanfordAffineStep (tube 10).center (Point.weightedRow (vector 10)) (tube 11).center
      (Point.weightedRow (vector 11)) (1/20000) ((rad 10:ℝ)/(unit:ℝ))
      ((error 10:ℝ)/(unit:ℝ)) ((error 11:ℝ)/(unit:ℝ)) 6
      (10*((Point.value 26 (center 10)).radius:ℝ)/(unit:ℝ))
      (((tube 10).directionError (vector 10) (vector 11):ℝ)/(unit:ℝ)) := by
  have hGuard : (tube 10).Guards := MidShellDir26.testTube_guards
  refine (tube 10).affineStep_of_grid (m:=20000) (L:=6) (by decide) (by decide)
    hGuard ?_ Step26.checkedPoint (by decide +kernel) ?_
  · intro q hq
    have hC : Metric.closedBall (Point.weightedRow (center 10)) ((rad 10:ℝ)/(unit:ℝ)) ⊆
        Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) := Point.tube_inside_of_check (by decide +kernel)
    have hq' := hC (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]))
    rw [(lanfordWeightedReturn_hasFDerivAt (lanfordUnweight_domain_of_weighted_dist hq')).fderiv]
    exact lanfordReturn_derivative_norm_le_six hq'
  · have hE : (tube 10).directionError (vector 10) (vector 11) ≤ 15334283946570794819293524760150526468498537262932896131108982960 :=
      MidShellDir26.direction_budget
    have hR : (Point.value 26 (tube 10).coeff).radius=924008102978694520151271449583251834729710831328699955126 := Step26.value_radius
    rw [hR]
    exact (add_le_add (le_rfl : (20000:ℤ)*_≤_) hE).trans (by decide +kernel)

private theorem affine_step_11 :
    LanfordAffineStep (tube 11).center (Point.weightedRow (vector 11)) (tube 12).center
      (Point.weightedRow (vector 12)) (1/20000) ((rad 11:ℝ)/(unit:ℝ))
      ((error 11:ℝ)/(unit:ℝ)) ((error 12:ℝ)/(unit:ℝ)) 6
      (10*((Point.value 24 (center 11)).radius:ℝ)/(unit:ℝ))
      (((tube 11).directionError (vector 11) (vector 12):ℝ)/(unit:ℝ)) := by
  have hGuard : (tube 11).Guards := MidShellDir27.testTube_guards
  refine (tube 11).affineStep_of_grid (m:=20000) (L:=6) (by decide) (by decide)
    hGuard ?_ Step27.checkedPoint (by decide +kernel) ?_
  · intro q hq
    exact MidShellDir27.testTube.opNorm_le hq hGuard (by decide) MidShellDir27.testTube_columns
  · have hE : (tube 11).directionError (vector 11) (vector 12) ≤ 344370628284996691748407900720655675326701707495736649125281621860 :=
      MidShellDir27.direction_budget
    have hR : (Point.value 24 (tube 11).coeff).radius=24314327245579409593714406275713600723840690526770362834591 := Step27.value_radius
    rw [hR]
    exact (add_le_add (le_rfl : (20000:ℤ)*_≤_) hE).trans (by decide +kernel)

private theorem affine_step_12 :
    LanfordAffineStep (tube 12).center (Point.weightedRow (vector 12)) (tube 13).center
      (Point.weightedRow (vector 13)) (1/20000) ((rad 12:ℝ)/(unit:ℝ))
      ((error 12:ℝ)/(unit:ℝ)) ((error 13:ℝ)/(unit:ℝ)) 6
      (10*((Point.value 24 (center 12)).radius:ℝ)/(unit:ℝ))
      (((tube 12).directionError (vector 12) (vector 13):ℝ)/(unit:ℝ)) := by
  have hGuard : (tube 12).Guards := MidShellDir28.testTube_guards
  refine (tube 12).affineStep_of_grid (m:=20000) (L:=6) (by decide) (by decide)
    hGuard ?_ Step28.checkedPoint (by decide +kernel) ?_
  · intro q hq
    exact MidShellDir28.testTube.opNorm_le hq hGuard (by decide) MidShellDir28.testTube_columns
  · have hE : (tube 12).directionError (vector 12) (vector 13) ≤ 7775047172790435262339154947258184022041369734975041398803459837900 :=
      MidShellDir28.direction_budget
    have hR : (Point.value 24 (tube 12).coeff).radius=23027104881872144090998304554867169793462772589872416373338 := Step28.value_radius
    rw [hR]
    exact (add_le_add (le_rfl : (20000:ℤ)*_≤_) hE).trans (by decide +kernel)

private theorem affine_step_13 :
    LanfordAffineStep (tube 13).center (Point.weightedRow (vector 13)) (tube 14).center
      (Point.weightedRow (vector 14)) (1/20000) ((rad 13:ℝ)/(unit:ℝ))
      ((error 13:ℝ)/(unit:ℝ)) ((error 14:ℝ)/(unit:ℝ)) 6
      (10*((Point.value 22 (center 13)).radius:ℝ)/(unit:ℝ))
      (((tube 13).directionError (vector 13) (vector 14):ℝ)/(unit:ℝ)) := by
  have hGuard : (tube 13).Guards := MidShellDir29.testTube_guards
  refine (tube 13).affineStep_of_grid (m:=20000) (L:=6) (by decide) (by decide)
    hGuard ?_ Step29.checkedPoint (by decide +kernel) ?_
  · intro q hq
    exact MidShellDir29.testTube.opNorm_le hq hGuard (by decide) MidShellDir29.testTube_columns
  · have hE : (tube 13).directionError (vector 13) (vector 14) ≤ 175456415224057862530956222791678222975950874666420771229497073397670 :=
      MidShellDir29.direction_budget
    have hR : (Point.value 22 (tube 13).coeff).radius=245520258758035810377726910817327714099657591533042123288519 := Step29.value_radius
    rw [hR]
    exact (add_le_add (le_rfl : (20000:ℤ)*_≤_) hE).trans (by decide +kernel)

private theorem affine_step_14 :
    LanfordAffineStep (tube 14).center (Point.weightedRow (vector 14)) (tube 15).center
      (Point.weightedRow (vector 15)) (1/20000) ((rad 14:ℝ)/(unit:ℝ))
      ((error 14:ℝ)/(unit:ℝ)) ((error 15:ℝ)/(unit:ℝ)) 6
      (10*((Point.value 20 (center 14)).radius:ℝ)/(unit:ℝ))
      (((tube 14).directionError (vector 14) (vector 15):ℝ)/(unit:ℝ)) := by
  have hGuard : (tube 14).Guards := MidShellDir30.testTube_guards
  refine (tube 14).affineStep_of_grid (m:=20000) (L:=6) (by decide) (by decide)
    hGuard ?_ Step30.checkedPoint (by decide +kernel) ?_
  · intro q hq
    exact MidShellDir30.testTube.opNorm_le hq hGuard (by decide) MidShellDir30.testTube_columns
  · have hE : (tube 14).directionError (vector 14) (vector 15) ≤ 3836225524032249108218521988780344370459768881358676433997865858110200 :=
      MidShellDir30.direction_budget
    have hR : (Point.value 20 (tube 14).coeff).radius=1057186110064924879995786500716207318878304479281692245587484 := Step30.value_radius
    rw [hR]
    exact (add_le_add (le_rfl : (20000:ℤ)*_≤_) hE).trans (by decide +kernel)

private theorem affine_step_15 :
    LanfordAffineStep (tube 15).center (Point.weightedRow (vector 15)) (tube 16).center
      (Point.weightedRow (vector 16)) (1/20000) ((rad 15:ℝ)/(unit:ℝ))
      ((error 15:ℝ)/(unit:ℝ)) ((error 16:ℝ)/(unit:ℝ)) 6
      (10*((Point.value 18 (center 15)).radius:ℝ)/(unit:ℝ))
      (((tube 15).directionError (vector 15) (vector 16):ℝ)/(unit:ℝ)) := by
  have hGuard : (tube 15).Guards := MidShellDir31.testTube_guards
  refine (tube 15).affineStep_of_grid (m:=20000) (L:=6) (by decide) (by decide)
    hGuard ?_ Step31.checkedPoint (by decide +kernel) ?_
  · intro q hq
    exact MidShellDir31.testTube.opNorm_le hq hGuard (by decide) MidShellDir31.testTube_columns
  · have hE : (tube 15).directionError (vector 15) (vector 16) ≤ 71280964752981284837495833550375092396025486012361820140818174760403990 :=
      MidShellDir31.direction_budget
    have hR : (Point.value 18 (tube 15).coeff).radius=650587819170062761261851810786081797453128072150423764628941 := Step31.value_radius
    rw [hR]
    exact (add_le_add (le_rfl : (20000:ℤ)*_≤_) hE).trans (by decide +kernel)

theorem mid_shell_steps : ∀ j < 16, ∃ L ε η,
    LanfordAffineStep (tube j).center (Point.weightedRow (vector j)) (tube (j+1)).center
      (Point.weightedRow (vector (j+1))) (1/20000) ((rad j:ℝ)/(unit:ℝ))
      ((error j:ℝ)/(unit:ℝ)) ((error (j+1):ℝ)/(unit:ℝ)) L ε η := by
  intro j hj
  interval_cases j
  · exact ⟨_,_,_,affine_step_0⟩
  · exact ⟨_,_,_,affine_step_1⟩
  · exact ⟨_,_,_,affine_step_2⟩
  · exact ⟨_,_,_,affine_step_3⟩
  · exact ⟨_,_,_,affine_step_4⟩
  · exact ⟨_,_,_,affine_step_5⟩
  · exact ⟨_,_,_,affine_step_6⟩
  · exact ⟨_,_,_,affine_step_7⟩
  · exact ⟨_,_,_,affine_step_8⟩
  · exact ⟨_,_,_,affine_step_9⟩
  · exact ⟨_,_,_,affine_step_10⟩
  · exact ⟨_,_,_,affine_step_11⟩
  · exact ⟨_,_,_,affine_step_12⟩
  · exact ⟨_,_,_,affine_step_13⟩
  · exact ⟨_,_,_,affine_step_14⟩
  · exact ⟨_,_,_,affine_step_15⟩

theorem mid_shell_guards : ∀ j < 16, (tube j).Guards := by
  intro j hj
  interval_cases j
  · exact MidShellDir16.testTube_guards
  · exact MidShellDir17.testTube_guards
  · exact MidShellDir18.testTube_guards
  · exact MidShellDir19.testTube_guards
  · exact MidShellDir20.testTube_guards
  · exact MidShellDir21.testTube_guards
  · exact MidShellDir22.testTube_guards
  · exact MidShellDir23.testTube_guards
  · exact MidShellDir24.testTube_guards
  · exact MidShellDir25.testTube_guards
  · exact MidShellDir26.testTube_guards
  · exact MidShellDir27.testTube_guards
  · exact MidShellDir28.testTube_guards
  · exact MidShellDir29.testTube_guards
  · exact MidShellDir30.testTube_guards
  · exact MidShellDir31.testTube_guards

theorem mid_shell_raw_sign {p : WienerCoeffs} (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hNewton : lanfordWeightedNewton p=p) :
    ∀ s∈lanfordMidShellInterval, let H := lanfordRealCoeffMap (g.orbit 32 s)
      H 1∈Set.Ioo (-1:ℝ) 0 ∧ H (H 1)∈Set.Ioo (0:ℝ) 1 ∧ (H^[4]) 0<0 :=
  mid_shell_raw_sign_of_replay g hp hNewton mid_shell_steps

theorem mid_shell_physical_exclusion :
    ∃ (lam : ℝ) (A : ℝ → ℝ),
      (4669201609101:ℝ)/10^12 ≤ lam ∧ lam ≤ (4669201609105:ℝ)/10^12 ∧
      ∀ᶠ eps in 𝓝[>] (0:ℝ), ∃ pStar ∈ Set.Ioo (0:ℝ) 1, ∃ (f : ℝ → ℝ) (critical cutoff : ℝ),
        AppendixAShape f critical cutoff ∧
        ∀ᶠ n : ℕ in Filter.atTop, ∀ d : ℝ, |d|=1 → ∀ s ∈ lanfordMidShellInterval,
          let p := physicalParameter pStar eps (d*A s*((Real.sqrt lam)⁻¹)^n)
          p∈Set.Ioo 0 1 ∧ ¬ Function.IsPeriodicPt (fun x => p*f x) (2^(n+34)) critical :=
  exists_lanford_mid_shell_physical_exclusion_of_replay mid_shell_steps mid_shell_guards

#print axioms mid_shell_steps
#print axioms mid_shell_raw_sign
#print axioms mid_shell_physical_exclusion

end FeigenbaumTangency.LanfordGrid.MidShellPoint
