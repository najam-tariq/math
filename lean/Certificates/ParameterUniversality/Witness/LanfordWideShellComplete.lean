import Witness.LanfordWideShellData
import Witness.LanfordMidShellPoint16
import Witness.LanfordWideShellDir16
import Witness.LanfordMidShellPoint17
import Witness.LanfordWideShellDir17
import Witness.LanfordMidShellPoint18
import Witness.LanfordWideShellDir18
import Witness.LanfordMidShellPoint19
import Witness.LanfordWideShellDir19
import Witness.LanfordMidShellPoint20
import Witness.LanfordWideShellDir20
import Witness.LanfordMidShellPoint21
import Witness.LanfordWideShellDir21
import Witness.LanfordMidShellPoint22
import Witness.LanfordWideShellDir22
import Witness.LanfordMidShellPoint23
import Witness.LanfordWideShellDir23
import Witness.LanfordMidShellPoint24
import Witness.LanfordWideShellDir24
import Witness.LanfordMidShellPoint25
import Witness.LanfordWideShellDir25
import Witness.LanfordMidShellPoint26
import Witness.LanfordWideShellDir26
import Witness.LanfordMidShellPoint27
import Witness.LanfordWideShellDir27
import Witness.LanfordMidShellPoint28
import Witness.LanfordWideShellDir28
import Witness.LanfordMidShellPoint29
import Witness.LanfordWideShellDir29
import Witness.LanfordMidShellPoint30
import Witness.LanfordWideShellDir30
import Witness.LanfordMidShellPoint31
import Witness.LanfordWideShellDir31

namespace FeigenbaumTangency.LanfordGrid.WideShell

open Set Filter
open scoped Topology

private theorem step_0 :
    LanfordAffineStep (tube 0).center (Point.weightedRow (vector 0)) (tube 1).center
      (Point.weightedRow (vector 1)) (1/500) ((rad 0:ℝ)/(unit:ℝ))
      ((err 0:ℝ)/(unit:ℝ)) ((err 1:ℝ)/(unit:ℝ)) 6
      (10*((Point.value 38 (MidShellPoint.center 0)).radius:ℝ)/(unit:ℝ))
      (((tube 0).directionErrorAt 24 (vector 0) (vector 1):ℝ)/(unit:ℝ)) := by
  have hGuard : (tube 0).WideGuards 24 := WideShellDir16.testTube_guards
  refine (tube 0).affineStep_at_of_grid (m:=500) (L:=6) (by decide) (by decide)
    hGuard ?_ MidShellPoint.Step16.checkedPoint (by decide +kernel) ?_
  · intro q hq
    have hC : Metric.closedBall (Point.weightedRow (MidShellPoint.center 0)) ((rad 0:ℝ)/(unit:ℝ)) ⊆
        Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) := Point.tube_inside_of_check (by decide +kernel)
    have hq' := hC (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]))
    rw [(lanfordWeightedReturn_hasFDerivAt (lanfordUnweight_domain_of_weighted_dist hq')).fderiv]
    exact lanfordReturn_derivative_norm_le_six hq'
  · have hE : (tube 0).directionErrorAt 24 (vector 0) (vector 1) ≤ 23318367898097894949479143306125714823828285223108520 :=
      WideShellDir16.direction_budget
    have hR : (Point.value 38 (tube 0).coeff).radius=29998333454207038962326553633906061687179761237074 := MidShellPoint.Step16.value_radius
    rw [hR]
    exact (add_le_add (le_rfl : (500:ℤ)*_≤_) hE).trans (by decide +kernel)

private theorem step_1 :
    LanfordAffineStep (tube 1).center (Point.weightedRow (vector 1)) (tube 2).center
      (Point.weightedRow (vector 2)) (1/500) ((rad 1:ℝ)/(unit:ℝ))
      ((err 1:ℝ)/(unit:ℝ)) ((err 2:ℝ)/(unit:ℝ)) 6
      (10*((Point.value 36 (MidShellPoint.center 1)).radius:ℝ)/(unit:ℝ))
      (((tube 1).directionErrorAt 24 (vector 1) (vector 2):ℝ)/(unit:ℝ)) := by
  have hGuard : (tube 1).WideGuards 24 := WideShellDir17.testTube_guards
  refine (tube 1).affineStep_at_of_grid (m:=500) (L:=6) (by decide) (by decide)
    hGuard ?_ MidShellPoint.Step17.checkedPoint (by decide +kernel) ?_
  · intro q hq
    have hC : Metric.closedBall (Point.weightedRow (MidShellPoint.center 1)) ((rad 1:ℝ)/(unit:ℝ)) ⊆
        Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) := Point.tube_inside_of_check (by decide +kernel)
    have hq' := hC (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]))
    rw [(lanfordWeightedReturn_hasFDerivAt (lanfordUnweight_domain_of_weighted_dist hq')).fderiv]
    exact lanfordReturn_derivative_norm_le_six hq'
  · have hE : (tube 1).directionErrorAt 24 (vector 1) (vector 2) ≤ 495669645873425992662935346606959598961583783112399000 :=
      WideShellDir17.direction_budget
    have hR : (Point.value 36 (tube 1).coeff).radius=372615588044234668220693865279686015859714088472640 := MidShellPoint.Step17.value_radius
    rw [hR]
    exact (add_le_add (le_rfl : (500:ℤ)*_≤_) hE).trans (by decide +kernel)

private theorem step_2 :
    LanfordAffineStep (tube 2).center (Point.weightedRow (vector 2)) (tube 3).center
      (Point.weightedRow (vector 3)) (1/500) ((rad 2:ℝ)/(unit:ℝ))
      ((err 2:ℝ)/(unit:ℝ)) ((err 3:ℝ)/(unit:ℝ)) 6
      (10*((Point.value 36 (MidShellPoint.center 2)).radius:ℝ)/(unit:ℝ))
      (((tube 2).directionErrorAt 24 (vector 2) (vector 3):ℝ)/(unit:ℝ)) := by
  have hGuard : (tube 2).WideGuards 24 := WideShellDir18.testTube_guards
  refine (tube 2).affineStep_at_of_grid (m:=500) (L:=6) (by decide) (by decide)
    hGuard ?_ MidShellPoint.Step18.checkedPoint (by decide +kernel) ?_
  · intro q hq
    have hC : Metric.closedBall (Point.weightedRow (MidShellPoint.center 2)) ((rad 2:ℝ)/(unit:ℝ)) ⊆
        Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) := Point.tube_inside_of_check (by decide +kernel)
    have hq' := hC (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]))
    rw [(lanfordWeightedReturn_hasFDerivAt (lanfordUnweight_domain_of_weighted_dist hq')).fderiv]
    exact lanfordReturn_derivative_norm_le_six hq'
  · have hE : (tube 2).directionErrorAt 24 (vector 2) (vector 3) ≤ 10747797765286100320099427514175325002611636056886998360 :=
      WideShellDir18.direction_budget
    have hR : (Point.value 36 (tube 2).coeff).radius=372615581587197985634048683807029112479673237602675 := MidShellPoint.Step18.value_radius
    rw [hR]
    exact (add_le_add (le_rfl : (500:ℤ)*_≤_) hE).trans (by decide +kernel)

private theorem step_3 :
    LanfordAffineStep (tube 3).center (Point.weightedRow (vector 3)) (tube 4).center
      (Point.weightedRow (vector 4)) (1/500) ((rad 3:ℝ)/(unit:ℝ))
      ((err 3:ℝ)/(unit:ℝ)) ((err 4:ℝ)/(unit:ℝ)) 6
      (10*((Point.value 34 (MidShellPoint.center 3)).radius:ℝ)/(unit:ℝ))
      (((tube 3).directionErrorAt 24 (vector 3) (vector 4):ℝ)/(unit:ℝ)) := by
  have hGuard : (tube 3).WideGuards 24 := WideShellDir19.testTube_guards
  refine (tube 3).affineStep_at_of_grid (m:=500) (L:=6) (by decide) (by decide)
    hGuard ?_ MidShellPoint.Step19.checkedPoint (by decide +kernel) ?_
  · intro q hq
    have hC : Metric.closedBall (Point.weightedRow (MidShellPoint.center 3)) ((rad 3:ℝ)/(unit:ℝ)) ⊆
        Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) := Point.tube_inside_of_check (by decide +kernel)
    have hq' := hC (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]))
    rw [(lanfordWeightedReturn_hasFDerivAt (lanfordUnweight_domain_of_weighted_dist hq')).fderiv]
    exact lanfordReturn_derivative_norm_le_six hq'
  · have hE : (tube 3).directionErrorAt 24 (vector 3) (vector 4) ≤ 234066793607969231673061781873442008565524602885011602550 :=
      WideShellDir19.direction_budget
    have hR : (Point.value 34 (tube 3).coeff).radius=4762254123331628739287141218694748042611572960694344 := MidShellPoint.Step19.value_radius
    rw [hR]
    exact (add_le_add (le_rfl : (500:ℤ)*_≤_) hE).trans (by decide +kernel)

private theorem step_4 :
    LanfordAffineStep (tube 4).center (Point.weightedRow (vector 4)) (tube 5).center
      (Point.weightedRow (vector 5)) (1/500) ((rad 4:ℝ)/(unit:ℝ))
      ((err 4:ℝ)/(unit:ℝ)) ((err 5:ℝ)/(unit:ℝ)) 6
      (10*((Point.value 34 (MidShellPoint.center 4)).radius:ℝ)/(unit:ℝ))
      (((tube 4).directionErrorAt 24 (vector 4) (vector 5):ℝ)/(unit:ℝ)) := by
  have hGuard : (tube 4).WideGuards 24 := WideShellDir20.testTube_guards
  refine (tube 4).affineStep_at_of_grid (m:=500) (L:=6) (by decide) (by decide)
    hGuard ?_ MidShellPoint.Step20.checkedPoint (by decide +kernel) ?_
  · intro q hq
    have hC : Metric.closedBall (Point.weightedRow (MidShellPoint.center 4)) ((rad 4:ℝ)/(unit:ℝ)) ⊆
        Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) := Point.tube_inside_of_check (by decide +kernel)
    have hq' := hC (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]))
    rw [(lanfordWeightedReturn_hasFDerivAt (lanfordUnweight_domain_of_weighted_dist hq')).fderiv]
    exact lanfordReturn_derivative_norm_le_six hq'
  · have hE : (tube 4).directionErrorAt 24 (vector 4) (vector 5) ≤ 5102453961509434606209154930146127948181308202891353940580 :=
      WideShellDir20.direction_budget
    have hR : (Point.value 34 (tube 4).coeff).radius=4762252604026970310894583934328290383890131941293799 := MidShellPoint.Step20.value_radius
    rw [hR]
    exact (add_le_add (le_rfl : (500:ℤ)*_≤_) hE).trans (by decide +kernel)

private theorem step_5 :
    LanfordAffineStep (tube 5).center (Point.weightedRow (vector 5)) (tube 6).center
      (Point.weightedRow (vector 6)) (1/500) ((rad 5:ℝ)/(unit:ℝ))
      ((err 5:ℝ)/(unit:ℝ)) ((err 6:ℝ)/(unit:ℝ)) 6
      (10*((Point.value 32 (MidShellPoint.center 5)).radius:ℝ)/(unit:ℝ))
      (((tube 5).directionErrorAt 24 (vector 5) (vector 6):ℝ)/(unit:ℝ)) := by
  have hGuard : (tube 5).WideGuards 24 := WideShellDir21.testTube_guards
  refine (tube 5).affineStep_at_of_grid (m:=500) (L:=6) (by decide) (by decide)
    hGuard ?_ MidShellPoint.Step21.checkedPoint (by decide +kernel) ?_
  · intro q hq
    have hC : Metric.closedBall (Point.weightedRow (MidShellPoint.center 5)) ((rad 5:ℝ)/(unit:ℝ)) ⊆
        Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) := Point.tube_inside_of_check (by decide +kernel)
    have hq' := hC (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]))
    rw [(lanfordWeightedReturn_hasFDerivAt (lanfordUnweight_domain_of_weighted_dist hq')).fderiv]
    exact lanfordReturn_derivative_norm_le_six hq'
  · have hE : (tube 5).directionErrorAt 24 (vector 5) (vector 6) ≤ 111256003715114150075134794365962392319707325119340005002490 :=
      WideShellDir21.direction_budget
    have hR : (Point.value 32 (tube 5).coeff).radius=179701579089305629162523724828563359112728111997295095 := MidShellPoint.Step21.value_radius
    rw [hR]
    exact (add_le_add (le_rfl : (500:ℤ)*_≤_) hE).trans (by decide +kernel)

private theorem step_6 :
    LanfordAffineStep (tube 6).center (Point.weightedRow (vector 6)) (tube 7).center
      (Point.weightedRow (vector 7)) (1/500) ((rad 6:ℝ)/(unit:ℝ))
      ((err 6:ℝ)/(unit:ℝ)) ((err 7:ℝ)/(unit:ℝ)) 6
      (10*((Point.value 30 (MidShellPoint.center 6)).radius:ℝ)/(unit:ℝ))
      (((tube 6).directionErrorAt 24 (vector 6) (vector 7):ℝ)/(unit:ℝ)) := by
  have hGuard : (tube 6).WideGuards 24 := WideShellDir22.testTube_guards
  refine (tube 6).affineStep_at_of_grid (m:=500) (L:=6) (by decide) (by decide)
    hGuard ?_ MidShellPoint.Step22.checkedPoint (by decide +kernel) ?_
  · intro q hq
    have hC : Metric.closedBall (Point.weightedRow (MidShellPoint.center 6)) ((rad 6:ℝ)/(unit:ℝ)) ⊆
        Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) := Point.tube_inside_of_check (by decide +kernel)
    have hq' := hC (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]))
    rw [(lanfordWeightedReturn_hasFDerivAt (lanfordUnweight_domain_of_weighted_dist hq')).fderiv]
    exact lanfordReturn_derivative_norm_le_six hq'
  · have hE : (tube 6).directionErrorAt 24 (vector 6) (vector 7) ≤ 2426106706445755598523034070149676633903054719140688789191690 :=
      WideShellDir22.direction_budget
    have hR : (Point.value 30 (tube 6).coeff).radius=3478751196176158090015262549148485217110712611479127451 := MidShellPoint.Step22.value_radius
    rw [hR]
    exact (add_le_add (le_rfl : (500:ℤ)*_≤_) hE).trans (by decide +kernel)

private theorem step_7 :
    LanfordAffineStep (tube 7).center (Point.weightedRow (vector 7)) (tube 8).center
      (Point.weightedRow (vector 8)) (1/500) ((rad 7:ℝ)/(unit:ℝ))
      ((err 7:ℝ)/(unit:ℝ)) ((err 8:ℝ)/(unit:ℝ)) 6
      (10*((Point.value 30 (MidShellPoint.center 7)).radius:ℝ)/(unit:ℝ))
      (((tube 7).directionErrorAt 24 (vector 7) (vector 8):ℝ)/(unit:ℝ)) := by
  have hGuard : (tube 7).WideGuards 24 := WideShellDir23.testTube_guards
  refine (tube 7).affineStep_at_of_grid (m:=500) (L:=6) (by decide) (by decide)
    hGuard ?_ MidShellPoint.Step23.checkedPoint (by decide +kernel) ?_
  · intro q hq
    have hC : Metric.closedBall (Point.weightedRow (MidShellPoint.center 7)) ((rad 7:ℝ)/(unit:ℝ)) ⊆
        Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) := Point.tube_inside_of_check (by decide +kernel)
    have hq' := hC (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]))
    rw [(lanfordWeightedReturn_hasFDerivAt (lanfordUnweight_domain_of_weighted_dist hq')).fderiv]
    exact lanfordReturn_derivative_norm_le_six hq'
  · have hE : (tube 7).directionErrorAt 24 (vector 7) (vector 8) ≤ 52909089701623744245562000066706658012632779319337290183542030 :=
      WideShellDir23.direction_budget
    have hR : (Point.value 30 (tube 7).coeff).radius=3478641672162562494665488321889857122556497868058140324 := MidShellPoint.Step23.value_radius
    rw [hR]
    exact (add_le_add (le_rfl : (500:ℤ)*_≤_) hE).trans (by decide +kernel)

private theorem step_8 :
    LanfordAffineStep (tube 8).center (Point.weightedRow (vector 8)) (tube 9).center
      (Point.weightedRow (vector 9)) (1/500) ((rad 8:ℝ)/(unit:ℝ))
      ((err 8:ℝ)/(unit:ℝ)) ((err 9:ℝ)/(unit:ℝ)) 6
      (10*((Point.value 28 (MidShellPoint.center 8)).radius:ℝ)/(unit:ℝ))
      (((tube 8).directionErrorAt 24 (vector 8) (vector 9):ℝ)/(unit:ℝ)) := by
  have hGuard : (tube 8).WideGuards 24 := WideShellDir24.testTube_guards
  refine (tube 8).affineStep_at_of_grid (m:=500) (L:=6) (by decide) (by decide)
    hGuard ?_ MidShellPoint.Step24.checkedPoint (by decide +kernel) ?_
  · intro q hq
    have hC : Metric.closedBall (Point.weightedRow (MidShellPoint.center 8)) ((rad 8:ℝ)/(unit:ℝ)) ⊆
        Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) := Point.tube_inside_of_check (by decide +kernel)
    have hq' := hC (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]))
    rw [(lanfordWeightedReturn_hasFDerivAt (lanfordUnweight_domain_of_weighted_dist hq')).fderiv]
    exact lanfordReturn_derivative_norm_le_six hq'
  · have hE : (tube 8).directionErrorAt 24 (vector 8) (vector 9) ≤ 1153955364290270628682523532900597944244793950931747796328130780 :=
      WideShellDir24.direction_budget
    have hR : (Point.value 28 (tube 8).coeff).radius=32717679191489160033275514391955581811804683862638047261 := MidShellPoint.Step24.value_radius
    rw [hR]
    exact (add_le_add (le_rfl : (500:ℤ)*_≤_) hE).trans (by decide +kernel)

private theorem step_9 :
    LanfordAffineStep (tube 9).center (Point.weightedRow (vector 9)) (tube 10).center
      (Point.weightedRow (vector 10)) (1/500) ((rad 9:ℝ)/(unit:ℝ))
      ((err 9:ℝ)/(unit:ℝ)) ((err 10:ℝ)/(unit:ℝ)) 6
      (10*((Point.value 28 (MidShellPoint.center 9)).radius:ℝ)/(unit:ℝ))
      (((tube 9).directionErrorAt 24 (vector 9) (vector 10):ℝ)/(unit:ℝ)) := by
  have hGuard : (tube 9).WideGuards 24 := WideShellDir25.testTube_guards
  refine (tube 9).affineStep_at_of_grid (m:=500) (L:=6) (by decide) (by decide)
    hGuard ?_ MidShellPoint.Step25.checkedPoint (by decide +kernel) ?_
  · intro q hq
    have hC : Metric.closedBall (Point.weightedRow (MidShellPoint.center 9)) ((rad 9:ℝ)/(unit:ℝ)) ⊆
        Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) := Point.tube_inside_of_check (by decide +kernel)
    have hq' := hC (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]))
    rw [(lanfordWeightedReturn_hasFDerivAt (lanfordUnweight_domain_of_weighted_dist hq')).fderiv]
    exact lanfordReturn_derivative_norm_le_six hq'
  · have hE : (tube 9).directionErrorAt 24 (vector 9) (vector 10) ≤ 25170469749560638124154748568769482815586079248157733741914565220 :=
      WideShellDir25.direction_budget
    have hR : (Point.value 28 (tube 9).coeff).radius=32695435058145882490627511868613383233876834512430159535 := MidShellPoint.Step25.value_radius
    rw [hR]
    exact (add_le_add (le_rfl : (500:ℤ)*_≤_) hE).trans (by decide +kernel)

private theorem step_10 :
    LanfordAffineStep (tube 10).center (Point.weightedRow (vector 10)) (tube 11).center
      (Point.weightedRow (vector 11)) (1/500) ((rad 10:ℝ)/(unit:ℝ))
      ((err 10:ℝ)/(unit:ℝ)) ((err 11:ℝ)/(unit:ℝ)) 6
      (10*((Point.value 26 (MidShellPoint.center 10)).radius:ℝ)/(unit:ℝ))
      (((tube 10).directionErrorAt 24 (vector 10) (vector 11):ℝ)/(unit:ℝ)) := by
  have hGuard : (tube 10).WideGuards 24 := WideShellDir26.testTube_guards
  refine (tube 10).affineStep_at_of_grid (m:=500) (L:=6) (by decide) (by decide)
    hGuard ?_ MidShellPoint.Step26.checkedPoint (by decide +kernel) ?_
  · intro q hq
    have hC : Metric.closedBall (Point.weightedRow (MidShellPoint.center 10)) ((rad 10:ℝ)/(unit:ℝ)) ⊆
        Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) := Point.tube_inside_of_check (by decide +kernel)
    have hq' := hC (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]))
    rw [(lanfordWeightedReturn_hasFDerivAt (lanfordUnweight_domain_of_weighted_dist hq')).fderiv]
    exact lanfordReturn_derivative_norm_le_six hq'
  · have hE : (tube 10).directionErrorAt 24 (vector 10) (vector 11) ≤ 549069579205356510792475392640466473776423010397611828321082606390 :=
      WideShellDir26.direction_budget
    have hR : (Point.value 26 (tube 10).coeff).radius=924008102978694520151271449583251834729710831328699955126 := MidShellPoint.Step26.value_radius
    rw [hR]
    exact (add_le_add (le_rfl : (500:ℤ)*_≤_) hE).trans (by decide +kernel)

private theorem step_11 :
    LanfordAffineStep (tube 11).center (Point.weightedRow (vector 11)) (tube 12).center
      (Point.weightedRow (vector 12)) (1/500) ((rad 11:ℝ)/(unit:ℝ))
      ((err 11:ℝ)/(unit:ℝ)) ((err 12:ℝ)/(unit:ℝ)) 6
      (10*((Point.value 24 (MidShellPoint.center 11)).radius:ℝ)/(unit:ℝ))
      (((tube 11).directionErrorAt 24 (vector 11) (vector 12):ℝ)/(unit:ℝ)) := by
  have hGuard : (tube 11).WideGuards 24 := WideShellDir27.testTube_guards
  refine (tube 11).affineStep_at_of_grid (m:=500) (L:=6) (by decide) (by decide)
    hGuard ?_ MidShellPoint.Step27.checkedPoint (by decide +kernel) ?_
  · intro q hq
    exact WideShellDir27.testTube.opNorm_le_at hq hGuard (by decide) WideShellDir27.testTube_columns
  · have hE : (tube 11).directionErrorAt 24 (vector 11) (vector 12) ≤ 11975784905343111995789446129480995138290540956189344508733245604120 :=
      WideShellDir27.direction_budget
    have hR : (Point.value 24 (tube 11).coeff).radius=24314327245579409593714406275713600723840690526770362834591 := MidShellPoint.Step27.value_radius
    rw [hR]
    exact (add_le_add (le_rfl : (500:ℤ)*_≤_) hE).trans (by decide +kernel)

private theorem step_12 :
    LanfordAffineStep (tube 12).center (Point.weightedRow (vector 12)) (tube 13).center
      (Point.weightedRow (vector 13)) (1/500) ((rad 12:ℝ)/(unit:ℝ))
      ((err 12:ℝ)/(unit:ℝ)) ((err 13:ℝ)/(unit:ℝ)) 6
      (10*((Point.value 24 (MidShellPoint.center 12)).radius:ℝ)/(unit:ℝ))
      (((tube 12).directionErrorAt 24 (vector 12) (vector 13):ℝ)/(unit:ℝ)) := by
  have hGuard : (tube 12).WideGuards 24 := WideShellDir28.testTube_guards
  refine (tube 12).affineStep_at_of_grid (m:=500) (L:=6) (by decide) (by decide)
    hGuard ?_ MidShellPoint.Step28.checkedPoint (by decide +kernel) ?_
  · intro q hq
    exact WideShellDir28.testTube.opNorm_le_at hq hGuard (by decide) WideShellDir28.testTube_columns
  · have hE : (tube 12).directionErrorAt 24 (vector 12) (vector 13) ≤ 260870738404565801832979272210713041059546231226407921381205220418090 :=
      WideShellDir28.direction_budget
    have hR : (Point.value 24 (tube 12).coeff).radius=23027104881872144090998304554867169793462772589872416373338 := MidShellPoint.Step28.value_radius
    rw [hR]
    exact (add_le_add (le_rfl : (500:ℤ)*_≤_) hE).trans (by decide +kernel)

private theorem step_13 :
    LanfordAffineStep (tube 13).center (Point.weightedRow (vector 13)) (tube 14).center
      (Point.weightedRow (vector 14)) (1/500) ((rad 13:ℝ)/(unit:ℝ))
      ((err 13:ℝ)/(unit:ℝ)) ((err 14:ℝ)/(unit:ℝ)) 6
      (10*((Point.value 22 (MidShellPoint.center 13)).radius:ℝ)/(unit:ℝ))
      (((tube 13).directionErrorAt 24 (vector 13) (vector 14):ℝ)/(unit:ℝ)) := by
  have hGuard : (tube 13).WideGuards 24 := WideShellDir29.testTube_guards
  refine (tube 13).affineStep_at_of_grid (m:=500) (L:=6) (by decide) (by decide)
    hGuard ?_ MidShellPoint.Step29.checkedPoint (by decide +kernel) ?_
  · intro q hq
    exact WideShellDir29.testTube.opNorm_le_at hq hGuard (by decide) WideShellDir29.testTube_columns
  · have hE : (tube 13).directionErrorAt 24 (vector 13) (vector 14) ≤ 5644359871603206115757206936208536400719687163745633360343634000352870 :=
      WideShellDir29.direction_budget
    have hR : (Point.value 22 (tube 13).coeff).radius=245520258758035810377726910817327714099657591533042123288519 := MidShellPoint.Step29.value_radius
    rw [hR]
    exact (add_le_add (le_rfl : (500:ℤ)*_≤_) hE).trans (by decide +kernel)

private theorem step_14 :
    LanfordAffineStep (tube 14).center (Point.weightedRow (vector 14)) (tube 15).center
      (Point.weightedRow (vector 15)) (1/500) ((rad 14:ℝ)/(unit:ℝ))
      ((err 14:ℝ)/(unit:ℝ)) ((err 15:ℝ)/(unit:ℝ)) 6
      (10*((Point.value 20 (MidShellPoint.center 14)).radius:ℝ)/(unit:ℝ))
      (((tube 14).directionErrorAt 24 (vector 14) (vector 15):ℝ)/(unit:ℝ)) := by
  have hGuard : (tube 14).WideGuards 24 := WideShellDir30.testTube_guards
  refine (tube 14).affineStep_at_of_grid (m:=500) (L:=6) (by decide) (by decide)
    hGuard ?_ MidShellPoint.Step30.checkedPoint (by decide +kernel) ?_
  · intro q hq
    exact WideShellDir30.testTube.opNorm_le_at hq hGuard (by decide) WideShellDir30.testTube_columns
  · have hE : (tube 14).directionErrorAt 24 (vector 14) (vector 15) ≤ 118311742952891550727578934364557656903704418442103380820362253074362610 :=
      WideShellDir30.direction_budget
    have hR : (Point.value 20 (tube 14).coeff).radius=1057186110064924879995786500716207318878304479281692245587484 := MidShellPoint.Step30.value_radius
    rw [hR]
    exact (add_le_add (le_rfl : (500:ℤ)*_≤_) hE).trans (by decide +kernel)

private theorem step_15 :
    LanfordAffineStep (tube 15).center (Point.weightedRow (vector 15)) (tube 16).center
      (Point.weightedRow (vector 16)) (1/500) ((rad 15:ℝ)/(unit:ℝ))
      ((err 15:ℝ)/(unit:ℝ)) ((err 16:ℝ)/(unit:ℝ)) 6
      (10*((Point.value 18 (MidShellPoint.center 15)).radius:ℝ)/(unit:ℝ))
      (((tube 15).directionErrorAt 24 (vector 15) (vector 16):ℝ)/(unit:ℝ)) := by
  have hGuard : (tube 15).WideGuards 24 := WideShellDir31.testTube_guards
  refine (tube 15).affineStep_at_of_grid (m:=500) (L:=6) (by decide) (by decide)
    hGuard ?_ MidShellPoint.Step31.checkedPoint (by decide +kernel) ?_
  · intro q hq
    exact WideShellDir31.testTube.opNorm_le_at hq hGuard (by decide) WideShellDir31.testTube_columns
  · have hE : (tube 15).directionErrorAt 24 (vector 15) (vector 16) ≤ 2172458746849414502962979876900515170432785577731463426915545445487074750 :=
      WideShellDir31.direction_budget
    have hR : (Point.value 18 (tube 15).coeff).radius=650587819170062761261851810786081797453128072150423764628941 := MidShellPoint.Step31.value_radius
    rw [hR]
    exact (add_le_add (le_rfl : (500:ℤ)*_≤_) hE).trans (by decide +kernel)

private theorem wide_entry {p : WienerCoeffs} (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000)) (hN : lanfordWeightedNewton p=p)
    (x : ℝ) (hx : |x| ≤ (1:ℝ)/500) :
    ‖g.orbit 16 ((11:ℝ)/50+x)-((tube 0).center+x • Point.weightedRow (vector 0))‖≤(err 0:ℝ)/(unit:ℝ) := by
  have hC : (tube 0).center=Point.weightedRow (MidShellPoint.center 0) := rfl
  have hV : vector 0=MidShellPoint.vector 0 := by decide +kernel
  rw [hC,hV]
  have h := g.affine_shell_seed16_of_rounding hp hN (s:=(11:ℝ)/50) (T:=(1:ℝ)/500)
    (by norm_num) (by norm_num [lanfordDepth32High])
    MidShellPoint.mid_shell_center_round MidShellPoint.mid_shell_vector_round x hx
  refine h.trans ?_
  norm_num [err,errors,unit]

set_option maxRecDepth 16000 in
theorem wider_terminal_test : (tube 16).RawFourNegative := by
  constructor <;> decide +kernel

set_option maxRecDepth 16000 in
theorem wider_terminal_bound : 100*(tube 16).rawFourBall.headUpper < -6*unit := by
  decide +kernel

theorem wider_terminal_raw_strict {q : WienerCoeffs} (hq : (tube 16).Contains q) :
    ((lanfordRealCoeffMap q)^[4]) 0 < -(6:ℝ)/100 := by
  have h := (tube 16).rawFour_range hq wider_terminal_test
  have hh : (100:ℝ)*((tube 16).rawFourBall.headUpper:ℝ) < -6*(unit:ℝ) := by
    exact_mod_cast wider_terminal_bound
  exact h.2.trans_lt ((div_lt_iff₀ unitR_pos).2 (by linarith only [hh]))

/-- A complete wider cell, with exactly the same rounded point orbit
as the midpoint cell and wider cap-24 direction tubes. -/
theorem wider_shell_replay : WorkingShellReplay (11/50) (1/500) tube vector
    (fun j => (err j:ℝ)/(unit:ℝ)) 24 := by
  refine ⟨by norm_num,by norm_num [lanfordDepth32High],wide_entry,?_,?_,?_,?_,?_⟩
  · intro j hj
    interval_cases j
    · exact ⟨_,_,_,step_0⟩
    · exact ⟨_,_,_,step_1⟩
    · exact ⟨_,_,_,step_2⟩
    · exact ⟨_,_,_,step_3⟩
    · exact ⟨_,_,_,step_4⟩
    · exact ⟨_,_,_,step_5⟩
    · exact ⟨_,_,_,step_6⟩
    · exact ⟨_,_,_,step_7⟩
    · exact ⟨_,_,_,step_8⟩
    · exact ⟨_,_,_,step_9⟩
    · exact ⟨_,_,_,step_10⟩
    · exact ⟨_,_,_,step_11⟩
    · exact ⟨_,_,_,step_12⟩
    · exact ⟨_,_,_,step_13⟩
    · exact ⟨_,_,_,step_14⟩
    · exact ⟨_,_,_,step_15⟩
  · intro j hj
    interval_cases j
    · exact WideShellDir16.testTube_guards
    · exact WideShellDir17.testTube_guards
    · exact WideShellDir18.testTube_guards
    · exact WideShellDir19.testTube_guards
    · exact WideShellDir20.testTube_guards
    · exact WideShellDir21.testTube_guards
    · exact WideShellDir22.testTube_guards
    · exact WideShellDir23.testTube_guards
    · exact WideShellDir24.testTube_guards
    · exact WideShellDir25.testTube_guards
    · exact WideShellDir26.testTube_guards
    · exact WideShellDir27.testTube_guards
    · exact WideShellDir28.testTube_guards
    · exact WideShellDir29.testTube_guards
    · exact WideShellDir30.testTube_guards
    · exact WideShellDir31.testTube_guards
  · intro j hj
    interval_cases j <;> decide +kernel
  · have hv := Ball.weightedSize_sound (Ball.exact_sound (vector 16))
    change ‖Point.weightedRow (vector 16)‖≤_ at hv
    have hW : (Ball.exact (vector 16)).weightedSize+500*err 16≤500*rad 16 := by decide +kernel
    have hR : ((Ball.exact (vector 16)).weightedSize:ℝ)+500*(err 16:ℝ)≤500*(rad 16:ℝ) := by exact_mod_cast hW
    dsimp only [tube]
    rw [show (unit:ℝ)=(10:ℝ)^72 by norm_num [unit]] at hv ⊢
    norm_num at hv ⊢
    linarith only [hv,hR]
  · exact wider_terminal_test

theorem wider_shell_physical_exclusion :
    ∃ (lam : ℝ) (A : ℝ → ℝ),
      (4669201609101:ℝ)/10^12 ≤ lam ∧ lam ≤ (4669201609105:ℝ)/10^12 ∧
      ∀ᶠ eps in 𝓝[>] (0:ℝ), ∃ pStar ∈ Set.Ioo (0:ℝ) 1, ∃ (f : ℝ → ℝ) (critical cutoff : ℝ),
        AppendixAShape f critical cutoff ∧
        ∀ᶠ n : ℕ in atTop, ∀ d : ℝ, |d|=1 → ∀ z∈Set.Icc ((11:ℝ)/50-1/500) ((11:ℝ)/50+1/500),
          let p := physicalParameter pStar eps (d*A z*((Real.sqrt lam)⁻¹)^n)
          p∈Set.Ioo 0 1 ∧ ¬ Function.IsPeriodicPt (fun x => p*f x) (2^(n+34)) critical :=
  wider_shell_replay.physical_exclusion

#print axioms wider_terminal_raw_strict
#print axioms wider_shell_replay
#print axioms wider_shell_physical_exclusion

end FeigenbaumTangency.LanfordGrid.WideShell
