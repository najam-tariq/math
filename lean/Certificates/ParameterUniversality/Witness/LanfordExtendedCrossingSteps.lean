import Witness.LanfordExtendedCrossingData
import Witness.LanfordExtendedCrossingDir20
import Witness.LanfordExtendedCrossingDir21
import Witness.LanfordExtendedCrossingDir22
import Witness.LanfordExtendedCrossingDir23
import Witness.LanfordExtendedCrossingDir24
import Witness.LanfordExtendedCrossingDir25
import Witness.LanfordExtendedCrossingDir26
import Witness.LanfordExtendedCrossingDir27
import Witness.LanfordExtendedCrossingDir28
import Witness.LanfordExtendedCrossingDir29
import Witness.LanfordExtendedCrossingDir30
import Witness.LanfordExtendedCrossingDir31

namespace FeigenbaumTangency.LanfordGrid.ExtendedCrossing
open Set
noncomputable section

private theorem step_0 :
    ∃ E : ℝ, (∀ q, (tube 0).Contains q →
        LanfordForwardDomain (lanfordUnweight q) ∧
        ‖fderiv ℝ lanfordWeightedReturn q‖≤6 ∧
        ‖fderiv ℝ lanfordWeightedReturn q (Point.weightedRow (vector 0))-
          Point.weightedRow (vector 1)‖≤E) ∧
      6*((err 0:ℝ)/(unit:ℝ))+E≤((err 1:ℝ)/(unit:ℝ)) := by
  have hG : (tube 0).WideGuards 24 := ExtendedCrossingDir20.testTube_guards
  have hNum : (tube 0).directionErrorAt 24 (vector 0) (vector 1)≤6804492017062133221782558729414747559400738485148633909790 :=
    ExtendedCrossingDir20.direction_budget
  refine ⟨(6804492017062133221782558729414747559400738485148633909790:ℝ)/(unit:ℝ),fun q hq => ⟨(tube 0).domain_at hq hG,?_,?_⟩,?_⟩
  · have hI : Metric.closedBall (Point.weightedRow (Depth32.Path.middle.row 12))
        (((tube 0).error:ℝ)/(unit:ℝ)) ⊆ Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) :=
      Point.tube_inside_of_check (by decide +kernel)
    have hq' := hI (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]))
    rw [(lanfordWeightedReturn_hasFDerivAt (lanfordUnweight_domain_of_weighted_dist hq')).fderiv]
    exact lanfordReturn_derivative_norm_le_six hq'
  · exact ((tube 0).directionErrorAt_sound hq hG (vector 0) (vector 1)).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast hNum) unitR_pos.le)
  · rw [←mul_div_assoc,←add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (show
      6*err 0+6804492017062133221782558729414747559400738485148633909790≤err 1 by decide +kernel)) unitR_pos.le

private theorem step_1 :
    ∃ E : ℝ, (∀ q, (tube 1).Contains q →
        LanfordForwardDomain (lanfordUnweight q) ∧
        ‖fderiv ℝ lanfordWeightedReturn q‖≤6 ∧
        ‖fderiv ℝ lanfordWeightedReturn q (Point.weightedRow (vector 1))-
          Point.weightedRow (vector 2)‖≤E) ∧
      6*((err 1:ℝ)/(unit:ℝ))+E≤((err 2:ℝ)/(unit:ℝ)) := by
  have hG : (tube 1).WideGuards 24 := ExtendedCrossingDir21.testTube_guards
  have hNum : (tube 1).directionErrorAt 24 (vector 1) (vector 2)≤148378262883132960988215966904149530206165032524413264310260 :=
    ExtendedCrossingDir21.direction_budget
  refine ⟨(148378262883132960988215966904149530206165032524413264310260:ℝ)/(unit:ℝ),fun q hq => ⟨(tube 1).domain_at hq hG,?_,?_⟩,?_⟩
  · have hI : Metric.closedBall (Point.weightedRow (Depth32.Path.middle.row 13))
        (((tube 1).error:ℝ)/(unit:ℝ)) ⊆ Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) :=
      Point.tube_inside_of_check (by decide +kernel)
    have hq' := hI (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]))
    rw [(lanfordWeightedReturn_hasFDerivAt (lanfordUnweight_domain_of_weighted_dist hq')).fderiv]
    exact lanfordReturn_derivative_norm_le_six hq'
  · exact ((tube 1).directionErrorAt_sound hq hG (vector 1) (vector 2)).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast hNum) unitR_pos.le)
  · rw [←mul_div_assoc,←add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (show
      6*err 1+148378262883132960988215966904149530206165032524413264310260≤err 2 by decide +kernel)) unitR_pos.le

private theorem step_2 :
    ∃ E : ℝ, (∀ q, (tube 2).Contains q →
        LanfordForwardDomain (lanfordUnweight q) ∧
        ‖fderiv ℝ lanfordWeightedReturn q‖≤6 ∧
        ‖fderiv ℝ lanfordWeightedReturn q (Point.weightedRow (vector 2))-
          Point.weightedRow (vector 3)‖≤E) ∧
      6*((err 2:ℝ)/(unit:ℝ))+E≤((err 3:ℝ)/(unit:ℝ)) := by
  have hG : (tube 2).WideGuards 24 := ExtendedCrossingDir22.testTube_guards
  have hNum : (tube 2).directionErrorAt 24 (vector 2) (vector 3)≤3235855639839058826141227966887446510212171380654415816200550 :=
    ExtendedCrossingDir22.direction_budget
  refine ⟨(3235855639839058826141227966887446510212171380654415816200550:ℝ)/(unit:ℝ),fun q hq => ⟨(tube 2).domain_at hq hG,?_,?_⟩,?_⟩
  · have hI : Metric.closedBall (Point.weightedRow (Depth32.Path.middle.row 14))
        (((tube 2).error:ℝ)/(unit:ℝ)) ⊆ Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) :=
      Point.tube_inside_of_check (by decide +kernel)
    have hq' := hI (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]))
    rw [(lanfordWeightedReturn_hasFDerivAt (lanfordUnweight_domain_of_weighted_dist hq')).fderiv]
    exact lanfordReturn_derivative_norm_le_six hq'
  · exact ((tube 2).directionErrorAt_sound hq hG (vector 2) (vector 3)).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast hNum) unitR_pos.le)
  · rw [←mul_div_assoc,←add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (show
      6*err 2+3235855639839058826141227966887446510212171380654415816200550≤err 3 by decide +kernel)) unitR_pos.le

private theorem step_3 :
    ∃ E : ℝ, (∀ q, (tube 3).Contains q →
        LanfordForwardDomain (lanfordUnweight q) ∧
        ‖fderiv ℝ lanfordWeightedReturn q‖≤6 ∧
        ‖fderiv ℝ lanfordWeightedReturn q (Point.weightedRow (vector 3))-
          Point.weightedRow (vector 4)‖≤E) ∧
      6*((err 3:ℝ)/(unit:ℝ))+E≤((err 4:ℝ)/(unit:ℝ)) := by
  have hG : (tube 3).WideGuards 24 := ExtendedCrossingDir23.testTube_guards
  have hNum : (tube 3).directionErrorAt 24 (vector 3) (vector 4)≤70574775931767250278328134760013828225149322023128098713859740 :=
    ExtendedCrossingDir23.direction_budget
  refine ⟨(70574775931767250278328134760013828225149322023128098713859740:ℝ)/(unit:ℝ),fun q hq => ⟨(tube 3).domain_at hq hG,?_,?_⟩,?_⟩
  · have hI : Metric.closedBall (Point.weightedRow (Depth32.Path.middle.row 15))
        (((tube 3).error:ℝ)/(unit:ℝ)) ⊆ Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) :=
      Point.tube_inside_of_check (by decide +kernel)
    have hq' := hI (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]))
    rw [(lanfordWeightedReturn_hasFDerivAt (lanfordUnweight_domain_of_weighted_dist hq')).fderiv]
    exact lanfordReturn_derivative_norm_le_six hq'
  · exact ((tube 3).directionErrorAt_sound hq hG (vector 3) (vector 4)).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast hNum) unitR_pos.le)
  · rw [←mul_div_assoc,←add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (show
      6*err 3+70574775931767250278328134760013828225149322023128098713859740≤err 4 by decide +kernel)) unitR_pos.le

private theorem step_4 :
    ∃ E : ℝ, (∀ q, (tube 4).Contains q →
        LanfordForwardDomain (lanfordUnweight q) ∧
        ‖fderiv ℝ lanfordWeightedReturn q‖≤6 ∧
        ‖fderiv ℝ lanfordWeightedReturn q (Point.weightedRow (vector 4))-
          Point.weightedRow (vector 5)‖≤E) ∧
      6*((err 4:ℝ)/(unit:ℝ))+E≤((err 5:ℝ)/(unit:ℝ)) := by
  have hG : (tube 4).WideGuards 24 := ExtendedCrossingDir24.testTube_guards
  have hNum : (tube 4).directionErrorAt 24 (vector 4) (vector 5)≤1539422771193821559043926781298500051702633591081875828778094730 :=
    ExtendedCrossingDir24.direction_budget
  refine ⟨(1539422771193821559043926781298500051702633591081875828778094730:ℝ)/(unit:ℝ),fun q hq => ⟨(tube 4).domain_at hq hG,?_,?_⟩,?_⟩
  · have hI : Metric.closedBall (Point.weightedRow (Depth32.Path.middle.row 16))
        (((tube 4).error:ℝ)/(unit:ℝ)) ⊆ Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) :=
      Point.tube_inside_of_check (by decide +kernel)
    have hq' := hI (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]))
    rw [(lanfordWeightedReturn_hasFDerivAt (lanfordUnweight_domain_of_weighted_dist hq')).fderiv]
    exact lanfordReturn_derivative_norm_le_six hq'
  · exact ((tube 4).directionErrorAt_sound hq hG (vector 4) (vector 5)).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast hNum) unitR_pos.le)
  · rw [←mul_div_assoc,←add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (show
      6*err 4+1539422771193821559043926781298500051702633591081875828778094730≤err 5 by decide +kernel)) unitR_pos.le

private theorem step_5 :
    ∃ E : ℝ, (∀ q, (tube 5).Contains q →
        LanfordForwardDomain (lanfordUnweight q) ∧
        ‖fderiv ℝ lanfordWeightedReturn q‖≤6 ∧
        ‖fderiv ℝ lanfordWeightedReturn q (Point.weightedRow (vector 5))-
          Point.weightedRow (vector 6)‖≤E) ∧
      6*((err 5:ℝ)/(unit:ℝ))+E≤((err 6:ℝ)/(unit:ℝ)) := by
  have hG : (tube 5).WideGuards 24 := ExtendedCrossingDir25.testTube_guards
  have hNum : (tube 5).directionErrorAt 24 (vector 5) (vector 6)≤33582850773377996740397994021716050108740584902760422952558281900 :=
    ExtendedCrossingDir25.direction_budget
  refine ⟨(33582850773377996740397994021716050108740584902760422952558281900:ℝ)/(unit:ℝ),fun q hq => ⟨(tube 5).domain_at hq hG,?_,?_⟩,?_⟩
  · have hI : Metric.closedBall (Point.weightedRow (Depth32.Path.middle.row 17))
        (((tube 5).error:ℝ)/(unit:ℝ)) ⊆ Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) :=
      Point.tube_inside_of_check (by decide +kernel)
    have hq' := hI (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]))
    rw [(lanfordWeightedReturn_hasFDerivAt (lanfordUnweight_domain_of_weighted_dist hq')).fderiv]
    exact lanfordReturn_derivative_norm_le_six hq'
  · exact ((tube 5).directionErrorAt_sound hq hG (vector 5) (vector 6)).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast hNum) unitR_pos.le)
  · rw [←mul_div_assoc,←add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (show
      6*err 5+33582850773377996740397994021716050108740584902760422952558281900≤err 6 by decide +kernel)) unitR_pos.le

private theorem step_6 :
    ∃ E : ℝ, (∀ q, (tube 6).Contains q →
        LanfordForwardDomain (lanfordUnweight q) ∧
        ‖fderiv ℝ lanfordWeightedReturn q‖≤6 ∧
        ‖fderiv ℝ lanfordWeightedReturn q (Point.weightedRow (vector 6))-
          Point.weightedRow (vector 7)‖≤E) ∧
      6*((err 6:ℝ)/(unit:ℝ))+E≤((err 7:ℝ)/(unit:ℝ)) := by
  have hG : (tube 6).WideGuards 24 := ExtendedCrossingDir26.testTube_guards
  have hNum : (tube 6).directionErrorAt 24 (vector 6) (vector 7)≤732651567948425921267903087676982309410547286965235203492376813730 :=
    ExtendedCrossingDir26.direction_budget
  refine ⟨(732651567948425921267903087676982309410547286965235203492376813730:ℝ)/(unit:ℝ),fun q hq => ⟨(tube 6).domain_at hq hG,?_,?_⟩,?_⟩
  · have hI : Metric.closedBall (Point.weightedRow (Depth32.Path.middle.row 18))
        (((tube 6).error:ℝ)/(unit:ℝ)) ⊆ Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) :=
      Point.tube_inside_of_check (by decide +kernel)
    have hq' := hI (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]))
    rw [(lanfordWeightedReturn_hasFDerivAt (lanfordUnweight_domain_of_weighted_dist hq')).fderiv]
    exact lanfordReturn_derivative_norm_le_six hq'
  · exact ((tube 6).directionErrorAt_sound hq hG (vector 6) (vector 7)).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast hNum) unitR_pos.le)
  · rw [←mul_div_assoc,←add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (show
      6*err 6+732651567948425921267903087676982309410547286965235203492376813730≤err 7 by decide +kernel)) unitR_pos.le

private theorem step_7 :
    ∃ E : ℝ, (∀ q, (tube 7).Contains q →
        LanfordForwardDomain (lanfordUnweight q) ∧
        ‖fderiv ℝ lanfordWeightedReturn q‖≤6 ∧
        ‖fderiv ℝ lanfordWeightedReturn q (Point.weightedRow (vector 7))-
          Point.weightedRow (vector 8)‖≤E) ∧
      6*((err 7:ℝ)/(unit:ℝ))+E≤((err 8:ℝ)/(unit:ℝ)) := by
  have hG : (tube 7).WideGuards 24 := ExtendedCrossingDir27.testTube_guards
  have hNum : (tube 7).directionErrorAt 24 (vector 7) (vector 8)≤15976870400262710267362255390014379889433228841833195758616959157000 :=
    ExtendedCrossingDir27.direction_budget
  refine ⟨(15976870400262710267362255390014379889433228841833195758616959157000:ℝ)/(unit:ℝ),fun q hq => ⟨(tube 7).domain_at hq hG,?_,?_⟩,?_⟩
  · exact (tube 7).opNorm_le_at hq hG (by decide) ExtendedCrossingDir27.testTube_columns
  · exact ((tube 7).directionErrorAt_sound hq hG (vector 7) (vector 8)).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast hNum) unitR_pos.le)
  · rw [←mul_div_assoc,←add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (show
      6*err 7+15976870400262710267362255390014379889433228841833195758616959157000≤err 8 by decide +kernel)) unitR_pos.le

private theorem step_8 :
    ∃ E : ℝ, (∀ q, (tube 8).Contains q →
        LanfordForwardDomain (lanfordUnweight q) ∧
        ‖fderiv ℝ lanfordWeightedReturn q‖≤6 ∧
        ‖fderiv ℝ lanfordWeightedReturn q (Point.weightedRow (vector 8))-
          Point.weightedRow (vector 9)‖≤E) ∧
      6*((err 8:ℝ)/(unit:ℝ))+E≤((err 9:ℝ)/(unit:ℝ)) := by
  have hG : (tube 8).WideGuards 24 := ExtendedCrossingDir28.testTube_guards
  have hNum : (tube 8).directionErrorAt 24 (vector 8) (vector 9)≤347425959204117170012903543284470778506326161483132713359285322383400 :=
    ExtendedCrossingDir28.direction_budget
  refine ⟨(347425959204117170012903543284470778506326161483132713359285322383400:ℝ)/(unit:ℝ),fun q hq => ⟨(tube 8).domain_at hq hG,?_,?_⟩,?_⟩
  · exact (tube 8).opNorm_le_at hq hG (by decide) ExtendedCrossingDir28.testTube_columns
  · exact ((tube 8).directionErrorAt_sound hq hG (vector 8) (vector 9)).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast hNum) unitR_pos.le)
  · rw [←mul_div_assoc,←add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (show
      6*err 8+347425959204117170012903543284470778506326161483132713359285322383400≤err 9 by decide +kernel)) unitR_pos.le

private theorem step_9 :
    ∃ E : ℝ, (∀ q, (tube 9).Contains q →
        LanfordForwardDomain (lanfordUnweight q) ∧
        ‖fderiv ℝ lanfordWeightedReturn q‖≤6 ∧
        ‖fderiv ℝ lanfordWeightedReturn q (Point.weightedRow (vector 9))-
          Point.weightedRow (vector 10)‖≤E) ∧
      6*((err 9:ℝ)/(unit:ℝ))+E≤((err 10:ℝ)/(unit:ℝ)) := by
  have hG : (tube 9).WideGuards 24 := ExtendedCrossingDir29.testTube_guards
  have hNum : (tube 9).directionErrorAt 24 (vector 9) (vector 10)≤7449436539674795554218057741731234329364344304218349828689819978582640 :=
    ExtendedCrossingDir29.direction_budget
  refine ⟨(7449436539674795554218057741731234329364344304218349828689819978582640:ℝ)/(unit:ℝ),fun q hq => ⟨(tube 9).domain_at hq hG,?_,?_⟩,?_⟩
  · exact (tube 9).opNorm_le_at hq hG (by decide) ExtendedCrossingDir29.testTube_columns
  · exact ((tube 9).directionErrorAt_sound hq hG (vector 9) (vector 10)).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast hNum) unitR_pos.le)
  · rw [←mul_div_assoc,←add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (show
      6*err 9+7449436539674795554218057741731234329364344304218349828689819978582640≤err 10 by decide +kernel)) unitR_pos.le

private theorem step_10 :
    ∃ E : ℝ, (∀ q, (tube 10).Contains q →
        LanfordForwardDomain (lanfordUnweight q) ∧
        ‖fderiv ℝ lanfordWeightedReturn q‖≤6 ∧
        ‖fderiv ℝ lanfordWeightedReturn q (Point.weightedRow (vector 10))-
          Point.weightedRow (vector 11)‖≤E) ∧
      6*((err 10:ℝ)/(unit:ℝ))+E≤((err 11:ℝ)/(unit:ℝ)) := by
  have hG : (tube 10).WideGuards 24 := ExtendedCrossingDir30.testTube_guards
  have hNum : (tube 10).directionErrorAt 24 (vector 10) (vector 11)≤149840888396481308869360809121316134694446081636138677518788047805457010 :=
    ExtendedCrossingDir30.direction_budget
  refine ⟨(149840888396481308869360809121316134694446081636138677518788047805457010:ℝ)/(unit:ℝ),fun q hq => ⟨(tube 10).domain_at hq hG,?_,?_⟩,?_⟩
  · exact (tube 10).opNorm_le_at hq hG (by decide) ExtendedCrossingDir30.testTube_columns
  · exact ((tube 10).directionErrorAt_sound hq hG (vector 10) (vector 11)).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast hNum) unitR_pos.le)
  · rw [←mul_div_assoc,←add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (show
      6*err 10+149840888396481308869360809121316134694446081636138677518788047805457010≤err 11 by decide +kernel)) unitR_pos.le

private theorem step_11 :
    ∃ E : ℝ, (∀ q, (tube 11).Contains q →
        LanfordForwardDomain (lanfordUnweight q) ∧
        ‖fderiv ℝ lanfordWeightedReturn q‖≤6 ∧
        ‖fderiv ℝ lanfordWeightedReturn q (Point.weightedRow (vector 11))-
          Point.weightedRow (vector 12)‖≤E) ∧
      6*((err 11:ℝ)/(unit:ℝ))+E≤((err 12:ℝ)/(unit:ℝ)) := by
  have hG : (tube 11).WideGuards 24 := ExtendedCrossingDir31.testTube_guards
  have hNum : (tube 11).directionErrorAt 24 (vector 11) (vector 12)≤2370754374637942669956732601976409971485153948323417731673574551451330040 :=
    ExtendedCrossingDir31.direction_budget
  refine ⟨(2370754374637942669956732601976409971485153948323417731673574551451330040:ℝ)/(unit:ℝ),fun q hq => ⟨(tube 11).domain_at hq hG,?_,?_⟩,?_⟩
  · exact (tube 11).opNorm_le_at hq hG (by decide) ExtendedCrossingDir31.testTube_columns
  · exact ((tube 11).directionErrorAt_sound hq hG (vector 11) (vector 12)).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast hNum) unitR_pos.le)
  · rw [←mul_div_assoc,←add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (show
      6*err 11+2370754374637942669956732601976409971485153948323417731673574551451330040≤err 12 by decide +kernel)) unitR_pos.le

theorem extended_crossing_steps : ∀ j < 12,
    ∃ E : ℝ, (∀ q, (tube j).Contains q →
        LanfordForwardDomain (lanfordUnweight q) ∧
        ‖fderiv ℝ lanfordWeightedReturn q‖≤6 ∧
        ‖fderiv ℝ lanfordWeightedReturn q (Point.weightedRow (vector j))-
          Point.weightedRow (vector (j+1))‖≤E) ∧
      6*((err j:ℝ)/(unit:ℝ))+E≤((err (j+1):ℝ)/(unit:ℝ)) := by
  intro j hj
  interval_cases j
  · exact step_0
  · exact step_1
  · exact step_2
  · exact step_3
  · exact step_4
  · exact step_5
  · exact step_6
  · exact step_7
  · exact step_8
  · exact step_9
  · exact step_10
  · exact step_11

theorem extended_guards : ∀ j < 12, (tube j).WideGuards 24 := by
  intro j hj
  interval_cases j
  · exact ExtendedCrossingDir20.testTube_guards
  · exact ExtendedCrossingDir21.testTube_guards
  · exact ExtendedCrossingDir22.testTube_guards
  · exact ExtendedCrossingDir23.testTube_guards
  · exact ExtendedCrossingDir24.testTube_guards
  · exact ExtendedCrossingDir25.testTube_guards
  · exact ExtendedCrossingDir26.testTube_guards
  · exact ExtendedCrossingDir27.testTube_guards
  · exact ExtendedCrossingDir28.testTube_guards
  · exact ExtendedCrossingDir29.testTube_guards
  · exact ExtendedCrossingDir30.testTube_guards
  · exact ExtendedCrossingDir31.testTube_guards

theorem extended_upper : ∀ j < 12, 10*(tube j).a+(tube j).error≤5*unit := by
  intro j hj
  interval_cases j <;> decide +kernel

theorem extended_margin : ∀ j ≤ 12, (Ball.exact (vector j)).weightedSize + err j +
    375*Depth32.Path.middle.radius (j+12) ≤ 375*rad j := by
  intro j hj
  interval_cases j <;> decide +kernel

#print axioms extended_crossing_steps
#print axioms extended_guards
#print axioms extended_upper
#print axioms extended_margin

end
end FeigenbaumTangency.LanfordGrid.ExtendedCrossing
