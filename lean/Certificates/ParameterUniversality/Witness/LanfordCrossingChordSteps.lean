import Witness.LanfordCrossingChordData
import Witness.LanfordCrossingChordDir20
import Witness.LanfordCrossingChordDir21
import Witness.LanfordCrossingChordDir22
import Witness.LanfordCrossingChordDir23
import Witness.LanfordCrossingChordDir24
import Witness.LanfordCrossingChordDir25
import Witness.LanfordCrossingChordDir26
import Witness.LanfordCrossingChordDir27
import Witness.LanfordCrossingChordDir28
import Witness.LanfordCrossingChordDir29
import Witness.LanfordCrossingChordDir30
import Witness.LanfordCrossingChordDir31

namespace FeigenbaumTangency.LanfordGrid.CrossingChord

open Set Function
noncomputable section

private theorem step_0 :
    ∃ E : ℝ, (∀ q, (tube 0).Contains q →
        LanfordForwardDomain (lanfordUnweight q) ∧
        ‖fderiv ℝ lanfordWeightedReturn q‖≤6 ∧
        ‖fderiv ℝ lanfordWeightedReturn q (Point.weightedRow (vector 0))-
          Point.weightedRow (vector 1)‖≤E) ∧
      6*((err 0:ℝ)/(unit:ℝ))+E≤((err 1:ℝ)/(unit:ℝ)) := by
  have hG : (tube 0).WideGuards 24 := CrossingChordDir20.testTube_guards
  have hNum : (tube 0).directionErrorAt 24 (vector 0) (vector 1)≤1134875534635099729386568858516278591734289019952095760 :=
    CrossingChordDir20.direction_budget
  refine ⟨(1134875534635099729386568858516278591734289019952095760:ℝ)/(unit:ℝ),fun q hq => ⟨(tube 0).domain_at hq hG,?_,?_⟩,?_⟩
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
      6*err 0+1134875534635099729386568858516278591734289019952095760≤err 1 by decide +kernel)) unitR_pos.le

private theorem step_1 :
    ∃ E : ℝ, (∀ q, (tube 1).Contains q →
        LanfordForwardDomain (lanfordUnweight q) ∧
        ‖fderiv ℝ lanfordWeightedReturn q‖≤6 ∧
        ‖fderiv ℝ lanfordWeightedReturn q (Point.weightedRow (vector 1))-
          Point.weightedRow (vector 2)‖≤E) ∧
      6*((err 1:ℝ)/(unit:ℝ))+E≤((err 2:ℝ)/(unit:ℝ)) := by
  have hG : (tube 1).WideGuards 24 := CrossingChordDir21.testTube_guards
  have hNum : (tube 1).directionErrorAt 24 (vector 1) (vector 2)≤23542918435306547653237397088077524625058707140367086210 :=
    CrossingChordDir21.direction_budget
  refine ⟨(23542918435306547653237397088077524625058707140367086210:ℝ)/(unit:ℝ),fun q hq => ⟨(tube 1).domain_at hq hG,?_,?_⟩,?_⟩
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
      6*err 1+23542918435306547653237397088077524625058707140367086210≤err 2 by decide +kernel)) unitR_pos.le

private theorem step_2 :
    ∃ E : ℝ, (∀ q, (tube 2).Contains q →
        LanfordForwardDomain (lanfordUnweight q) ∧
        ‖fderiv ℝ lanfordWeightedReturn q‖≤6 ∧
        ‖fderiv ℝ lanfordWeightedReturn q (Point.weightedRow (vector 2))-
          Point.weightedRow (vector 3)‖≤E) ∧
      6*((err 2:ℝ)/(unit:ℝ))+E≤((err 3:ℝ)/(unit:ℝ)) := by
  have hG : (tube 2).WideGuards 24 := CrossingChordDir22.testTube_guards
  have hNum : (tube 2).directionErrorAt 24 (vector 2) (vector 3)≤621035551055491844830543287919638936434230283345989026010 :=
    CrossingChordDir22.direction_budget
  refine ⟨(621035551055491844830543287919638936434230283345989026010:ℝ)/(unit:ℝ),fun q hq => ⟨(tube 2).domain_at hq hG,?_,?_⟩,?_⟩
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
      6*err 2+621035551055491844830543287919638936434230283345989026010≤err 3 by decide +kernel)) unitR_pos.le

private theorem step_3 :
    ∃ E : ℝ, (∀ q, (tube 3).Contains q →
        LanfordForwardDomain (lanfordUnweight q) ∧
        ‖fderiv ℝ lanfordWeightedReturn q‖≤6 ∧
        ‖fderiv ℝ lanfordWeightedReturn q (Point.weightedRow (vector 3))-
          Point.weightedRow (vector 4)‖≤E) ∧
      6*((err 3:ℝ)/(unit:ℝ))+E≤((err 4:ℝ)/(unit:ℝ)) := by
  have hG : (tube 3).WideGuards 24 := CrossingChordDir23.testTube_guards
  have hNum : (tube 3).directionErrorAt 24 (vector 3) (vector 4)≤17218610485877027524675064639534150311288146331919010213860 :=
    CrossingChordDir23.direction_budget
  refine ⟨(17218610485877027524675064639534150311288146331919010213860:ℝ)/(unit:ℝ),fun q hq => ⟨(tube 3).domain_at hq hG,?_,?_⟩,?_⟩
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
      6*err 3+17218610485877027524675064639534150311288146331919010213860≤err 4 by decide +kernel)) unitR_pos.le

private theorem step_4 :
    ∃ E : ℝ, (∀ q, (tube 4).Contains q →
        LanfordForwardDomain (lanfordUnweight q) ∧
        ‖fderiv ℝ lanfordWeightedReturn q‖≤6 ∧
        ‖fderiv ℝ lanfordWeightedReturn q (Point.weightedRow (vector 4))-
          Point.weightedRow (vector 5)‖≤E) ∧
      6*((err 4:ℝ)/(unit:ℝ))+E≤((err 5:ℝ)/(unit:ℝ)) := by
  have hG : (tube 4).WideGuards 24 := CrossingChordDir24.testTube_guards
  have hNum : (tube 4).directionErrorAt 24 (vector 4) (vector 5)≤481538873089270662876025624791392530964941631108739319447610 :=
    CrossingChordDir24.direction_budget
  refine ⟨(481538873089270662876025624791392530964941631108739319447610:ℝ)/(unit:ℝ),fun q hq => ⟨(tube 4).domain_at hq hG,?_,?_⟩,?_⟩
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
      6*err 4+481538873089270662876025624791392530964941631108739319447610≤err 5 by decide +kernel)) unitR_pos.le

private theorem step_5 :
    ∃ E : ℝ, (∀ q, (tube 5).Contains q →
        LanfordForwardDomain (lanfordUnweight q) ∧
        ‖fderiv ℝ lanfordWeightedReturn q‖≤6 ∧
        ‖fderiv ℝ lanfordWeightedReturn q (Point.weightedRow (vector 5))-
          Point.weightedRow (vector 6)‖≤E) ∧
      6*((err 5:ℝ)/(unit:ℝ))+E≤((err 6:ℝ)/(unit:ℝ)) := by
  have hG : (tube 5).WideGuards 24 := CrossingChordDir25.testTube_guards
  have hNum : (tube 5).directionErrorAt 24 (vector 5) (vector 6)≤13485904317086533826489993749112937574711561956023125631672180 :=
    CrossingChordDir25.direction_budget
  refine ⟨(13485904317086533826489993749112937574711561956023125631672180:ℝ)/(unit:ℝ),fun q hq => ⟨(tube 5).domain_at hq hG,?_,?_⟩,?_⟩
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
      6*err 5+13485904317086533826489993749112937574711561956023125631672180≤err 6 by decide +kernel)) unitR_pos.le

private theorem step_6 :
    ∃ E : ℝ, (∀ q, (tube 6).Contains q →
        LanfordForwardDomain (lanfordUnweight q) ∧
        ‖fderiv ℝ lanfordWeightedReturn q‖≤6 ∧
        ‖fderiv ℝ lanfordWeightedReturn q (Point.weightedRow (vector 6))-
          Point.weightedRow (vector 7)‖≤E) ∧
      6*((err 6:ℝ)/(unit:ℝ))+E≤((err 7:ℝ)/(unit:ℝ)) := by
  have hG : (tube 6).WideGuards 24 := CrossingChordDir26.testTube_guards
  have hNum : (tube 6).directionErrorAt 24 (vector 6) (vector 7)≤377713199577158242399262778563726931735450021955371099114769310 :=
    CrossingChordDir26.direction_budget
  refine ⟨(377713199577158242399262778563726931735450021955371099114769310:ℝ)/(unit:ℝ),fun q hq => ⟨(tube 6).domain_at hq hG,?_,?_⟩,?_⟩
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
      6*err 6+377713199577158242399262778563726931735450021955371099114769310≤err 7 by decide +kernel)) unitR_pos.le

private theorem step_7 :
    ∃ E : ℝ, (∀ q, (tube 7).Contains q →
        LanfordForwardDomain (lanfordUnweight q) ∧
        ‖fderiv ℝ lanfordWeightedReturn q‖≤6 ∧
        ‖fderiv ℝ lanfordWeightedReturn q (Point.weightedRow (vector 7))-
          Point.weightedRow (vector 8)‖≤E) ∧
      6*((err 7:ℝ)/(unit:ℝ))+E≤((err 8:ℝ)/(unit:ℝ)) := by
  have hG : (tube 7).WideGuards 24 := CrossingChordDir27.testTube_guards
  have hNum : (tube 7).directionErrorAt 24 (vector 7) (vector 8)≤10571314226442643654139490331693084169059386629070419784437029460 :=
    CrossingChordDir27.direction_budget
  refine ⟨(10571314226442643654139490331693084169059386629070419784437029460:ℝ)/(unit:ℝ),fun q hq => ⟨(tube 7).domain_at hq hG,?_,?_⟩,?_⟩
  · exact (tube 7).opNorm_le_at hq hG (by decide) CrossingChordDir27.testTube_columns
  · exact ((tube 7).directionErrorAt_sound hq hG (vector 7) (vector 8)).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast hNum) unitR_pos.le)
  · rw [←mul_div_assoc,←add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (show
      6*err 7+10571314226442643654139490331693084169059386629070419784437029460≤err 8 by decide +kernel)) unitR_pos.le

private theorem step_8 :
    ∃ E : ℝ, (∀ q, (tube 8).Contains q →
        LanfordForwardDomain (lanfordUnweight q) ∧
        ‖fderiv ℝ lanfordWeightedReturn q‖≤6 ∧
        ‖fderiv ℝ lanfordWeightedReturn q (Point.weightedRow (vector 8))-
          Point.weightedRow (vector 9)‖≤E) ∧
      6*((err 8:ℝ)/(unit:ℝ))+E≤((err 9:ℝ)/(unit:ℝ)) := by
  have hG : (tube 8).WideGuards 24 := CrossingChordDir28.testTube_guards
  have hNum : (tube 8).directionErrorAt 24 (vector 8) (vector 9)≤294813927259450381878572866243633248875111403284903364301028738670 :=
    CrossingChordDir28.direction_budget
  refine ⟨(294813927259450381878572866243633248875111403284903364301028738670:ℝ)/(unit:ℝ),fun q hq => ⟨(tube 8).domain_at hq hG,?_,?_⟩,?_⟩
  · exact (tube 8).opNorm_le_at hq hG (by decide) CrossingChordDir28.testTube_columns
  · exact ((tube 8).directionErrorAt_sound hq hG (vector 8) (vector 9)).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast hNum) unitR_pos.le)
  · rw [←mul_div_assoc,←add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (show
      6*err 8+294813927259450381878572866243633248875111403284903364301028738670≤err 9 by decide +kernel)) unitR_pos.le

private theorem step_9 :
    ∃ E : ℝ, (∀ q, (tube 9).Contains q →
        LanfordForwardDomain (lanfordUnweight q) ∧
        ‖fderiv ℝ lanfordWeightedReturn q‖≤6 ∧
        ‖fderiv ℝ lanfordWeightedReturn q (Point.weightedRow (vector 9))-
          Point.weightedRow (vector 10)‖≤E) ∧
      6*((err 9:ℝ)/(unit:ℝ))+E≤((err 10:ℝ)/(unit:ℝ)) := by
  have hG : (tube 9).WideGuards 24 := CrossingChordDir29.testTube_guards
  have hNum : (tube 9).directionErrorAt 24 (vector 9) (vector 10)≤8087062133574019116567052132119429991311584128065561373593083017120 :=
    CrossingChordDir29.direction_budget
  refine ⟨(8087062133574019116567052132119429991311584128065561373593083017120:ℝ)/(unit:ℝ),fun q hq => ⟨(tube 9).domain_at hq hG,?_,?_⟩,?_⟩
  · exact (tube 9).opNorm_le_at hq hG (by decide) CrossingChordDir29.testTube_columns
  · exact ((tube 9).directionErrorAt_sound hq hG (vector 9) (vector 10)).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast hNum) unitR_pos.le)
  · rw [←mul_div_assoc,←add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (show
      6*err 9+8087062133574019116567052132119429991311584128065561373593083017120≤err 10 by decide +kernel)) unitR_pos.le

private theorem step_10 :
    ∃ E : ℝ, (∀ q, (tube 10).Contains q →
        LanfordForwardDomain (lanfordUnweight q) ∧
        ‖fderiv ℝ lanfordWeightedReturn q‖≤6 ∧
        ‖fderiv ℝ lanfordWeightedReturn q (Point.weightedRow (vector 10))-
          Point.weightedRow (vector 11)‖≤E) ∧
      6*((err 10:ℝ)/(unit:ℝ))+E≤((err 11:ℝ)/(unit:ℝ)) := by
  have hG : (tube 10).WideGuards 24 := CrossingChordDir30.testTube_guards
  have hNum : (tube 10).directionErrorAt 24 (vector 10) (vector 11)≤206086451595354100336632389798399085764264145031244019584730315509610 :=
    CrossingChordDir30.direction_budget
  refine ⟨(206086451595354100336632389798399085764264145031244019584730315509610:ℝ)/(unit:ℝ),fun q hq => ⟨(tube 10).domain_at hq hG,?_,?_⟩,?_⟩
  · exact (tube 10).opNorm_le_at hq hG (by decide) CrossingChordDir30.testTube_columns
  · exact ((tube 10).directionErrorAt_sound hq hG (vector 10) (vector 11)).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast hNum) unitR_pos.le)
  · rw [←mul_div_assoc,←add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (show
      6*err 10+206086451595354100336632389798399085764264145031244019584730315509610≤err 11 by decide +kernel)) unitR_pos.le

private theorem step_11 :
    ∃ E : ℝ, (∀ q, (tube 11).Contains q →
        LanfordForwardDomain (lanfordUnweight q) ∧
        ‖fderiv ℝ lanfordWeightedReturn q‖≤6 ∧
        ‖fderiv ℝ lanfordWeightedReturn q (Point.weightedRow (vector 11))-
          Point.weightedRow (vector 12)‖≤E) ∧
      6*((err 11:ℝ)/(unit:ℝ))+E≤((err 12:ℝ)/(unit:ℝ)) := by
  have hG : (tube 11).WideGuards 24 := CrossingChordDir31.testTube_guards
  have hNum : (tube 11).directionErrorAt 24 (vector 11) (vector 12)≤3982033319453860110581299451526140699314322508095231930540154485761320 :=
    CrossingChordDir31.direction_budget
  refine ⟨(3982033319453860110581299451526140699314322508095231930540154485761320:ℝ)/(unit:ℝ),fun q hq => ⟨(tube 11).domain_at hq hG,?_,?_⟩,?_⟩
  · exact (tube 11).opNorm_le_at hq hG (by decide) CrossingChordDir31.testTube_columns
  · exact ((tube 11).directionErrorAt_sound hq hG (vector 11) (vector 12)).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast hNum) unitR_pos.le)
  · rw [←mul_div_assoc,←add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (show
      6*err 11+3982033319453860110581299451526140699314322508095231930540154485761320≤err 12 by decide +kernel)) unitR_pos.le

theorem crossing_chord_steps : ∀ j < 12,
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

#print axioms crossing_chord_steps

end
end FeigenbaumTangency.LanfordGrid.CrossingChord
