import NT.StatisticsAndLearning.Interpolation.Experiment
import NT.StatisticsAndLearning.Interpolation.Minority
import Mathlib.MeasureTheory.Measure.Real

namespace EMC

open Finset Set MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

def rampSet (b : ℕ) : Set Mark := {t | (t:ℝ)<rampShare b ∨ 1-rampShare b<(t:ℝ)}

instance (b : ℕ) (t : Mark) : Decidable (t∈rampSet b) :=
  inferInstanceAs (Decidable ((t:ℝ)<rampShare b ∨ 1-rampShare b<(t:ℝ)))

def rampIndicator (b : ℕ) (t : Mark) : ℝ := ind (t∈rampSet b)

theorem rampSet_measurable (b : ℕ) : MeasurableSet (rampSet b) := by
  exact (measurableSet_Iio.preimage measurable_subtype_coe).union
    (measurableSet_Ioi.preimage measurable_subtype_coe)

theorem plateau_unit {b : ℕ} (hb : 0<b) {t : Mark} (ht : t∉rampSet b) :
    trap b (t:ℝ)=1 := by
  obtain ⟨h₀,h₁⟩ := t.prop
  have hne : ¬((t:ℝ)<rampShare b ∨ 1-rampShare b<(t:ℝ)) := ht
  push Not at hne
  rw [trap_piece hb h₀.le h₁.le]
  split
  · have he : (t:ℝ)=rampShare b := le_antisymm ‹_› hne.1
    rw [he,div_self (rampShare_pos hb).ne']
  · split
    · have he : (t:ℝ)=1-rampShare b := le_antisymm hne.2 ‹_›
      rw [he,show 1-(1-rampShare b)=rampShare b by ring,div_self (rampShare_pos hb).ne']
    · rfl

theorem ramp_measure {b : ℕ} (hb : 0<b) : markLaw.real (rampSet b)≤1/(b:ℝ) := by
  let r := rampShare b
  have hr := rampShare_pos hb
  have hr' := rampShare_le_half hb
  have hm (S : Set ℝ) (hs : MeasurableSet S) :
      markLaw.real ((Subtype.val : Mark→ℝ) ⁻¹' S) = (volume (S∩Ioo 0 1)).toReal := by
    rw [measureReal_def,←Measure.map_apply measurable_subtype_coe hs,markLaw_map,Measure.restrict_apply hs]
  have hL : (Iio r)∩Ioo (0:ℝ) 1=Ioo 0 r := by
    ext x
    change (x<r ∧ 0<x ∧ x<1) ↔ (0<x ∧ x<r)
    constructor
    · rintro ⟨h1,h2,h3⟩
      exact ⟨h2,h1⟩
    · rintro ⟨h1,h2⟩
      exact ⟨h2,h1,h2.trans (by linarith)⟩
  have hR : (Ioi (1-r))∩Ioo (0:ℝ) 1=Ioo (1-r) 1 := by
    ext x
    change (1-r<x ∧ 0<x ∧ x<1) ↔ (1-r<x ∧ x<1)
    constructor
    · rintro ⟨h1,h2,h3⟩
      exact ⟨h1,h3⟩
    · rintro ⟨h1,h2⟩
      exact ⟨h1,by linarith,h2⟩
  have he : rampSet b = ((Subtype.val : Mark→ℝ) ⁻¹' Iio r) ∪
      ((Subtype.val : Mark→ℝ) ⁻¹' Ioi (1-r)) := rfl
  rw [he]
  refine (measureReal_union_le _ _).trans ?_
  have hL' : (volume (Ioo 0 r)).toReal=r := by
    rw [Real.volume_Ioo,sub_zero,ENNReal.toReal_ofReal hr.le]
  have hR' : (volume (Ioo (1-r) 1)).toReal=r := by
    rw [Real.volume_Ioo,show 1-(1-r)=r by ring,ENNReal.toReal_ofReal hr.le]
  rw [hm _ measurableSet_Iio,hm _ measurableSet_Ioi,hL,hR,hL',hR']
  unfold r rampShare
  exact le_of_eq (by ring)

theorem ramp_indicator_integral {m b : ℕ} (j : Fin m) :
    (∫ t, rampIndicator b (t j) ∂markSamples m)=markLaw.real (rampSet b) := by
  have he (t : Mark) :
      rampIndicator b t = (rampSet b).indicator (fun _=>(1:ℝ)) t := by
    by_cases h : t∈rampSet b <;> simp [rampIndicator,ind,h]
  simp_rw [he]
  have hM : Measurable ((rampSet b).indicator (fun _ : Mark=>(1:ℝ))) :=
    measurable_const.indicator (rampSet_measurable b)
  have hp : (markSamples m).map (fun t=>t j)=markLaw := by
    unfold markSamples
    rw [Measure.pi_map_eval]
    simp
  rw [←integral_map (measurable_pi_apply j).aemeasurable hM.aestronglyMeasurable,hp,
    integral_indicator (rampSet_measurable b),setIntegral_const]
  simp

theorem ramp_indicator_integrable {m b : ℕ} (j : Fin m) :
    Integrable (fun t=>rampIndicator b (t j)) (markSamples m) := by
  have hm : Measurable (fun t : Mark=>rampIndicator b t) :=
    Measurable.ite (rampSet_measurable b) measurable_const measurable_const
  refine Integrable.of_bound (hm.comp (measurable_pi_apply j)).aestronglyMeasurable 1
    (Filter.Eventually.of_forall (fun t=>?_ ))
  change ‖ind (t j∈rampSet b)‖≤1
  rw [Real.norm_eq_abs,abs_of_nonneg (ind_nonneg _)]
  exact ind_le_one _

theorem sign_mismatch_diff_bound (a b y : Bool) : |ind (a≠y)-ind (b≠y)|≤1 := by
  cases a <;> cases b <;> cases y <;> norm_num [ind]

def sameCell {k : ℕ} (a b : Observation k) : ℝ := ind (a.1=b.1)

theorem sameCell_expansion {k : ℕ} (a b : Observation k) :
    sameCell a b=∑ c : Cell k, inCell c a*inCell c b := by
  rw [sum_eq_single_of_mem a.1 (mem_univ _)]
  · unfold sameCell inCell
    have h : ind (a.1=a.1)=1 := if_pos rfl
    rw [h,one_mul]
    by_cases he : a.1=b.1
    · exact (show ind (a.1=b.1)=1 from if_pos he).trans
        (show ind (b.1=a.1)=1 from if_pos he.symm).symm
    · exact (show ind (a.1=b.1)=0 from if_neg he).trans
        (show ind (b.1=a.1)=0 from if_neg (Ne.symm he)).symm
  · intro j _ hj
    simp [inCell,ind,Ne.symm hj]

theorem sameCell_average {k m : ℕ} [NeZero k] (i j : Fin m) :
    avg (fun a : Draw k m=>sameCell (a i) (a j))=
      if i=j then 1 else 1/(width k:ℝ) := by
  by_cases h : i=j
  · subst j; simp [sameCell,ind,avg_const]
  · simp_rw [if_neg h,sameCell_expansion,avg_sum,avg_two h,inCell_avg,
      sum_const,card_univ,cell_card,nsmul_eq_mul]
    field_simp [(width_real_pos k).ne']

theorem empirical_ramp_bound {k m : ℕ} [NeZero k] (hm : 0<m) (t : Fin m→Mark) (a : Draw k m) :
    |empirical (markHeights true k t) a-empirical (fun _=>1) a| ≤
      (∑ i : Fin m, ∑ j : Fin m, sameCell (a i) (a j)*rampIndicator (width k) (t j))/(m:ℝ) := by
  let h := markHeights true k t
  have hOne (i : Fin m) :
      |empiricalMistake h a i-empiricalMistake (fun _=>1) a i| ≤
         ∑ j, sameCell (a i) (a j)*rampIndicator (width k) (t j) := by
    by_cases hE : ∃ j, (a i).1=(a j).1 ∧ t j∈rampSet (width k)
    · obtain ⟨j,hj,hr⟩ := hE
      have hh := single_le_sum (f:=fun j=>sameCell (a i) (a j)*rampIndicator (width k) (t j))
        (fun j _=>mul_nonneg (ind_nonneg _) (ind_nonneg _)) (mem_univ j)
      have h1 : sameCell (a i) (a j)*rampIndicator (width k) (t j)=1 := by
        simp [sameCell,rampIndicator,ind,hj,hr]
      change sameCell (a i) (a j)*rampIndicator (width k) (t j)≤_ at hh
      rw [h1] at hh
      exact (sign_mismatch_diff_bound _ _ _).trans hh
    · have hS : relativeScore h a (a i).1 = relativeScore (fun _=>1) a (a i).1 := by
        apply sum_congr rfl
        intro j _
        by_cases hj : (a j).1=(a i).1
        · have ht : t j∉rampSet (width k) := fun hR=>hE ⟨j,hj.symm,hR⟩
          have hh : h j=1 := plateau_unit (width_pos k) ht
          rw [hh]
        · simp [inCell,ind,hj]
      unfold empiricalMistake
      rw [hS,sub_self,abs_zero]
      exact sum_nonneg (fun j _=>mul_nonneg (ind_nonneg _) (ind_nonneg _))
  unfold empirical
  rw [←sub_div,abs_div,abs_of_nonneg (by positivity : (0:ℝ)≤m),←sum_sub_distrib]
  exact div_le_div_of_nonneg_right
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i _=>hOne i))) (by positivity)

theorem conditional_ramp_bound {k m : ℕ} [NeZero k] (hm : 0<m) (t : Fin m→Mark) :
    |expectedEmpirical (k:=k) (markHeights true k t)-majorityTraining k m| ≤
      (∑ i : Fin m, ∑ j : Fin m, (if i=j then 1 else 1/(width k:ℝ))*rampIndicator (width k) (t j))/(m:ℝ) := by
  let F := fun a : Draw k m=>empirical (markHeights true k t) a-empirical (fun _=>1) a
  have hTri : |avg F|≤avg (fun a=>|F a|) := by
    unfold avg
    rw [abs_div,abs_of_nonneg (by positivity : (0:ℝ)≤Fintype.card (Draw k m))]
    exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)
  have h := avg_mono (fun a : Draw k m=>empirical_ramp_bound hm t a)
  rw [avg_div,avg_sum] at h
  simp_rw [avg_sum,avg_right_mul,sameCell_average] at h
  simp only [majorityTraining,expectedEmpirical]
  rw [←avg_sub]
  exact hTri.trans h

theorem plateau_training_close (k m : ℕ) [NeZero k] (hm : 0<m) :
    |trainingRisk true k m-majorityTraining k m| ≤
      (1+((m-1:ℕ):ℝ)/(width k:ℝ))/(width k:ℝ) := by
  let F := fun t : Fin m→Mark=>expectedEmpirical (k:=k) (markHeights true k t)-majorityTraining k m
  let w (i j : Fin m) : ℝ := if i=j then 1 else 1/(width k:ℝ)
  let G := fun t : Fin m→Mark=>(∑ i : Fin m, ∑ j : Fin m, w i j*rampIndicator (width k) (t j))/(m:ℝ)
  have hF : Integrable F (markSamples m) := (training_integrable true k m).sub (integrable_const _)
  have hf : (∫ t, F t ∂markSamples m)=trainingRisk true k m-majorityTraining k m := by
    unfold F
    rw [integral_sub (training_integrable true k m) (integrable_const _)]
    simp [trainingRisk]
  rw [←hf]
  have hG : Integrable G (markSamples m) := by
    unfold G
    exact (integrable_finset_sum _ (fun i _=>integrable_finset_sum _
      (fun j _=>(ramp_indicator_integrable (b:=width k) j).const_mul (w i j)))).div_const _
  have he := integral_mono hF.abs hG (conditional_ramp_bound (k:=k) hm)
  refine (abs_integral_le_integral_abs).trans (he.trans ?_)
  unfold G
  rw [integral_div,integral_finset_sum _
    (fun i _=>integrable_finset_sum _ (fun j _=>(ramp_indicator_integrable (b:=width k) j).const_mul (w i j)))]
  simp_rw [integral_finset_sum _ (fun j _=>(ramp_indicator_integrable (b:=width k) j).const_mul _),
    integral_const_mul,ramp_indicator_integral]
  have hS (i : Fin m) : (∑ j, w i j)=1+((m-1:ℕ):ℝ)/(width k:ℝ) := by
    rw [←sum_erase_add _ (w i) (mem_univ i)]
    have hE : (∑ j∈(univ : Finset (Fin m)).erase i,w i j) =
        ∑ _∈(univ : Finset (Fin m)).erase i,1/(width k:ℝ) :=
      sum_congr rfl (fun j hj=>if_neg (Ne.symm (mem_erase.mp hj).1))
    rw [hE,sum_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,nsmul_eq_mul]
    simp [w]
    ring
  simp_rw [←sum_mul,hS,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have hCancel (x y : ℝ) : (m:ℝ)*x*y/(m:ℝ)=x*y := by
    field_simp [hmR.ne']
  rw [hCancel]
  have he := ramp_measure (b:=width k) (width_pos k)
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring)

#print axioms plateau_training_close
end
end EMC
