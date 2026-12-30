import NT.StatisticsAndLearning.Interpolation.Ridge
import Mathlib.MeasureTheory.Integral.Bochner.Basic

import NT.StatisticsAndLearning.Interpolation.Experiment
import NT.StatisticsAndLearning.Interpolation.DataLaw

namespace EMC

open Finset MeasureTheory
open scoped BigOperators

noncomputable section

def observedClass {k : ℕ} (a : Observation k) : Bool :=
  if good a.2 then a.1.1 else !a.1.1

theorem label_is_observed {k : ℕ} (a : Observation k) : label a=sgn (observedClass a) := by
  by_cases h : good a.2=true
  · norm_num [label,observedClass,h,sgn]
  · have hf := Bool.eq_false_of_not_eq_true h
    simp only [label,observedClass,hf,Bool.false_eq_true,if_false,sgn_flip,
      show sgn false = -1 from rfl,mul_neg_one]

def realRidgeCost {k m : ℕ} (p : Bool) (lam : ℝ) (t : Fin m→Mark)
    (a : Draw k m) (w : Cell k→ℝ) : ℝ :=
  (∑ i, (sgn (observedClass (a i)) - network p w (position (a i).1 (t i)))^2)+
    lam*∑ c, (w c)^2

theorem ridgeCost_real {k m : ℕ} [NeZero k] (p : Bool) (lam : ℝ) (t : Fin m→Mark)
    (a : Draw k m) (w : Cell k→ℝ) :
    realRidgeCost p lam t a w = ridgeCost lam (markHeights p k t) a w := by
  unfold realRidgeCost ridgeCost
  simp_rw [←label_is_observed,network_at,markHeights]

theorem real_fit_unique {k m : ℕ} [NeZero k] (p : Bool) {lam : ℝ} (hl : 0<lam)
    (t : Fin m→Mark) (a : Draw k m) :
    let w := fit lam (markHeights p k t) a
    (∀ w', realRidgeCost p lam t a w≤realRidgeCost p lam t a w') ∧
      ∀ w', realRidgeCost p lam t a w'=realRidgeCost p lam t a w → w'=w := by
  simp only [ridgeCost_real]
  exact unique_ridge_fit hl (markHeights p k t) a

theorem label_mismatch_iff (prediction clean correct : Bool) :
    (prediction ≠ (if correct then clean else !clean)) ↔
      decide (prediction=clean)≠correct := by
  cases prediction <;> cases clean <;> cases correct <;> decide

def trueMistake {k m : ℕ} (p : Bool) (lam : ℝ) (t : Fin m→Mark)
    (a : Draw k m) (samplePoint : Observation k) (x : Mark) : ℝ :=
  ind (predict (network p (fit lam (markHeights p k t) a) (position samplePoint.1 x))≠
    observedClass samplePoint)

theorem trueMistake_relative {k m : ℕ} [NeZero k] (p : Bool) {lam : ℝ} (hl : 0<lam)
    (t : Fin m→Mark) (a : Draw k m) (samplePoint : Observation k) (x : Mark) :
    trueMistake p lam t a samplePoint x =
      ind (relativePrediction samplePoint.1 (relativeScore (markHeights p k t) a samplePoint.1)≠good samplePoint.2) := by
  unfold trueMistake observedClass
  have he := label_mismatch_iff
    (predict (network p (fit lam (markHeights p k t) a) (position samplePoint.1 x))) samplePoint.1.1 (good samplePoint.2)
  rw [ridge_predict_relative p hl (markHeights p k t) a samplePoint.1 x] at he
  by_cases h : relativePrediction samplePoint.1 (relativeScore (markHeights p k t) a samplePoint.1)≠good samplePoint.2
  · exact (if_pos (he.mpr h)).trans (if_pos h).symm
  · exact (if_neg (fun h'=>h (he.mp h'))).trans (if_neg h).symm

theorem realized_trainingRisk {k : ℕ} [NeZero k] (p : Bool) {lam : ℝ} (hl : 0<lam) (m : ℕ) :
    (∫ t : Fin m→Mark,
      avg (fun a : Draw k m=>(∑ i,trueMistake p lam t a (a i) (t i))/(m:ℝ)) ∂markSamples m) =
      trainingRisk p k m := by
  unfold trainingRisk expectedEmpirical empirical
  simp_rw [trueMistake_relative p hl,empiricalMistake]

theorem realized_testRisk {k : ℕ} [NeZero k] (p : Bool) {lam : ℝ} (hl : 0<lam) (m : ℕ) :
    (∫ t : Fin m→Mark,
      avg (fun c : Cell k=>avg (fun a : Draw k m=>avg (fun q : Coins=>
         ∫ x : Mark,trueMistake p lam t a (c,q) x ∂markLaw))) ∂markSamples m) =
      testRisk p k m := by
  unfold testRisk finiteTestRisk
  simp_rw [trueMistake_relative p hl,integral_const]
  simp

#print axioms real_fit_unique
#print axioms realized_trainingRisk
#print axioms realized_testRisk
end
end EMC
