import NT.StatisticsAndLearning.Interpolation.MarkMeasure
import NT.StatisticsAndLearning.Interpolation.Training
import NT.StatisticsAndLearning.Interpolation.Test
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace EMC

open Finset Set MeasureTheory
open scoped BigOperators

noncomputable section

def trainingRisk (p : Bool) (k m : ℕ) : ℝ :=
  ∫ t, expectedEmpirical (k:=k) (markHeights p k t) ∂markSamples m

def testRisk (p : Bool) (k m : ℕ) : ℝ :=
  ∫ t, finiteTestRisk (k:=k) (markHeights p k t) ∂markSamples m

theorem avg_measurable {α β : Type*} [Fintype α] [MeasurableSpace β]
    {f : α→β→ℝ} (h : ∀ a, Measurable (f a)) :
    Measurable (fun b=>avg (fun a=>f a b)) := by
  unfold avg
  exact (Finset.measurable_sum _ (fun i _=>h i)).div_const _

theorem score_measurable {k m : ℕ} (p : Bool) (a : Draw k m) (c : Cell k) :
    Measurable (fun t : Fin m→Mark =>relativeScore (markHeights p k t) a c) := by
  unfold relativeScore markHeights
  refine Finset.measurable_sum _ (fun i _=>?_ )
  exact measurable_const.mul ((measurable_bump p (width k)).comp (measurable_pi_apply i))

theorem signLoss_measurable {k : ℕ} (c : Cell k) (y : Bool) :
    Measurable (fun s : ℝ=>ind (relativePrediction c s≠y)) := by
  have he : (fun s : ℝ=>ind (relativePrediction c s≠y)) =
      fun s=>if 0<s then ind (true≠y) else if s<0 then ind (false≠y) else ind ((!c.1)≠y) := by
    funext s
    unfold relativePrediction
    split
    · rfl
    · split <;> rfl
  rw [he]
  exact Measurable.ite measurableSet_Ioi measurable_const
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)

theorem avg_one_le {α : Type*} [Fintype α] : avg (fun _ : α => (1:ℝ))≤1 := by
  unfold avg
  rw [sum_const,card_univ,nsmul_eq_mul,mul_one]
  by_cases h : (Fintype.card α:ℝ)=0
  · simp [h]
  · rw [div_self h]

theorem avg_on_unit {α : Type*} [Fintype α] {f : α→ℝ}
    (h0 : ∀ x, 0≤f x) (h1 : ∀ x, f x≤1) : 0≤avg f ∧ avg f≤1 :=
  ⟨by simpa using avg_mono h0,(avg_mono h1).trans avg_one_le⟩

theorem training_integrable (p : Bool) (k m : ℕ) :
    Integrable (fun t=>expectedEmpirical (k:=k) (markHeights p k t)) (markSamples m) := by
  have hM : Measurable (fun t : Fin m→Mark =>expectedEmpirical (k:=k) (markHeights p k t)) := by
    apply avg_measurable
    intro a
    unfold empirical
    apply Measurable.div_const
    refine Finset.measurable_sum _ (fun i _=>?_ )
    exact (signLoss_measurable (a i).1 (good (a i).2)).comp (score_measurable p a (a i).1)
  refine Integrable.of_bound hM.aestronglyMeasurable 1 (Filter.Eventually.of_forall (fun t=>?_))
  have hmpos : (0:ℝ)≤m := by positivity
  have h0 (a : Draw k m) : 0≤empirical (markHeights p k t) a :=
    div_nonneg (sum_nonneg (fun i _=>ind_nonneg _)) hmpos
  have h1 (a : Draw k m) : empirical (markHeights p k t) a≤1 := by
    by_cases hm : m=0
    · subst m; simp [empirical]
    · have hp : 0<(m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
      apply (div_le_iff₀ hp).mpr
      have h := sum_le_sum (fun i (_ : i∈(univ:Finset (Fin m)))=>ind_le_one
        (relativePrediction (a i).1 (relativeScore (markHeights p k t) a (a i).1)≠good (a i).2))
      simpa [empiricalMistake] using h
  have hz : 0≤expectedEmpirical (k:=k) (markHeights p k t) := by simpa [expectedEmpirical] using avg_mono h0
  rw [Real.norm_eq_abs,abs_of_nonneg hz]
  unfold expectedEmpirical
  exact (avg_mono h1).trans avg_one_le

theorem test_integrable (p : Bool) (k m : ℕ) :
    Integrable (fun t=>finiteTestRisk (k:=k) (markHeights p k t)) (markSamples m) := by
  have hM : Measurable (fun t : Fin m→Mark=>finiteTestRisk (k:=k) (markHeights p k t)) := by
    unfold finiteTestRisk
    refine avg_measurable (fun c=>avg_measurable (fun a=>avg_measurable (fun y=>?_ )))
    exact (signLoss_measurable c (good y)).comp (score_measurable p a c)
  refine Integrable.of_bound hM.aestronglyMeasurable 1 (Filter.Eventually.of_forall (fun t=>?_))
  unfold finiteTestRisk
  have h0 (c : Cell k) (a : Draw k m) :
      0 ≤ avg (fun b : Coins=>ind (relativePrediction c (relativeScore (markHeights p k t) a c)≠good b)) ∧
      avg (fun b : Coins=>ind (relativePrediction c (relativeScore (markHeights p k t) a c)≠good b))≤1 :=
    avg_on_unit (α:=Coins) (f:=fun b=>ind (relativePrediction c (relativeScore (markHeights p k t) a c)≠good b))
      (fun _=>ind_nonneg _) (fun _=>ind_le_one _)
  have h1 (c : Cell k) := avg_on_unit (fun a=>(h0 c a).1) (fun a=>(h0 c a).2)
  have hb := avg_on_unit (fun c=>(h1 c).1) (fun c=>(h1 c).2)
  rw [Real.norm_eq_abs,abs_of_nonneg hb.1]
  exact hb.2

theorem trainingRisk_zero (p : Bool) (k : ℕ) : trainingRisk p k 0=0 := by
  simp [trainingRisk,expectedEmpirical,empirical]

theorem trainingRisk_upper (p : Bool) {k m : ℕ} [NeZero k] (hm : 0<m) :
    trainingRisk p k m ≤ 3*((m-1:ℕ):ℝ)/(8*(width k:ℝ)) := by
  have h := integral_mono (training_integrable p k m)
    (integrable_const (3*((m-1:ℕ):ℝ)/(8*(width k:ℝ)))) (fun t=>training_upper hm (markHeights_pos p k t))
  simpa [trainingRisk] using h

theorem trainingRisk_large_lower (p : Bool) {k m : ℕ} [NeZero k] (hm : 16*width k≤m) :
    1/8≤trainingRisk p k m := by
  have h := integral_mono (integrable_const (1/8:ℝ)) (training_integrable p k m)
    (fun t=>training_large_lower (h:=markHeights p k t) hm)
  simpa [trainingRisk] using h

theorem testRisk_bounds (p : Bool) {k m : ℕ} [NeZero k] :
    (1/8)*((m:ℝ)/(width k:ℝ))*(1-1/(width k:ℝ))^(m-1) ≤ 1/2-testRisk p k m ∧
    1/2-testRisk p k m ≤ (1/4)*((m:ℝ)/(width k:ℝ)) := by
  let L := (1/8)*((m:ℝ)/(width k:ℝ))*(1-1/(width k:ℝ))^(m-1)
  let U := (1/4)*((m:ℝ)/(width k:ℝ))
  have lo (t : Fin m→Mark) : 1/2-U ≤ finiteTestRisk (k:=k) (markHeights p k t) := by
    have hh : 1/2-finiteTestRisk (k:=k) (markHeights p k t)≤U := (risk_bounds (markHeights_pos p k t)).2
    linarith only [hh]
  have hi (t : Fin m→Mark) : finiteTestRisk (k:=k) (markHeights p k t)≤1/2-L := by
    have hh : L≤1/2-finiteTestRisk (k:=k) (markHeights p k t) := (risk_bounds (markHeights_pos p k t)).1
    linarith only [hh]
  have h1 := integral_mono (integrable_const (1/2-U)) (test_integrable p k m) lo
  have h2 := integral_mono (test_integrable p k m) (integrable_const (1/2-L)) hi
  have h1' : 1/2-U≤testRisk p k m := by simpa [testRisk] using h1
  have h2' : testRisk p k m≤1/2-L := by simpa [testRisk] using h2
  change L≤1/2-testRisk p k m ∧ 1/2-testRisk p k m≤U
  constructor <;> linarith only [h1',h2']

def admissible (p : Bool) (k : ℕ) : Set ℕ := {m | trainingRisk p k m≤1/10}

def effectiveComplexity (p : Bool) (k : ℕ) : ℕ := sSup (admissible p k)

theorem admissible_nonempty (p : Bool) (k : ℕ) : (admissible p k).Nonempty :=
  ⟨0,by norm_num [admissible,trainingRisk_zero]⟩

theorem admissible_small (p : Bool) (k : ℕ) [NeZero k] {m : ℕ}
    (hm : m∈admissible p k) : m<16*width k := by
  by_contra! h
  have hl := trainingRisk_large_lower p (k:=k) h
  have hm' : trainingRisk p k m≤1/10 := hm
  linarith

theorem admissible_bdd (p : Bool) (k : ℕ) [NeZero k] : BddAbove (admissible p k) :=
  ⟨16*width k,fun _ h=>(admissible_small p k h).le⟩

theorem complexity_mem (p : Bool) (k : ℕ) [NeZero k] :
    effectiveComplexity p k∈admissible p k :=
  Nat.sSup_mem (admissible_nonempty p k) (admissible_bdd p k)

theorem complexity_upper (p : Bool) (k : ℕ) [NeZero k] :
    effectiveComplexity p k<16*width k :=
  admissible_small p k (complexity_mem p k)

theorem complexity_lower (p : Bool) (k : ℕ) [NeZero k] :
    4*width k/15+1≤effectiveComplexity p k := by
  apply le_csSup (admissible_bdd p k)
  have hp : 0<4*width k/15+1 := by omega
  have hh := trainingRisk_upper p (k:=k) hp
  have ha := Nat.div_mul_le_self (4*width k) 15
  have ha' : ((4*width k/15:ℕ):ℝ)*15≤4*(width k:ℝ) := by exact_mod_cast ha
  have he : 3*((4*width k/15+1-1:ℕ):ℝ)/(8*(width k:ℝ))≤1/10 := by
    apply (div_le_iff₀ (by have := width_real_pos k; positivity)).mpr
    simp only [Nat.add_sub_cancel]
    linarith only [ha']
  exact hh.trans he

#print axioms trainingRisk_upper
#print axioms testRisk_bounds
#print axioms complexity_upper
end
end EMC
