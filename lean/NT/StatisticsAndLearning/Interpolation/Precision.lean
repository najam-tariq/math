import NT.StatisticsAndLearning.Interpolation.MainReversal

namespace EMC

open Finset Set MeasureTheory
open scoped BigOperators

noncomputable section

theorem conditional_refined_upper {k m : ℕ} {h : Fin m→ℝ} (hp : ∀ i, 0<h i)
    (c : Cell k) (a : CellDraw k m) :
    conditionalGain h c a ≤ (1/4)*ind (single a c)+(1/2)*ind (double a c) := by
  by_cases h₁ : single a c
  · rw [conditional_one hp h₁,show ind (single a c)=1 from if_pos h₁,mul_one]
    linarith [ind_nonneg (double a c)]
  · rw [show ind (single a c)=0 from if_neg h₁,mul_zero,zero_add]
    by_cases hx : present a c
    · have hd : double a c := by
        by_contra hnone
        obtain ⟨i,hi⟩ := hx
        exact h₁ ⟨i,hi,fun j hji hJ=>hnone ⟨i,j,Ne.symm hji,hi,hJ⟩⟩
      rw [show ind (double a c)=1 from if_pos hd,mul_one]
      exact conditional_le_half h c a
    · rw [conditional_empty h hx]
      exact mul_nonneg (by norm_num) (ind_nonneg _)

theorem finite_precision {k m : ℕ} [NeZero k] {h : Fin m→ℝ} (hp : ∀ i, 0<h i) :
    |finiteTestRisk (k:=k) h-(1/2-(m:ℝ)/(8*(width k:ℝ)))| ≤
      ((m:ℝ)/(width k:ℝ))^2 := by
  let d := (m:ℝ)/(width k:ℝ)
  let q := (1:ℝ)/(width k:ℝ)
  have hd : 0≤d := by dsimp [d]; positivity
  have hq : 0≤q := by dsimp [q]; positivity
  have hW : (1:ℝ)≤width k := by exact_mod_cast (show 1≤width k from width_pos k)
  have hq₁ : q≤1 := by
    dsimp [q]
    apply (div_le_iff₀ (width_real_pos k)).mpr
    simpa using hW
  have hZ : 0≤(1-q)^(m-1) := pow_nonneg (sub_nonneg.mpr hq₁) _
  have hPow : (1-q)^(m-1)≤1 := pow_le_one₀ (sub_nonneg.mpr hq₁) (by linarith)
  have hBern := bernoulli_lower hq hq₁ (m-1)
  have hLower : 1-d≤(1-q)^(m-1) := by
    have h := mul_le_mul_of_nonneg_right
      (show ((m-1:ℕ):ℝ)≤m by exact_mod_cast Nat.sub_le m 1) hq
    have hf : (m:ℝ)*q=d := by unfold d q; ring
    rw [hf] at h
    linarith only [h,hBern]
  have hc (c : Cell k) : avg (conditionalGain h c) ≤ (1/4)*(d*(1-q)^(m-1))+(1/2)*d^2 := by
    have hh := avg_mono (conditional_refined_upper hp c)
    rw [avg_add,avg_mul,avg_mul,singleton_measure] at hh
    have hdouble := mul_le_mul_of_nonneg_left (double_bound (m:=m) c) (by norm_num : (0:ℝ)≤1/2)
    linarith only [hh,hdouble]
  have hh := avg_mono hc
  rw [avg_const] at hh
  have hGain : finiteGain (k:=k) h≤d/4+d^2/2 := by
    rw [gain_conditional]
    have he := mul_le_mul_of_nonneg_left hPow hd
    linarith only [hh,he]
  have low := (gain_bounds (k:=k) hp).1
  have hm := mul_le_mul_of_nonneg_left hLower hd
  have hLow : d/4-d^2/4≤finiteGain (k:=k) h := by
    change (1/4)*d*(1-q)^(m-1)≤finiteGain (k:=k) h at low
    nlinarith only [low,hm]
  rw [risk_gain]
  have hEq : (m:ℝ)/(8*(width k:ℝ))=d/8 := by dsimp [d]; ring
  rw [hEq]
  change |1/2-1/2*finiteGain (k:=k) h-(1/2-d/8)|≤d^2
  exact abs_le.mpr ⟨by linarith [sq_nonneg d],by linarith [sq_nonneg d]⟩

theorem test_precision (p : Bool) {k m : ℕ} [NeZero k] :
    |testRisk p k m-(1/2-(m:ℝ)/(8*(width k:ℝ)))|≤((m:ℝ)/(width k:ℝ))^2 := by
  let c := 1/2-(m:ℝ)/(8*(width k:ℝ))
  let d := ((m:ℝ)/(width k:ℝ))^2
  have h (t : Fin m→Mark) : |finiteTestRisk (k:=k) (markHeights p k t)-c|≤d :=
    finite_precision (markHeights_pos p k t)
  have h1 := integral_mono (integrable_const (c-d)) (test_integrable p k m)
    (fun t=>by have h := (abs_le.mp (h t)).1; linarith)
  have h2 := integral_mono (test_integrable p k m) (integrable_const (c+d))
    (fun t=>by have h := (abs_le.mp (h t)).2; linarith)
  have ha : c-d≤testRisk p k m := by simpa [testRisk] using h1
  have hb : testRisk p k m≤c+d := by simpa [testRisk] using h2
  change |testRisk p k m-c|≤d
  exact abs_le.mpr ⟨by linarith only [ha],by linarith only [hb]⟩

#print axioms test_precision
end
end EMC
