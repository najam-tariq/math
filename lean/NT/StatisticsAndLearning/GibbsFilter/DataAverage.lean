import NT.StatisticsAndLearning.GibbsFilter.DataLaw

namespace ParticleGibbs
open Finset
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1100000

theorem coefficient_step_bound (D : Observed) (t : ℕ) (g : Path (t+1) → ℝ)
    (hzero : (model D).gamma (t+1) g=0) :
    (model D).varianceCoefficient (t+1) g ≤
      (model D).varianceCoefficient t ((actualStep D t).q g) +
      (1+1/(model D).lo)*((model D).evidence (t+1)*(model D).gamma (t+1) (fun x => (g x)^2)) := by
  let P := actualStep D t
  let q := P.q g
  have h0 : (model D).gamma t q=0 := hzero
  let V : ℝ := (model D).gamma (t+1) (fun x => (g x)^2)
  have hv : (model D).gamma t (P.qVariance g) ≤ V := by
    change (model D).gamma t (P.qVariance g) ≤ (model D).gamma t (P.q (fun x => (g x)^2))
    apply (model D).gamma_mono t
    intro x
    apply (sub_le_self _ (sq_nonneg _)).trans
    apply Law.mono
    intro mark
    have hW : 0 ≤ P.weight mark := (P.positive _).le
    have hd : P.weight mark ≤ 1 := (weight_bounds D t mark.2 mark.1.2).2
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right
      (show (P.weight mark)^2≤P.weight mark from by nlinarith only [mul_nonneg hW (sub_nonneg.2 hd)])
      (sq_nonneg _)
  have hv0 : 0 ≤ V := by
    unfold V
    rw [evidence_from_model]
    exact sum_nonneg fun x _ => mul_nonneg (pathMass_pos D _ x).le (sq_nonneg _)
  have hZ : (model D).evidence t ≤ (model D).evidence (t+1)/(model D).lo := by
    rw [le_div_iff₀ (model D).lo_pos,mul_comm]
    exact (model D).evidence_step t
  have hA := (mul_le_mul_of_nonneg_left hv ((model D).evidence_pos t).le).trans
    (mul_le_mul_of_nonneg_right hZ hv0)
  change (model D).varianceCoefficient t q+(model D).evidence t*(model D).gamma t (P.qVariance g)+
      (model D).evidence (t+1)*V-((model D).gamma t q)^2 ≤ _
  rw [h0]
  change _ ≤ (model D).varianceCoefficient t q+(1+1/(model D).lo)*((model D).evidence (t+1)*V)
  have hB := hA.trans_eq (by ring : ((model D).evidence (t+1)/(model D).lo)*V =
    (1/(model D).lo)*((model D).evidence (t+1)*V))
  linarith only [hB,sq_nonneg (0:ℝ)]

theorem scheduled_coefficient_upper (D : Observed) (t : ℕ) (g : Path t → ℝ) (b : ℕ → ℝ)
    (hzero : (model D).gamma t g=0)
    (h : ∀ {s}, 0<s → (p : Segment s t) →
      (model D).evidence s*(model D).gamma s (fun x => (back D p g x)^2) ≤ b s) :
    (model D).varianceCoefficient t g ≤
      (1+1/(model D).lo)*(∑ i ∈ range t,b (i+1)) := by
  induction t with
  | zero => simp [Scheme.varianceCoefficient]
  | succ t ih =>
    let q := (actualStep D t).q g
    have h0 : (model D).gamma t q=0 := hzero
    have hi := ih q h0 (fun hs p => by
      have H := h hs p.snoc
      rw [back_snoc] at H
      exact H)
    have ht := h (Nat.succ_pos t) (Segment.empty (t+1))
    have hw := mul_le_mul_of_nonneg_left ht
      (by have := (model D).lo_pos; positivity : 0≤1+1/(model D).lo)
    have hStep := coefficient_step_bound D t g hzero
    change (1+1/(model D).lo)*((model D).evidence (t+1)*
      (model D).gamma (t+1) (fun x => (g x)^2)) ≤ _ at hw
    rw [sum_range_succ]
    linarith only [hStep,hi,hw]

theorem variance_upper_sum (D : Observed) (t : ℕ) (f : Bool → Path t → ℝ)
    (hf : ∀ θ x, |f θ x| ≤ 1) :
    asymptoticVariance D t f ≤
      (1+1/(model D).lo)*(∑ i ∈ range t,36*squaredOdds D (i+1) t)+1 := by
  let f₀ := jointMean D t f
  let g := (model D).centerTest t f₀
  have hV := scheduled_coefficient_upper D t g (fun s => 36*squaredOdds D s t)
    ((model D).centerTest_gamma t f₀) (fun _ p => centered_predictive_square D p (jointMean_abs D t f hf))
  have hU : (model D).target t (gibbsVariance D t f) ≤ 1 := by
    rw [←pathLaw_mean,←(pathLaw D t).mean_const 1]
    exact (pathLaw D t).mono (fun x => (gibbsVariance_bounds D t f hf x).2)
  exact add_le_add hV hU

/-- Data averaging is with the true observation law, and tests can be chosen
separately for every data set subject only to the same uniform bound. -/
theorem data_averaged_variance_le (t : ℕ) (trueParameter : Bool)
    (f : Reading t → Bool → Path t → ℝ) (hf : ∀ r θ x, |f r θ x| ≤ 1) :
    (dataLaw t trueParameter).mean (fun r => asymptoticVariance (readings r) t (f r)) ≤
      (1+1/(9/100:ℝ))*144*(t:ℝ)+1 := by
  let P := dataLaw t trueParameter
  let c : ℝ := 1+1/(9/100:ℝ)
  have he (r : Reading t) : asymptoticVariance (readings r) t (f r) ≤
      c*(∑ i ∈ range t,36*squaredOdds (readings r) (i+1) t)+1 :=
    variance_upper_sum (readings r) t (f r) (hf r)
  have H := P.mono he
  rw [Law.mean_add,Law.mean_const,Law.mean_mul] at H
  have hsum : P.mean (fun r => ∑ i ∈ range t,36*squaredOdds (readings r) (i+1) t)=
      ∑ i ∈ range t, P.mean (fun r => 36*squaredOdds (readings r) (i+1) t) := by
    unfold Law.mean
    simp only [mul_sum]
    rw [sum_comm]
  rw [hsum] at H
  refine H.trans ?_
  apply add_le_add_left
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num [c])
  calc
    _ ≤ ∑ _i ∈ range t, (144:ℝ) := by
      apply sum_le_sum
      intro i hi
      rw [Law.mean_mul]
      have hIdx : i+1≤t := Nat.succ_le_of_lt (mem_range.1 hi)
      have hAvg := average_posterior_odds_square (Prefix.ofLe hIdx) trueParameter
      linarith only [hAvg]
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul,mul_comm]

#print axioms data_averaged_variance_le
end
end ParticleGibbs
