import NT.StatisticsAndLearning.GibbsFilter.Odds

namespace ParticleGibbs
open Finset Filter
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 1300000

def rateD : ℝ := (3/5)*Real.log 4
def sensorDelta : ℝ := Real.log (11/9)

theorem sensorDelta_pos : 0<sensorDelta := Real.log_pos (by norm_num)

theorem rates_gap : 3*sensorDelta<rateD := by
  have h := Real.log_lt_log (by positivity : 0<(11/9:ℝ)^5)
    (by norm_num : (11/9:ℝ)^5<4)
  rw [Real.log_pow] at h
  unfold rateD sensorDelta
  norm_num at h
  linarith only [h]

def readingScore (D : Observed) (t : ℕ) : ℝ := Real.log (D.direct t true / D.direct t false)

theorem odds_step_compare (D : Observed) (t : ℕ) :
    odds D t*(D.direct t true/D.direct t false)*(9/11)  ≤  odds D (t+1) ∧
    odds D (t+1)  ≤  odds D t*(D.direct t true/D.direct t false)*(11/9) := by
  let u := D.direct t true
  let v := D.direct t false
  let a := marginalJoint D t true
  let b := marginalJoint D t false
  let A := marginalJoint D (t+1) true
  let B := marginalJoint D (t+1) false
  have hu : 0<u := by linarith [D.direct_lo t true]
  have hv : 0<v := by linarith [D.direct_lo t false]
  have ha : 0<a := marginalJoint_pos D t _
  have hb : 0<b := marginalJoint_pos D t _
  have hA : 0<A := marginalJoint_pos D (t+1) _
  have hB : 0<B := marginalJoint_pos D (t+1) _
  have hT := marginalJoint_step_bounds D t true
  have hF := marginalJoint_step_bounds D t false
  change u*(9/20)*a  ≤  A ∧ A  ≤  u*(11/20)*a at hT
  change v*(9/20)*b  ≤  B ∧ B  ≤  v*(11/20)*b at hF
  change a/b*(u/v)*(9/11)  ≤  A/B ∧ A/B  ≤  a/b*(u/v)*(11/9)
  have hEq (c d : ℝ) (hd : d≠0) :
      a/b*(u/v)*(c/d)=((u*(c/20))*a)/((v*(d/20))*b) := by field_simp [hb.ne',hv.ne',hd]
  rw [hEq 9 11 (by norm_num),hEq 11 9 (by norm_num)]
  exact ⟨div_le_div₀ (by positivity) hT.1 hB hF.2,
    div_le_div₀ (by positivity) hT.2 (by positivity) hF.1⟩

theorem log_odds_step (D : Observed) (t : ℕ) :
    Real.log (odds D t)+readingScore D t-sensorDelta  ≤  Real.log (odds D (t+1)) ∧
    Real.log (odds D (t+1))  ≤  Real.log (odds D t)+readingScore D t+sensorDelta := by
  have hU : 0<D.direct t true := by linarith [D.direct_lo t true]
  have hV : 0<D.direct t false := by linarith [D.direct_lo t false]
  have hR := div_pos hU hV
  have hO := odds_pos D t
  have hp := odds_step_compare D t
  have hl := Real.log_le_log (by positivity : 0<odds D t*(D.direct t true/D.direct t false)*(9/11)) hp.1
  have hh := Real.log_le_log (odds_pos D (t+1)) hp.2
  rw [Real.log_mul (mul_pos hO hR).ne' (by norm_num),
    Real.log_mul hO.ne' hR.ne',show (9/11:ℝ) = (11/9)⁻¹ by norm_num,Real.log_inv] at hl
  rw [Real.log_mul (mul_pos hO hR).ne' (by norm_num),Real.log_mul hO.ne' hR.ne'] at hh
  exact ⟨by simpa only [readingScore,sensorDelta,sub_eq_add_neg],hh⟩

theorem log_odds_bounds (D : Observed) (t : ℕ) :
    (∑ s ∈ range t, readingScore D s)-(t:ℝ)*sensorDelta  ≤  Real.log (odds D t) ∧
    Real.log (odds D t)  ≤  (∑ s ∈ range t, readingScore D s)+(t:ℝ)*sensorDelta := by
  induction t with
  | zero => simp [odds_zero]
  | succ t ih =>
    rw [sum_range_succ,Nat.cast_succ]
    have h := log_odds_step D t
    constructor <;> linarith only [ih.1,ih.2,h.1,h.2]

def observedFrequency (z : ℕ → Bool) (t : ℕ) : ℝ :=
  (∑ s ∈ range t, bit (z s))/(t:ℝ)

theorem score_tendsto (z v : ℕ → Bool)
    (hz : Tendsto (observedFrequency z) atTop (𝓝 (1/5))) :
    Tendsto (fun t : ℕ => (∑ s ∈ range t, readingScore (positiveData z v) s)/(t:ℝ))
      atTop (𝓝 (-rateD)) := by
  have he (s : ℕ) : readingScore (positiveData z v) s=(2*bit (z s)-1)*Real.log 4 := by
    cases h : z s
    · simp only [readingScore,positiveData,h,bit,Bool.false_eq_true,Bool.true_eq_false,if_false,if_true]
      rw [show ((1/5:ℝ)/(4/5))=(4:ℝ)⁻¹ by norm_num,Real.log_inv]
      ring
    · simp only [readingScore,positiveData,h,bit,Bool.false_eq_true,Bool.true_eq_false,if_false,if_true]
      rw [show ((4/5:ℝ)/(1/5))=4 by norm_num]
      ring
  have hx := (((tendsto_const_nhds (x := (2:ℝ))).mul hz).sub_const 1).mul_const (Real.log 4)
  have hLim : (2*(1/5:ℝ)-1)*Real.log 4= -rateD := by unfold rateD; ring
  rw [hLim] at hx
  apply hx.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with t ht
  simp only [he,sub_mul,one_mul,mul_assoc,sum_sub_distrib,←sum_mul,sum_const,card_range,nsmul_eq_mul,
    observedFrequency]
  have htR : (t:ℝ)≠0 := by exact_mod_cast ht.ne'
  field_simp [htR]
  rw [←mul_sum]
  ring

theorem eventually_bounded_to_all {f : ℕ → ℝ} (h : ∀ᶠ t in atTop, f t  ≤  1) :
    ∃ C : ℝ, 0<C ∧ ∀ t, f t ≤ C := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 h
  refine ⟨1+∑ i ∈ range T, |f i|,by have := sum_nonneg (fun i _ => abs_nonneg (f i)) (s := range T); linarith,?_⟩
  intro t
  by_cases ht : T ≤ t
  · exact (hT t ht).trans (by linarith [sum_nonneg (fun i _ => abs_nonneg (f i)) (s := range T)])
  · have h := single_le_sum (f := fun i : ℕ => |f i|) (fun i _ => abs_nonneg _)
      (mem_range.2 (lt_of_not_ge ht))
    linarith only [h,le_abs_self (f t)]

theorem exponential_odds (z v : ℕ → Bool)
    (hz : Tendsto (observedFrequency z) atTop (𝓝 (1/5))) :
    ∃ L U A B : ℝ, 0<L ∧ U<2*L ∧ 0<A ∧ 0<B ∧
      ∀ t : ℕ, A*Real.exp (-U*t)  ≤  odds (positiveData z v) t ∧
        odds (positiveData z v) t  ≤  B*Real.exp (-L*t) := by
  let D := positiveData z v
  let δ := (rateD-3*sensorDelta)/6
  let L := rateD-sensorDelta-δ
  let U := rateD+sensorDelta+δ
  have hδ : 0<δ := by unfold δ; linarith [rates_gap]
  have hL : 0<L := by unfold L δ; linarith [rates_gap,sensorDelta_pos]
  have hU : U<2*L := by unfold U L δ; linarith [rates_gap]
  have h := Metric.tendsto_nhds.1 (score_tendsto z v hz) δ hδ
  have hlogs : ∀ᶠ t : ℕ in atTop, -U*(t:ℝ)  ≤  Real.log (odds D t) ∧
      Real.log (odds D t)  ≤  -L*(t:ℝ) := by
    filter_upwards [h,eventually_gt_atTop (0:ℕ)] with t ht htp
    rw [Real.dist_eq,abs_lt] at ht
    have hP : 0<(t:ℝ) := by exact_mod_cast htp
    have hLo : (-rateD-δ)*(t:ℝ)  ≤  ∑ s ∈ range t, readingScore D s := by
      rw [← le_div_iff₀ hP]
      linarith only [ht.1]
    have hHi : (∑ s ∈ range t, readingScore D s)  ≤  (-rateD+δ)*(t:ℝ) := by
      rw [←div_le_iff₀ hP]
      linarith only [ht.2]
    have hb := log_odds_bounds D t
    unfold L U
    constructor <;> nlinarith only [hLo,hHi,hb.1,hb.2]
  have hH : ∀ᶠ t : ℕ in atTop, odds D t*Real.exp (L*(t:ℝ))  ≤  1 := by
    filter_upwards [hlogs] with t h
    have hh := Real.exp_le_exp.mpr h.2
    rw [Real.exp_log (odds_pos D t)] at hh
    have hr := mul_le_mul_of_nonneg_right hh (Real.exp_pos (L*(t:ℝ))).le
    rw [←Real.exp_add,neg_mul,neg_add_cancel,Real.exp_zero] at hr
    exact hr
  have hI : ∀ᶠ t : ℕ in atTop, Real.exp (-U*(t:ℝ))/odds D t  ≤  1 := by
    filter_upwards [hlogs] with t h
    have hh := Real.exp_le_exp.mpr h.1
    rw [Real.exp_log (odds_pos D t)] at hh
    exact (div_le_one (odds_pos D t)).2 hh
  obtain ⟨B,hB,hBb⟩ := eventually_bounded_to_all hH
  obtain ⟨A,hA,hAb⟩ := eventually_bounded_to_all hI
  refine ⟨L,U,A⁻¹,B,hL,hU,inv_pos.mpr hA,hB,?_⟩
  intro t
  constructor
  · have hh := (div_le_iff₀ (odds_pos D t)).1 (hAb t)
    have hQ := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hA.le)
    rwa [←mul_assoc,inv_mul_cancel₀ hA.ne',one_mul] at hQ
  · have hh := mul_le_mul_of_nonneg_right (hBb t) (Real.exp_pos (-L*(t:ℝ))).le
    rw [mul_assoc,←Real.exp_add,neg_mul,add_neg_cancel,Real.exp_zero,mul_one] at hh
    simpa only [neg_mul] using hh

theorem post_true_fraction (D : Observed) (t : ℕ) :
    post D t true = odds D t/(1+odds D t) := by
  rw [post_true_eq,post_false_eq]
  have h : 0<1+odds D t := by linarith [odds_pos D t]
  field_simp [h.ne']
  ring

theorem squared_odds_of_frequency (z v : ℕ → Bool)
    (hz : Tendsto (observedFrequency z) atTop (𝓝 (1/5))) :
    ∃ C : ℝ, 0  ≤  C ∧ ∀ s t, s ≤ t → squaredOdds (positiveData z v) s t ≤ C := by
  let D := positiveData z v
  obtain ⟨L,U,A,B,hL,hU,hA,hB,h⟩ := exponential_odds z v hz
  have hOne (t : ℕ) : 1+odds D t ≤ 1+B := by
    have he : Real.exp (-L*(t:ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hL.le) (Nat.cast_nonneg _))
    linarith only [(h t).2,mul_le_of_le_one_right hB.le he]
  have hF (t : ℕ) : 1/(1+B) ≤ post D t false := by
    rw [post_false_eq]
    exact one_div_le_one_div_of_le (by linarith [odds_pos D t]) (hOne t)
  have hTw (t : ℕ) : (A/(1+B))*Real.exp (-U*(t:ℝ)) ≤ post D t true := by
    rw [post_true_fraction,mul_comm (A/(1+B)),←mul_div_assoc]
    apply div_le_div₀ (odds_pos D t).le
    · simpa [mul_comm] using (h t).1
    · linarith [odds_pos D t]
    · exact hOne t
  have hTa (t : ℕ) : post D t true ≤ B*Real.exp (-L*(t:ℝ)) := by
    rw [post_true_fraction]
    refine (div_le_self (odds_pos D t).le (by linarith [odds_pos D t])).trans (h t).2
  have hpos : 0<A/(1+B) := div_pos hA (by linarith [hB])
  refine ⟨1+B+B^2/(A/(1+B)),by positivity,?_⟩
  intro s t hst
  have hf : (post D t false)^2/post D s false ≤ 1+B := by
    rw [div_le_iff₀ (post_pos _ _ _)]
    have hb := pow_le_pow_left₀ (post_pos D t false).le (post_le_one D t false) 2
    have hh := mul_le_mul_of_nonneg_left (hF s) (by positivity : 0 ≤ 1+B)
    field_simp [show 1+B≠0 by positivity] at hh
    nlinarith only [hb,hh]
  have ht : (post D t true)^2/post D s true ≤ B^2/(A/(1+B)) := by
    have hS := pow_le_pow_left₀ (post_pos D t true).le (hTa t) 2
    have hR := div_le_div₀ (sq_nonneg _) hS (by positivity : 0 < A/(1+B)*Real.exp (-U*(s:ℝ))) (hTw s)
    refine hR.trans ?_
    rw [mul_pow,←Real.exp_nat_mul]
    have hE : Real.exp ((2:ℕ)*(-L*(t:ℝ)))/Real.exp (-U*(s:ℝ)) ≤ 1 := by
      rw [←Real.exp_sub,Real.exp_le_one_iff]
      norm_num only [Nat.cast_ofNat]
      have hsR : (s:ℝ) ≤ (t:ℝ) := by exact_mod_cast hst
      by_cases hU0 : 0 ≤ U
      · have hs := mul_le_mul_of_nonneg_left hsR hU0
        have hu := mul_le_mul_of_nonneg_right hU.le (Nat.cast_nonneg t)
        nlinarith only [hs,hu]
      · have hs : U*(s:ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
        have hlt : 0 ≤ L*(t:ℝ) := mul_nonneg hL.le (Nat.cast_nonneg _)
        nlinarith only [hs,hlt]
    calc
      _ = (B^2/(A/(1+B)))*(Real.exp ((2:ℕ)*(-L*(t:ℝ)))/Real.exp (-U*(s:ℝ))) := by
        field_simp [hpos.ne',(Real.exp_pos _).ne']
      _  ≤  _ := mul_le_of_le_one_right (by positivity) hE
  unfold squaredOdds
  rw [Fintype.sum_bool]
  linarith only [hf,ht]

#print axioms exponential_odds
end
end ParticleGibbs
