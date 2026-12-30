import NT.QuantumInformation.BellInjection.ReservoirWindowRegimes
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter Set
open scoped Classical Topology
namespace FastScramblers
noncomputable section

def growingScaledDephasing (n : ℕ) : ℝ :=
  (growingScramblingDimension n:ℝ)^6*
    dephasingEnvelope (growingScramblingDimension n) (growingScramblingCoupling n) (growingScramblingTime n) (1/4)

lemma growing_localDimension_upper {n : ℕ} (h : 1≤Real.log (n:ℝ)) :
    (growingScramblingDimension n:ℝ)≤4*Real.log (n:ℝ)^(1/32:ℝ) := by
  let x := Real.log (n:ℝ)
  have hx : 1≤x := h
  have hx' : 0≤x := by linarith
  have hceil := (Nat.ceil_lt_add_one (Real.rpow_nonneg hx' (1/32:ℝ))).le
  have hp : 1≤x^(1/32:ℝ) := Real.one_le_rpow hx (by norm_num)
  unfold growingScramblingDimension
  push_cast
  change 2*(⌈x^(1/32:ℝ)⌉₊:ℝ)≤4*x^(1/32:ℝ)
  linarith only [hceil,hp]

lemma growing_localDimension_tendsto_atTop :
    Tendsto (fun n : ℕ => (growingScramblingDimension n:ℝ)) atTop atTop := by
  have hcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h := (tendsto_rpow_atTop (by norm_num : 0<(1/32:ℝ))).comp (Real.tendsto_log_atTop.comp hcast)
  refine tendsto_atTop.2 (fun c => ?_)
  filter_upwards [h.eventually_ge_atTop c,(Real.tendsto_log_atTop.comp hcast).eventually_ge_atTop 1] with n hn hx
  let x := Real.log (n:ℝ)
  change c≤x^(1/32:ℝ) at hn
  have hp : 0≤x^(1/32:ℝ) := Real.rpow_nonneg (by change 1≤x at hx; linarith) _
  have hc := Nat.le_ceil (x^(1/32:ℝ))
  unfold growingScramblingDimension
  push_cast
  change c≤2*(⌈x^(1/32:ℝ)⌉₊:ℝ)
  linarith only [hc,hn,hp]

lemma growing_dephasing_exp_bound {n : ℕ} (hx : 1≤Real.log (n:ℝ))
    (hd : 0<growingScramblingDimension n) :
    growingScaledDephasing n ≤
      4096*Real.log (n:ℝ)^(3/16:ℝ)*Real.exp (-(Real.log (n:ℝ)^(5/8:ℝ))/2048) := by
  let x := Real.log (n:ℝ)
  let d : ℝ := growingScramblingDimension n
  have hx' : 0<x := by change 1≤x at hx; linarith
  have hd' : 0<d := Nat.cast_pos.mpr hd
  have hD : d≤4*x^(1/32:ℝ) := growing_localDimension_upper hx
  have hD4 : d^4≤256*x^(1/8:ℝ) := by
    have h := pow_le_pow_left₀ hd'.le hD 4
    rw [mul_pow,← Real.rpow_natCast (x^(1/32:ℝ)) 4,← Real.rpow_mul hx'.le] at h
    norm_num at h
    exact h
  have hD6 : d^6≤4096*x^(3/16:ℝ) := by
    have h := pow_le_pow_left₀ hd'.le hD 6
    rw [mul_pow,← Real.rpow_natCast (x^(1/32:ℝ)) 6,← Real.rpow_mul hx'.le] at h
    norm_num at h
    exact h
  have hγT : (growingScramblingCoupling n*growingScramblingTime n)^2=x^(3/4:ℝ) := by
    change (x^(-(1/8:ℝ))*Real.sqrt x)^2=_
    rw [mul_pow,Real.sq_sqrt hx'.le,← Real.rpow_natCast (x^(-(1/8:ℝ))) 2,← Real.rpow_mul hx'.le]
    calc
      _ = x^(-(1/8:ℝ)*(2:ℝ))*x^(1:ℝ) := by rw [Real.rpow_one]; norm_num
      _ = _ := by rw [← Real.rpow_add hx']; norm_num
  have hr : x^(5/8:ℝ)/2048≤x^(3/4:ℝ)/(8*d^4) := by
    calc
      _ = (x^(3/4:ℝ)/x^(1/8:ℝ))/2048 := by rw [← Real.rpow_sub hx']; norm_num
      _ = _ / (8*(256*x^(1/8:ℝ))) := by simp only [div_eq_mul_inv,_root_.mul_inv_rev]; ring
      _ ≤ _ := div_le_div_of_nonneg_left (Real.rpow_nonneg hx'.le _) (by positivity)
        (mul_le_mul_of_nonneg_left hD4 (by norm_num))
  have heq : dephasingEnvelope (growingScramblingDimension n) (growingScramblingCoupling n)
      (growingScramblingTime n) (1/4) = Real.exp (-(x^(3/4:ℝ)/(8*d^4))) := by
    unfold dephasingEnvelope
    rw [hγT]
    change Real.exp (-(1/4:ℝ)*x^(3/4:ℝ)/(2*d^4)) = _
    congr 1
    field_simp [hd'.ne']
    <;> ring
  unfold growingScaledDephasing
  rw [heq]
  exact mul_le_mul hD6 (Real.exp_le_exp.mpr (by linarith only [hr]))
    (Real.exp_nonneg _) (by positivity)

theorem growingScaledDephasing_tendsto_zero :
    Tendsto growingScaledDephasing atTop (𝓝 0) := by
  have hcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl := Real.tendsto_log_atTop.comp hcast
  have hp := (tendsto_rpow_atTop (by norm_num : 0<(5/8:ℝ))).comp hl
  have h0 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3/10:ℝ) (1/2048:ℝ) (by norm_num)).comp hp
  have h1 := (tendsto_const_nhds (x := (4096:ℝ))).mul h0
  have hmaj : Tendsto (fun n : ℕ => 4096*Real.log (n:ℝ)^(3/16:ℝ)*
      Real.exp (-(Real.log (n:ℝ)^(5/8:ℝ))/2048)) atTop (𝓝 0) := by
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hl.eventually_ge_atTop 1] with n hn
    change 1≤Real.log (n:ℝ) at hn
    let x := Real.log (n:ℝ)
    change 4096 * ((x^(5/8:ℝ))^(3/10:ℝ)*Real.exp (-(1/2048:ℝ)*x^(5/8:ℝ))) =
      4096*x^(3/16:ℝ)*Real.exp (-(x^(5/8:ℝ))/2048)
    rw [← Real.rpow_mul (by change 1≤x at hn; linarith : 0≤x)]
    norm_num
    rw [show -((1/2048:ℝ)*x^(5/8:ℝ))=-(x^(5/8:ℝ))/2048 by ring]
    ring
  refine squeeze_zero' (Filter.Eventually.of_forall fun n => by unfold growingScaledDephasing dephasingEnvelope; positivity) ?_ hmaj
  filter_upwards [hl.eventually_ge_atTop 1,growing_window_premises] with n hn hWin
  exact growing_dephasing_exp_bound hn (by rw [growingScramblingDimension_eq]; have h := hWin.2.1; omega)

theorem growing_uniformCutError_tendsto_zero :
    Tendsto (fun n => uniformCutError (growingScramblingDimension n)
      (growingScramblingCoupling n) (growingScramblingTime n)) atTop (𝓝 0) := by
  refine squeeze_zero' (Filter.Eventually.of_forall fun n => by unfold uniformCutError dephasingEnvelope; positivity)
    ?_ growingScaledDephasing_tendsto_zero
  filter_upwards [growing_window_premises] with n hn
  have hd : (1:ℝ)≤growingScramblingDimension n := by
    have h := hn.2.1
    exact_mod_cast (show 1≤growingScramblingDimension n by rw [growingScramblingDimension_eq]; omega)
  unfold uniformCutError growingScaledDephasing
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hd (by decide)) (by unfold dephasingEnvelope; positivity)

theorem growing_initial_and_final_budget_limits :
    Tendsto (fun n => Real.sqrt (1/(growingScramblingDimension n:ℝ))) atTop (𝓝 0) ∧
    Tendsto (fun n => Real.log (1+1/(growingScramblingDimension n:ℝ))) atTop (𝓝 0) ∧
    Tendsto (fun n => scramblingTraceBudget (growingScramblingDimension n)
      (growingScramblingCoupling n) (growingScramblingTime n)) atTop (𝓝 0) ∧
    Tendsto (fun n => scramblingEntropyBudget (growingScramblingDimension n)
      (growingScramblingCoupling n) (growingScramblingTime n)) atTop (𝓝 0) := by
  have hi := tendsto_inv_atTop_zero.comp growing_localDimension_tendsto_atTop
  have h1 : Tendsto (fun n => 1+(growingScramblingDimension n:ℝ)⁻¹) atTop (𝓝 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add hi
  have hS : Tendsto (fun n => 1+growingScaledDephasing n) atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1:ℝ))).add growingScaledDephasing_tendsto_zero
  have hSq : Tendsto (fun n => 1+((growingScramblingDimension n:ℝ)⁻¹)^2) atTop (𝓝 1) := by
    simpa only [zero_pow (by decide : 2≠0),add_zero] using (tendsto_const_nhds (x := (1:ℝ))).add (hi.pow 2)
  refine ⟨?_,?_,?_,?_⟩
  · simpa [one_div,Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hi
  · simpa [one_div,Function.comp_def] using (Real.continuousAt_log (by norm_num : (1:ℝ)≠0)).tendsto.comp h1
  · have hh : Tendsto (fun n => (1+growingScaledDephasing n)*(growingScramblingDimension n:ℝ)⁻¹)
        atTop (𝓝 0) := by simpa only [mul_zero] using hS.mul hi
    apply (show Tendsto (fun n => Real.sqrt ((1+growingScaledDephasing n)*
      (growingScramblingDimension n:ℝ)⁻¹)) atTop (𝓝 0) from
        by simpa only [Function.comp_def,Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp hh).congr
    intro n
    unfold scramblingTraceBudget growingScaledDephasing
    congr 1
    ring
  · have hh : Tendsto (fun n => (1+growingScaledDephasing n)*(1+((growingScramblingDimension n:ℝ)⁻¹)^2))
        atTop (𝓝 1) := by simpa only [mul_one] using hS.mul hSq
    apply (show Tendsto (fun n => Real.log ((1+growingScaledDephasing n)*
      (1+((growingScramblingDimension n:ℝ)⁻¹)^2))) atTop (𝓝 0) from
        by simpa using (Real.continuousAt_log (by norm_num : (1:ℝ)≠0)).tendsto.comp hh).congr
    intro n
    unfold scramblingEntropyBudget growingScaledDephasing
    congr 1
    rw [inv_pow,one_div]
    ring

#print axioms growingScaledDephasing_tendsto_zero
#print axioms growing_initial_and_final_budget_limits

end
end FastScramblers
