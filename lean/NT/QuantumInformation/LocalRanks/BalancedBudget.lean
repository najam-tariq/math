import NT.QuantumInformation.LocalRanks.FlatTailAsymptotic
import NT.QuantumInformation.LocalRanks.HaarTailBound
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter
open scoped Topology
namespace SeparableVolume
noncomputable section

theorem balanced_smallNetBudget :
    ∀ᶠ d : ℕ in atTop,∀ r : ℕ,3*((d^2:ℕ):ℝ)/4≤r →
      smallNetBudget (tailTolerance (d^2)) d d r≤1/2 := by
  have hc : Tendsto (fun d : ℕ => (d:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hpow := ((tendsto_rpow_atTop (by norm_num : 0<(1/4:ℝ))).comp hc).eventually_ge_atTop 262144
  have hlog' := hc.eventually ((isLittleO_log_rpow_atTop (by norm_num : 0<(1/4:ℝ))).def
    (c:=1) zero_lt_one)
  filter_upwards [eventually_ge_atTop (2:ℕ),hpow,hlog'] with d hd hpow hlog r hr
  let x := (d:ℝ)
  let q := x^(1/4:ℝ)
  have hx : 0<x := Nat.cast_pos.mpr (by omega)
  have hx1 : 1≤x := by unfold x; exact_mod_cast (show 1≤d by omega)
  have hq : 262144≤q := hpow
  have hq₀ : 0<q := by linarith only [hq]
  have he : tailTolerance (d^2)=q⁻¹ := by
    unfold tailTolerance
    push_cast
    change (x^2)^(-(1/8:ℝ))=(x^(1/4:ℝ))⁻¹
    rw [← Real.rpow_natCast_mul hx.le,← Real.rpow_neg hx.le]
    norm_num
  have hq4 : q^4=x := by
    unfold q
    rw [← Real.rpow_natCast,← Real.rpow_mul hx.le]
    norm_num
  have hlogx : Real.log x≤q := by
    change ‖Real.log x‖≤1*‖q‖ at hlog
    rwa [Real.norm_of_nonneg (Real.log_nonneg hx1),Real.norm_of_nonneg hq₀.le,one_mul] at hlog
  have hL : Real.log (1+128*q)≤2*q := by
    have h1 : 1+128*q≤129*q := by linarith only [hq]
    calc
      _ ≤ Real.log (129*q) := Real.log_le_log (by positivity) h1
      _ = Real.log 129+Real.log q := Real.log_mul (by norm_num) hq₀.ne'
      _ ≤ 2*q := by
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<129)
        have hqlog : Real.log q=(1/4:ℝ)*Real.log x := Real.log_rpow hx _
        linarith only [h,hqlog,hlogx,hq]
  have hPow : (1+128*q)^(2*d+2*d)≤Real.exp (8*x*q) := by
    rw [← Real.exp_log (show 0<1+128*q by positivity),← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    push_cast
    change (2*x+2*x)*Real.log (1+128*q)≤8*x*q
    nlinarith only [mul_le_mul_of_nonneg_left hL hx.le]
  have hcast : 3*x^2/4≤(r:ℝ) := by simpa only [Nat.cast_pow] using hr
  have hdec : (-(r:ℝ)*(q⁻¹/8)^2/(12*4^2))≤ -(16*x*q) := by
    have hA : (16*x*q)*12288*q^2≤(r:ℝ) := by
      calc
        _ ≤ 3*x^2/4 := by
          rw [← hq4]
          nlinarith only [mul_le_mul_of_nonneg_right hq (show 0≤q^7 by positivity)]
        _ ≤ _ := hcast
    have hb : -(16*x*q) * (12288*q^2) ≥ -(r:ℝ) := by linarith only [hA]
    have heq : (-(r:ℝ)*(q⁻¹/8)^2/(12*4^2)) = -(r:ℝ)/(12288*q^2) := by
      field_simp
      <;> ring
    rw [heq,div_le_iff₀ (by positivity : 0<(12288:ℝ)*q^2)]
    exact hb
  have h1 : 1≤8*x*q := by
    have hh := mul_le_mul_of_nonneg_right hx1 hq₀.le
    linarith only [hh,hq]
  unfold smallNetBudget
  rw [he,div_inv_eq_mul]
  calc
    _ ≤ Real.exp (8*x*q)*Real.exp (-(16*x*q)) :=
      mul_le_mul hPow (Real.exp_le_exp.mpr hdec) (Real.exp_nonneg _) (Real.exp_nonneg _)
    _ ≤ Real.exp (-1) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [h1])
    _ ≤ 1/2 := by
      rw [Real.exp_neg,one_div,inv_le_inv₀ (Real.exp_pos _) (by norm_num)]
      have h := Real.add_one_le_exp (1:ℝ)
      linarith only [h]

#print axioms balanced_smallNetBudget
end
end SeparableVolume
