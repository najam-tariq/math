import NT.QuantumInformation.LocalRanks.FlatTailProbability
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter
open scoped ENNReal Topology
namespace SeparableVolume
noncomputable section

def tailTolerance (n : ℕ) : ℝ := (n:ℝ)^(-(1/8:ℝ))

theorem flatTail_superexponential :
    ∀ᶠ m : ℕ in atTop,
      uniformSimplexChart m {x | tailDeviation (completedSpectrum x)≤tailTolerance (m+1)} ≤
        ENNReal.ofReal (Real.exp (-((m+1:ℕ):ℝ)*Real.log ((m+1:ℕ):ℝ)/128)) := by
  have hc : Tendsto (fun m : ℕ => ((m+1:ℕ):ℝ)) atTop atTop := by
    exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hlog := (Real.tendsto_log_atTop.comp hc).eventually_ge_atTop 384
  have hpow := ((tendsto_rpow_atTop (by norm_num : 0<(1/16:ℝ))).comp hc).eventually_ge_atTop 18
  filter_upwards [eventually_ge_atTop (12:ℕ),hlog,hpow] with m hm hlog hpow
  let n : ℝ := ((m+1:ℕ):ℝ)
  let ε := tailTolerance (m+1)
  let k := (m+1)/2-1
  have hn : 0<n := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hn₁ : 1≤n := by unfold n; exact_mod_cast (show 1≤m+1 by omega)
  have hn₅ : 5≤n := by unfold n; exact_mod_cast (show 5≤m+1 by omega)
  have hln : 384≤Real.log n := hlog
  have hln₀ : 0≤Real.log n := Real.log_nonneg hn₁
  have hcut : (18:ℝ)≤n^(1/16:ℝ) := hpow
  have hε : 0<ε := Real.rpow_pos_of_pos hn _
  have hk : n/4≤(k:ℝ) := by
    have hh : m+1≤4*k := by unfold k; omega
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<4)).mpr
    unfold n
    exact_mod_cast (by omega : m+1≤k*4)
  have hc₁ : (↑⌊4/ε⌋₊:ℝ)≤4*n := by
    have hf := Nat.floor_le (show 0≤4/ε by positivity)
    have hf' : 4/ε=4*n^(1/8:ℝ) := by
      change 4/(n^(-(1/8:ℝ)))=_
      rw [Real.rpow_neg hn.le,div_inv_eq_mul]
    calc
      _ ≤ 4/ε := hf
      _ = 4*n^(1/8:ℝ) := hf'
      _ ≤ 4*n := mul_le_mul_of_nonneg_left
        (Real.rpow_le_self_of_one_le hn₁ (by norm_num)) (by norm_num)
  have hgrid : ((⌊4/ε⌋₊+1:ℕ):ℝ)≤Real.exp (2*n) := by
    have hg : (⌊4/ε⌋₊:ℝ)+1≤5*n := by linarith only [hc₁,hn₁]
    push_cast
    refine hg.trans ?_
    rw [← Real.exp_log (show 0<5*n by positivity)]
    apply Real.exp_le_exp.mpr
    rw [Real.log_mul (by norm_num : (5:ℝ)≠0) hn.ne']
    have h5 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5)
    have hnlog := Real.log_le_sub_one_of_pos hn
    linarith only [h5,hnlog,hn₅]
  have hsubsets : (2:ℝ)^m≤Real.exp n := by
    rw [← Real.exp_log (by norm_num : (0:ℝ)<2),← Real.exp_nat_mul]
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    have hmn : (m:ℝ)≤n := by unfold n; exact_mod_cast Nat.le_succ m
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ (m:ℝ)*1 := mul_le_mul_of_nonneg_left (by linarith only [h2]) (Nat.cast_nonneg m)
      _ ≤ n := by simpa only [mul_one] using hmn
  have hwidth : 18*ε≤n^(-(1/16:ℝ)) := by
    change 18*n^(-(1/8:ℝ))≤_
    have hh := mul_le_mul_of_nonneg_right hcut (Real.rpow_nonneg hn.le (-(1/8:ℝ)))
    calc
      _ ≤ n^(1/16:ℝ)*n^(-(1/8:ℝ)) := hh
      _ = _ := by rw [← Real.rpow_add hn]; norm_num
  have hboxes : (18*ε)^k≤Real.exp (-n*Real.log n/64) := by
    refine (pow_le_pow_left₀ (by positivity) hwidth k).trans ?_
    rw [Real.rpow_def_of_pos hn,← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_right hk hln₀
    nlinarith only [hh]
  have hb : (((⌊4/ε⌋₊+1:ℕ):ℝ)*2^m*(18*ε)^k)≤Real.exp (-n*Real.log n/128) := by
    calc
      _ ≤ Real.exp (2*n)*Real.exp n*Real.exp (-n*Real.log n/64) :=
        mul_le_mul (mul_le_mul hgrid hsubsets (by positivity) (by positivity))
          hboxes (by positivity) (by positivity)
      _ = Real.exp (3*n-n*Real.log n/64) := by rw [← Real.exp_add,← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hln hn.le])
  refine (flatTail_probability_bound m hε).trans ?_
  have hp := ENNReal.ofReal_le_ofReal hb
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by norm_num : 0≤(2:ℝ)),ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_natCast,ENNReal.ofReal_ofNat] at hp
  exact hp

#print axioms flatTail_superexponential
end
end SeparableVolume
