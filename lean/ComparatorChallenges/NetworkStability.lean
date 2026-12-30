/- Frozen reference for family 034. Keep separate from the candidate import graph. -/
import NT.NetworkScience.NetworkStability.RareBlock
import NT.NetworkScience.NetworkStability.Scales
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic

namespace May

open Filter Finset Set MeasureTheory
open scoped Topology BigOperators

noncomputable section

def blockTrials (d : ℕ) : ℕ := ⌈(tail^(2*(d*(d+1))))⁻¹⌉₊

def communitySize (d : ℕ) : ℕ := blockTrials d*(d+1)

theorem blockTrials_pos (d : ℕ) : 0<blockTrials d := by
  have h := Nat.le_ceil (tail^(2*(d*(d+1))))⁻¹
  have hp : 0<(tail^(2*(d*(d+1))))⁻¹ := inv_pos.mpr (pow_pos tail_pos _)
  by_contra! hn
  have he : blockTrials d=0 := by omega
  change _≤(blockTrials d:ℝ) at h
  rw [he,Nat.cast_zero] at h
  exact (not_lt_of_ge h) hp

theorem degree_lt_size (d : ℕ) : d<communitySize d := by
  have hp : 1≤blockTrials d := blockTrials_pos d
  have h := Nat.mul_le_mul_right (d+1) hp
  unfold communitySize
  omega

theorem sqrt_quarter {d : ℕ} (hd : 16≤d) : Real.sqrt (d:ℝ)≤(d:ℝ)/4 := by
  have h₁ : (4:ℝ)≤Real.sqrt (d:ℝ) := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by
    norm_num
    exact_mod_cast hd)
  have h₂ := Real.sq_sqrt (show 0≤(d:ℝ) by positivity)
  nlinarith [mul_nonneg (Real.sqrt_nonneg (d:ℝ)) (sub_nonneg.2 h₁)]

theorem main_root_product {d : ℕ} (hd : 16≤d) :
    Real.sqrt (d:ℝ)*Real.sqrt (Real.sqrt (d:ℝ))≤(d:ℝ)/2 := by
  have h₁ : (4:ℝ)≤Real.sqrt (d:ℝ) := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by
    norm_num
    exact_mod_cast hd)
  have hs₀ := Real.sqrt_nonneg (d:ℝ)
  have h₂ : Real.sqrt (Real.sqrt (d:ℝ)) ≤ Real.sqrt (d:ℝ)/2 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    nlinarith [mul_nonneg hs₀ (sub_nonneg.2 h₁)]
  have h := mul_le_mul_of_nonneg_left h₂ hs₀
  have hs := Real.sq_sqrt (show 0≤(d:ℝ) by positivity)
  nlinarith only [h,hs]

theorem floor_lower (c : Bool) (d : ℕ) : (d-1:ℕ)≤activeFloor d c := by
  cases c <;> simp [activeFloor]

theorem main_strict_row {d : ℕ} (hd : 16≤d) (c : Bool) :
    1<2*mainSigma d*(activeFloor d c:ℝ) := by
  have hdR : (16:ℝ)≤d := by exact_mod_cast hd
  have hF : (d-1:ℝ)≤(activeFloor d c:ℝ) := by
    rw [←Nat.cast_one,←Nat.cast_sub (show 1≤d by omega)]
    exact_mod_cast floor_lower c d
  let T := Real.sqrt (d:ℝ)*Real.sqrt (Real.sqrt (d:ℝ))
  have hT : 0<T := by
    unfold T
    positivity
  have hT' : T≤(d:ℝ)/2 := main_root_product hd
  have hlt : T<2*(activeFloor d c:ℝ) := by linarith only [hT',hF,hdR]
  change 1<2*T⁻¹*(activeFloor d c:ℝ)
  rw [show 2*T⁻¹*(activeFloor d c:ℝ)=(2*(activeFloor d c:ℝ))/T by rw [div_eq_mul_inv]; ring]
  exact (lt_div_iff₀ hT).mpr (by simpa only [one_mul] using hlt)

theorem second_strict_row {d : ℕ} (hd : 16≤d) (c : Bool) :
    1<2*secondSigma d*(activeFloor d c:ℝ) := by
  have hF : (d-1:ℝ)≤(activeFloor d c:ℝ) := by
    rw [←Nat.cast_one,←Nat.cast_sub (show 1≤d by omega)]
    exact_mod_cast floor_lower c d
  have hdR : (16:ℝ)≤d := by exact_mod_cast hd
  have hr := sqrt_quarter hd
  have hh : 4*Real.sqrt (d:ℝ)<2*(activeFloor d c:ℝ) := by linarith only [hdR,hr,hF]
  rw [secondSigma,show 2*(1/(4*Real.sqrt (d:ℝ)))*(activeFloor d c:ℝ)=
      (2*(activeFloor d c:ℝ))/(4*Real.sqrt (d:ℝ)) by ring]
  exact (lt_div_iff₀ (by positivity : 0<4*Real.sqrt (d:ℝ))).mpr
    (by simpa only [one_mul] using hh)

theorem rare_amplification (d : ℕ) :
    (tail^(d*(d+1)))⁻¹≤(blockTrials d:ℝ)*tail^(d*(d+1)) := by
  let t := tail^(d*(d+1))
  have ht : 0<t := pow_pos tail_pos _
  have hK := Nat.le_ceil (tail^(2*(d*(d+1))))⁻¹
  change (tail^(2*(d*(d+1))))⁻¹≤(blockTrials d:ℝ) at hK
  rw [mul_comm 2 (d*(d+1)),pow_mul] at hK
  have h := mul_le_mul_of_nonneg_right hK ht.le
  change t⁻¹≤(blockTrials d:ℝ)*t
  exact (by field_simp [ht.ne'] : t⁻¹=(t^2)⁻¹*t).trans_le h

theorem blockProbability_limit (c : Bool) (s : ℕ→ℝ)
    (hpos : ∀ d≥16, 0<s d) (hrow : ∀ d≥16, 1<2*s d*(activeFloor d c:ℝ)) :
    Tendsto (fun d : ℕ=>blockStability (blockTrials d) d c (s d)) atTop (𝓝 0) := by
  have hpow : Tendsto (fun d : ℕ=>d*(d+1)) atTop atTop :=
    tendsto_atTop.2 (fun n=>(eventually_ge_atTop n).mono (fun d hd=>hd.trans (by nlinarith)))
  have hbase : 1<tail⁻¹ := (one_lt_inv₀ tail_pos).mpr tail_lt_one
  have hExp : Tendsto (fun d : ℕ=>Real.exp (-(tail⁻¹)^(d*(d+1)))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      ((tendsto_pow_atTop_atTop_of_one_lt hbase).comp hpow))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hExp
  · exact Filter.Eventually.of_forall (fun _=>measureReal_nonneg)
  · filter_upwards [eventually_ge_atTop (16:ℕ)] with d hd
    have hu := rareBlock_exp_bound (K:=blockTrials d) (by omega : 2≤d) (hpos d hd) c (hrow d hd)
    apply hu.trans
    apply Real.exp_le_exp.mpr
    rw [neg_mul,inv_pow]
    exact neg_le_neg (rare_amplification d)

def degreeSeq (u : ℕ) : ℕ := u+16
def population (u : ℕ) : ℕ := communitySize (degreeSeq u)

theorem degreeSeq_lt_population (u : ℕ) : degreeSeq u<population u := degree_lt_size _
theorem population_large (u : ℕ) : 16≤population u := by
  have h := degreeSeq_lt_population u
  unfold degreeSeq at h
  omega

def mainUnstructured (mode : Placement) (u : ℕ) : ℝ :=
  stableProbability mode (population u) (degreeSeq u) (by have := population_large u; omega)
    (degreeSeq_lt_population u) (mainSigma (degreeSeq u))

def mainBlock (c : Bool) (u : ℕ) : ℝ :=
  blockStability (blockTrials (degreeSeq u)) (degreeSeq u) c (mainSigma (degreeSeq u))

theorem mainUnstructured_limit (mode : Placement) : Tendsto (mainUnstructured mode) atTop (𝓝 1) := by
  have hD : Tendsto (fun u : ℕ=>(degreeSeq u:ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 16)
  have hInv : Tendsto (fun u : ℕ => (Real.sqrt (degreeSeq u:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hD)
  have hLower : Tendsto (fun u : ℕ=>1-4*(Real.sqrt (degreeSeq u:ℝ))⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.sub (hInv.const_mul (4:ℝ)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hLower tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop (64:ℕ)] with u hu
    exact main_stable_loss mode _ _ (show 64≤degreeSeq u by unfold degreeSeq; omega)
  · exact Filter.Eventually.of_forall (fun _=>probability_le_one _ _ _)

theorem mainBlock_limit (c : Bool) : Tendsto (mainBlock c) atTop (𝓝 0) :=
  (blockProbability_limit c mainSigma (fun _ h=>mainSigma_pos (by omega))
    (fun _ h=>main_strict_row h c)).comp (tendsto_add_atTop_nat 16)

def secondUnstructured (mode : Placement) (u : ℕ) : ℝ :=
  stableProbability mode (population u) (degreeSeq u) (by have := population_large u; omega)
    (degreeSeq_lt_population u) (secondSigma (degreeSeq u))

def secondBlock (c : Bool) (u : ℕ) : ℝ :=
  blockStability (blockTrials (degreeSeq u)) (degreeSeq u) c (secondSigma (degreeSeq u))

theorem secondUnstructured_uniform (mode : Placement) (u : ℕ) :
    (909/1000:ℝ)<secondUnstructured mode u :=
  fixed_fraction_stable mode (population_large u) (degreeSeq_lt_population u) (by unfold degreeSeq; omega)

theorem secondBlock_limit (c : Bool) : Tendsto (secondBlock c) atTop (𝓝 0) :=
  (blockProbability_limit c secondSigma (fun _ h=>secondSigma_pos (by omega))
    (fun _ h=>second_strict_row h c)).comp (tendsto_add_atTop_nat 16)

theorem fixed_degree_block_limit {d : ℕ} (hd : 16≤d) (c : Bool) :
    Tendsto (fun K : ℕ=>blockStability K d c (secondSigma d)) atTop (𝓝 0) := by
  have hp : 0<tail^(d*(d+1)) := pow_pos tail_pos _
  have hK : Tendsto (fun K : ℕ=>(K:ℝ)*tail^(d*(d+1))) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hp
  have hExp : Tendsto (fun K : ℕ=>Real.exp (-(K:ℝ)*tail^(d*(d+1)))) atTop (𝓝 0) := by
    simpa only [neg_mul] using Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hK)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hExp
    (fun _=>measureReal_nonneg)
    (fun K=>rareBlock_exp_bound (K:=K) (by omega) (secondSigma_pos (by omega)) c (second_strict_row hd c))

theorem mainSigma_is_power {d : ℕ} (hd : 0<d) :
    mainSigma d=(d:ℝ)^(-(3:ℝ)/4) := by
  have h : 0<(d:ℝ) := by exact_mod_cast hd
  unfold mainSigma
  simp only [Real.sqrt_eq_rpow]
  rw [←Real.rpow_mul h.le,←Real.rpow_add h,←Real.rpow_neg h.le]
  norm_num

theorem fixed_degree_unstructured_uniform (mode : Placement) {d K : ℕ}
    (hd : 16≤d) (hK : 0<K) :
    (909/1000:ℝ) < stableProbability mode (K*(d+1)) d
      (by have h := Nat.mul_le_mul_right (d+1) (show 1≤K from hK); omega)
      (by have h := Nat.mul_le_mul_right (d+1) (show 1≤K from hK); omega)
      (secondSigma d) := by
  have h := Nat.mul_le_mul_right (d+1) (show 1≤K from hK)
  exact fixed_fraction_stable mode (by omega) _ (by omega)

theorem second_reversal (mode : Placement) (c : Bool) :
    ∀ᶠ u in atTop, secondBlock c u < secondUnstructured mode u := by
  have h := (secondBlock_limit c).eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<909/1000))
  filter_upwards [h] with u hu
  exact lt_trans hu (secondUnstructured_uniform mode u)

/-- The source comparison at matched n, connectance, damping and centered
Gaussian law reverses in the limit, for all three unstructured placements.
The connected switch preserves the same result. -/
theorem may_block_reversal (mode : Placement) (c : Bool) :
    Tendsto (mainUnstructured mode) atTop (𝓝 1) ∧ Tendsto (mainBlock c) atTop (𝓝 0) ∧
      ∀ᶠ u in atTop, mainBlock c u < mainUnstructured mode u := by
  refine ⟨mainUnstructured_limit mode,mainBlock_limit c,?_⟩
  have h₁ := (mainUnstructured_limit mode).eventually (Ioi_mem_nhds (by norm_num : (1/2:ℝ)<1))
  have h₂ := (mainBlock_limit c).eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1/2))
  filter_upwards [h₁,h₂] with u hu hw
  exact lt_trans hw hu

#print axioms may_block_reversal
#print axioms secondUnstructured_uniform
#print axioms secondBlock_limit
#print axioms fixed_degree_block_limit
#print axioms mainSigma_is_power
#print axioms second_reversal
end
end May
