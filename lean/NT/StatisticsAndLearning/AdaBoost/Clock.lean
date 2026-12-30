import NT.StatisticsAndLearning.AdaBoost.AdaBoost

open Finset Filter Real Set
open scoped BigOperators Topology Int

namespace Breiman

noncomputable def clock (k : ℕ) : ℝ := -log (spectator k)
noncomputable def slope : ℝ := log (2*(1-pStar))

theorem slope_pos : 0 < slope := by
  unfold slope
  apply Real.log_pos
  linarith [pStar_range.2]

theorem clock_pos (k : ℕ) : 0 < clock k := by
  unfold clock
  exact neg_pos.mpr (log_neg (spectator_range k).1 (by linarith [(spectator_range k).2]))

theorem clock_step (k : ℕ) : clock (k+1) = clock k+log (scale k) := by
  unfold clock
  rw [spectator_step,log_div (spectator_range k).1.ne' (scale_pos k).ne']
  ring

theorem clock_strictMono : StrictMono clock := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [clock_step]
  exact lt_add_of_pos_right _ (log_pos (scale_gt_one k))

theorem log_scale_error (k : ℕ) :
    slope ≤ log (scale k) ∧ log (scale k) ≤ slope+2*spectator k := by
  let D : ℝ := 2*(1-pStar)
  have hD : 1 < D := by dsimp [D]; linarith [pStar_range.2]
  have hd : 0 < D := zero_lt_one.trans hD
  have hscale : D ≤ scale k := by dsimp [D]; unfold scale; linarith [(error_bound k).2]
  have he := log_le_sub_one_of_pos (div_pos (scale_pos k) hd)
  rw [log_div (scale_pos k).ne' hd.ne'] at he
  have hratio : scale k/D-1 ≤ 2*spectator k := by
    have hr : ratio k ≤ 1 := by linarith [(ratio_range k).2]
    have hm := mul_le_mul_of_nonneg_right hr (spectator_range k).1.le
    have hd' := mul_le_mul_of_nonneg_right hD.le (spectator_range k).1.le
    have hs : scale k-D = 2*(ratio k*spectator k) := by dsimp [D]; unfold scale localError; ring
    rw [div_sub_one hd.ne',div_le_iff₀ hd,hs]
    linarith only [hm,hd']
  exact ⟨log_le_log hd hscale,by unfold slope; dsimp [D] at he hratio; linarith⟩

noncomputable def interceptBound : ℝ := clock 0+6*spectator 0

theorem intercept_pos : 0 < interceptBound := by
  unfold interceptBound
  linarith [clock_pos 0,(spectator_range 0).1]

theorem clock_lower (k : ℕ) : slope*(k : ℝ) ≤ clock k := by
  induction k with
  | zero => simpa using (clock_pos 0).le
  | succ k ih =>
    rw [Nat.cast_succ,clock_step]
    linarith [ (log_scale_error k).1 ]

theorem clock_upper_with_mass (k : ℕ) : clock k+6*spectator k ≤ slope*(k : ℝ)+interceptBound := by
  induction k with
  | zero => simp [interceptBound]
  | succ k ih =>
    rw [Nat.cast_succ,clock_step]
    have h : spectator (k+1) ≤ (2/3 : ℝ)*spectator k :=
      (spectator_contracts k).trans (mul_le_mul_of_nonneg_right c_range.2.le (spectator_range k).1.le)
    linarith only [h,ih,(log_scale_error k).2]

theorem clock_upper (k : ℕ) : clock k ≤ slope*(k : ℝ)+interceptBound := by
  linarith [clock_upper_with_mass k,(spectator_range k).1]

theorem threshold_exists (m : ℕ) : ∃ k : ℕ, (2 : ℝ)^m ≤ clock k := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((2 : ℝ)^m/slope)
  have h := (div_lt_iff₀ slope_pos).mp hk
  exact ⟨k,by linarith [clock_lower k]⟩

noncomputable def cutIndex (m : ℕ) : ℕ := Nat.find (threshold_exists m)

theorem cutIndex_hits (m : ℕ) : (2 : ℝ)^m ≤ clock (cutIndex m) := Nat.find_spec (threshold_exists m)

theorem cutIndex_is_first (m k : ℕ) :
    k < cutIndex m ↔ clock k < (2 : ℝ)^m := by
  constructor
  · intro h
    exact lt_of_not_ge fun he => (not_le_of_gt h) (Nat.find_min' (threshold_exists m) he)
  · intro h
    by_contra! hc
    exact (not_lt_of_ge ((cutIndex_hits m).trans (clock_strictMono.monotone hc))) h

theorem cutIndex_mono : Monotone cutIndex := by
  intro n m h
  exact Nat.find_min' (threshold_exists n)
    ((pow_le_pow_right₀ (by norm_num) h).trans (cutIndex_hits m))

theorem cutIndex_error (m : ℕ) :
    |slope*(cutIndex m : ℝ) - (2 : ℝ)^m| ≤ interceptBound+slope := by
  have hl := cutIndex_hits m
  have hu := clock_upper (cutIndex m)
  have hh : slope*(cutIndex m : ℝ) ≤ (2 : ℝ)^m+slope := by
    by_cases h : cutIndex m=0
    · rw [h]
      have hp : (0 : ℝ) < 2^m := by positivity
      norm_num
      linarith [slope_pos]
    · let k := cutIndex m-1
      have hk : k+1 = cutIndex m := by dsimp [k]; omega
      have hb := (cutIndex_is_first m k).mp (by omega)
      have hc := clock_lower k
      rw [← hk,Nat.cast_succ]
      linarith
  rw [abs_le]
  exact ⟨by linarith [slope_pos],by linarith [intercept_pos]⟩

theorem cutIndex_tendsto : Tendsto cutIndex atTop atTop := by
  apply tendsto_atTop.2
  intro k
  have hg : Tendsto (fun m : ℕ => (2 : ℝ)^m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨m,hm⟩ := (hg.eventually_gt_atTop (clock k)).exists
  filter_upwards [eventually_ge_atTop m] with j hj
  exact ((cutIndex_is_first m k).mpr hm).le.trans (cutIndex_mono hj)

theorem tag_in_band {m k : ℕ} (h₁ : cutIndex m ≤ k) (h₂ : k < cutIndex (m+1)) :
    tag (spectator k) = decide (Even m) := by
  classical
  have hpos := clock_pos k
  have hlo : (2 : ℝ)^m ≤ clock k := (cutIndex_hits m).trans (clock_strictMono.monotone h₁)
  have hhi := (cutIndex_is_first (m+1) k).mp h₂
  have hlo' : (m : ℝ) ≤ Real.logb 2 (clock k) := by
    have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity : 0 < (2 : ℝ)^m) hlo
    simpa [Real.logb_pow] using h
  have hhi' : Real.logb 2 (clock k) < (m : ℝ)+1 := by
    have h := Real.logb_lt_logb (b := 2) (by norm_num) hpos hhi
    simpa [Real.logb_pow,Nat.cast_succ] using h
  have hfloor : ⌊Real.logb 2 (clock k)⌋ = (m : ℤ) := by
    apply Int.floor_eq_iff.mpr
    exact ⟨by exact_mod_cast hlo',by exact_mod_cast hhi'⟩
  have hd := spectator_range k
  have ht : 0 < spectator k ∧ spectator k < 1 := ⟨hd.1,hd.2.trans_lt (by norm_num)⟩
  unfold tag
  rw [if_pos ht]
  change decide (Even ⌊Real.logb 2 (clock k)⌋) = _
  rw [hfloor]
  simp

noncomputable def positiveBatch (k : ℕ) : ℝ := if tag (spectator k) then 1 else 0

noncomputable def bandCount (m : ℕ) : ℝ := ∑ k ∈ range (cutIndex m), positiveBatch k

theorem bandCount_step (m : ℕ) :
    bandCount (m+1) = bandCount m +
      (if Even m then (cutIndex (m+1) : ℝ)-(cutIndex m : ℝ) else 0) := by
  classical
  have hmono : cutIndex m ≤ cutIndex (m+1) := cutIndex_mono (Nat.le_succ m)
  unfold bandCount
  rw [← Finset.sum_range_add_sum_Ico positiveBatch hmono]
  congr 1
  have he : ∑ k ∈ Ico (cutIndex m) (cutIndex (m+1)), positiveBatch k =
      ∑ _k ∈ Ico (cutIndex m) (cutIndex (m+1)), (if Even m then (1 : ℝ) else 0) := by
    apply sum_congr rfl
    intro k hk
    unfold positiveBatch
    rw [tag_in_band (mem_Ico.mp hk).1 (mem_Ico.mp hk).2]
    simp
  rw [he,sum_const,Nat.card_Ico,nsmul_eq_mul]
  split
  · simp only [mul_one,Nat.cast_sub hmono]
  · simp

#print axioms cutIndex_error
#print axioms bandCount_step

end Breiman
