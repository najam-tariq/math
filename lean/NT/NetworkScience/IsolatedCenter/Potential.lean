import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

namespace Flock

open Set MeasureTheory intervalIntegral

noncomputable section

def cutoff : ℝ := 11/10
def plate : ℝ := 99/100
def delta : ℝ := 1/1000
def eta : ℝ := delta/200000
def barrier : ℝ := eta^2/12
def feedback : ℝ := barrier/300

theorem delta_pos : 0 < delta := by norm_num [delta]
theorem eta_pos : 0 < eta := by norm_num [eta,delta]
theorem barrier_pos : 0 < barrier := div_pos (pow_pos eta_pos 2) (by norm_num)
theorem feedback_pos : 0 < feedback := div_pos barrier_pos (by norm_num)

def sigma (s : ℝ) : ℝ := Real.sqrt (1+s^2)-1

theorem sigma_cont : Continuous sigma := by unfold sigma; fun_prop

theorem sigma_nonneg (s : ℝ) : 0 ≤ sigma s := by
  unfold sigma
  have h := Real.sqrt_le_sqrt (show (1:ℝ) ≤ 1+s^2 from le_add_of_nonneg_right (sq_nonneg s))
  simpa using sub_nonneg.mpr h

theorem sigma_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : sigma s ≤ sigma t := by
  unfold sigma
  exact sub_le_sub_right (Real.sqrt_le_sqrt (by gcongr)) _

theorem sigma_cutoff_pos : 0 < sigma cutoff := by
  unfold sigma
  apply sub_pos.mpr
  exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num [cutoff])

/-- The three branches in source equation (10), including its otherwise case. -/
def publishedBump (z : ℝ) : ℝ :=
  if z < 0 then 0 else if z < plate then 1 else
    if z ≤ 1 then (1 + Real.cos (Real.pi * ((z-plate)/(1-plate))))/2 else 0

/-- Continuous extension of the source bump from the nonnegative half-line.
Only nonnegative arguments occur in the pair integral. -/
def bump (z : ℝ) : ℝ :=
  (1 + Real.cos (Real.pi * max 0 (min 1 ((z-plate)/(1-plate)))))/2

theorem bump_cont : Continuous bump := by unfold bump; fun_prop

theorem bump_plate {z : ℝ} (hz : z ≤ plate) : bump z=1 := by
  have hden : 0 ≤ 1 - plate := by norm_num [plate]
  have h : (z-plate)/(1-plate) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz) hden
  unfold bump
  rw [min_eq_right (h.trans zero_le_one),max_eq_left h,mul_zero,Real.cos_zero]
  norm_num

theorem bump_cut {z : ℝ} (hz : 1 ≤ z) : bump z=0 := by
  have h : 1 ≤ (z-plate)/(1-plate) := by
    apply (le_div_iff₀ (by norm_num [plate])).2
    linarith
  unfold bump
  rw [min_eq_left h,max_eq_right zero_le_one,mul_one,Real.cos_pi]
  norm_num

theorem bump_nonneg (z : ℝ) : 0 ≤ bump z := by
  unfold bump
  have h := Real.neg_one_le_cos (Real.pi * max 0 (min 1 ((z-plate)/(1-plate))))
  linarith

theorem published_eq_bump {z : ℝ} (hz : 0 ≤ z) : publishedBump z=bump z := by
  unfold publishedBump
  rw [if_neg (not_lt_of_ge hz)]
  by_cases h₁ : z < plate
  · rw [if_pos h₁,bump_plate h₁.le]
  rw [if_neg h₁]
  by_cases h₂ : z ≤ 1
  · rw [if_pos h₂]
    have hpos : 0 < 1-plate := by norm_num [plate]
    have ha : 0 ≤ (z-plate)/(1-plate) :=
      div_nonneg (sub_nonneg.mpr (le_of_not_gt h₁)) hpos.le
    have hb : (z-plate)/(1-plate) ≤ 1 := (div_le_iff₀ hpos).2 (by linarith)
    unfold bump
    rw [min_eq_right hb,max_eq_right ha]
  · rw [if_neg h₂,bump_cut (le_of_not_ge h₂)]

def force (t : ℝ) : ℝ :=
  bump (t/sigma cutoff) * ((t-sigma 1)/Real.sqrt (1+(t-sigma 1)^2))

theorem force_cont : Continuous force := by
  unfold force
  exact (bump_cont.comp (continuous_id.div_const _)).mul
    ((continuous_id.sub continuous_const).div (by fun_prop) (fun x=>by positivity))

/-- Source (15)–(16), at a=b=epsilon=1 and the stated d,r,h. -/
def publishedPair (s : ℝ) : ℝ :=
  ∫ t in sigma 1..sigma s,
    publishedBump (t/sigma cutoff) * ((t-sigma 1)/Real.sqrt (1+(t-sigma 1)^2))

def pair (s : ℝ) : ℝ := ∫ t in sigma 1..sigma s, force t

theorem published_pair_eq (s : ℝ) : publishedPair s = pair s := by
  unfold publishedPair pair
  apply intervalIntegral.integral_congr
  intro t ht
  have h : 0 ≤ t := (le_min (sigma_nonneg _) (sigma_nonneg _)).trans ht.1
  simp only [force,published_eq_bump (div_nonneg h sigma_cutoff_pos.le)]

theorem pair_cont : Continuous pair := by
  unfold pair
  exact (continuous_primitive (fun a b=>force_cont.intervalIntegrable a b) _).comp sigma_cont

@[simp] theorem pair_one : pair 1=0 := integral_same

theorem pair_nonneg (s : ℝ) : 0 ≤ pair s := by
  unfold pair
  by_cases h : sigma 1 ≤ sigma s
  · exact integral_nonneg h (fun t ht =>
      mul_nonneg (bump_nonneg _) (div_nonneg (sub_nonneg.2 ht.1) (Real.sqrt_nonneg _)))
  · rw [integral_symm]
    rw [← intervalIntegral.integral_neg]
    apply integral_nonneg (le_of_not_ge h)
    intro t ht
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (bump_nonneg _)
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.2) (Real.sqrt_nonneg _)))

theorem pair_cut {s : ℝ} (hs : cutoff ≤ s) : pair s=pair cutoff := by
  have hσ : sigma cutoff ≤ sigma s := sigma_mono (by norm_num [cutoff]) hs
  have he : (∫ t in sigma cutoff..sigma s, force t)=0 := by
    rw [show (∫ t in sigma cutoff..sigma s, force t)=∫ t in sigma cutoff..sigma s, (0:ℝ) from
      integral_congr (fun t ht=>by
        have ht' : t ∈ Icc (sigma cutoff) (sigma s) := by
          rwa [uIcc_of_le hσ] at ht
        have h : 1 ≤ t/sigma cutoff := (le_div_iff₀ sigma_cutoff_pos).2 (by simpa using ht'.1)
        rw [force,bump_cut h,zero_mul]),intervalIntegral.integral_zero]
  unfold pair
  rw [← integral_add_adjacent_intervals (force_cont.intervalIntegrable _ _)
    (force_cont.intervalIntegrable _ _),he,add_zero]

theorem sigma_le_one {s : ℝ} (hs : 0 ≤ s) (hb : s ≤ cutoff) : sigma s ≤ 1 := by
  unfold sigma
  have hsq : s^2 ≤ cutoff^2 := by gcongr
  have h : Real.sqrt (1+s^2) ≤ 2 :=
    (Real.sqrt_le_iff).2 ⟨by norm_num,by norm_num [cutoff] at hsq; linarith⟩
  linarith

private theorem sigma_lip_lower {s t : ℝ}
    (hs : 1-2*delta ≤ s) (hst : s ≤ t) (ht : t ≤ cutoff) :
    (t-s)/2 ≤ sigma t-sigma s := by
  have hrS := Real.sq_sqrt (show 0 ≤ 1+s^2 by positivity)
  have hrT := Real.sq_sqrt (show 0 ≤ 1+t^2 by positivity)
  have hs₀ : 0 ≤ s := by norm_num [delta] at hs; linarith
  have ht₀ := hs₀.trans hst
  have hsSq : s^2 ≤ cutoff^2 := by gcongr; exact hst.trans ht
  have htSq : t^2 ≤ cutoff^2 := by gcongr
  have hS : Real.sqrt (1+s^2) ≤ (3:ℝ)/2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num [cutoff] at hsSq; linarith⟩
  have hT : Real.sqrt (1+t^2) ≤ (3:ℝ)/2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num [cutoff] at htSq; linarith⟩
  have he : (sigma t-sigma s)*(Real.sqrt (1+t^2)+Real.sqrt (1+s^2))=(t-s)*(t+s) := by
    unfold sigma
    nlinarith only [hrS,hrT]
  have hbound : (sigma t-sigma s)*(Real.sqrt (1+t^2)+Real.sqrt (1+s^2))
      ≤ (sigma t-sigma s)*3 :=
    mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr (sigma_mono hs₀ hst))
  have hbase : (3:ℝ)/2 ≤ t+s := by norm_num [delta] at hs; linarith
  have hbottom := mul_le_mul_of_nonneg_left hbase (sub_nonneg.mpr hst)
  linarith only [he,hbound,hbottom]

theorem sigma_plate {s : ℝ} (hs : s ≤ 1+2*delta) (hs₀ : 0 ≤ s) :
    sigma s ≤ plate * sigma cutoff := by
  have hg := sigma_lip_lower (s:=1+2*delta) (t:=cutoff)
    (by norm_num [delta]) (by norm_num [delta,cutoff]) le_rfl
  have hm := sigma_mono hs₀ hs
  have hu := sigma_le_one (s:=cutoff) (by norm_num [cutoff]) le_rfl
  norm_num [delta,plate,cutoff] at hg hm hu ⊢
  linarith

private theorem deriv_sigma (x : ℝ) :
    HasDerivAt sigma (x / Real.sqrt (1+x^2)) x := by
  have h₀ : 0 < 1+x^2 := by positivity
  have h₁ : HasDerivAt (fun z : ℝ => 1+z^2) (2*x) x := by
    simpa using ((hasDerivAt_id x).pow 2).const_add 1
  have hd := ((Real.hasDerivAt_sqrt h₀.ne').comp x h₁).sub_const 1
  convert hd using 1
  field_simp [Real.sqrt_ne_zero'.2 h₀]

theorem pair_on_plate {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1+2*delta) :
    pair s = sigma (sigma s-sigma 1) := by
  have h₁ := sigma_plate ht hs
  have h₀ := sigma_plate (s:=1) (by norm_num [delta]) (by norm_num)
  unfold pair
  rw [show (∫ t in sigma 1..sigma s, force t) =
      ∫ t in sigma 1..sigma s, (t-sigma 1)/Real.sqrt (1+(t-sigma 1)^2) from
    integral_congr (fun t ht => by
      have h : t ≤ plate*sigma cutoff := ht.2.trans (max_le h₀ h₁)
      have h' : t/sigma cutoff ≤ plate := (div_le_iff₀ sigma_cutoff_pos).2 h
      rw [force,bump_plate h',one_mul])]
  have hh (t : ℝ) : HasDerivAt (fun z => sigma (z-sigma 1))
      ((t-sigma 1)/Real.sqrt (1+(t-sigma 1)^2)) t := by
    simpa using (deriv_sigma (t-sigma 1)).comp t ((hasDerivAt_id t).sub_const (sigma 1))
  have hcont : Continuous (fun t : ℝ => (t-sigma 1)/Real.sqrt (1+(t-sigma 1)^2)) := by
    apply Continuous.div
    · fun_prop
    · fun_prop
    · intro t; positivity
  rw [integral_eq_sub_of_hasDerivAt (fun t _=>hh t) (hcont.intervalIntegrable _ _)]
  have hzero : sigma 0=0 := by norm_num [sigma]
  rw [sub_self,hzero,sub_zero]

theorem pair_close_lower {s : ℝ} (hs : 1-2*delta ≤ s) (ht : s ≤ 1+2*delta) :
    (s-1)^2/12 ≤ pair s := by
  have hs₀ : 0 ≤ s := by norm_num [delta] at hs; linarith
  rw [pair_on_plate hs₀ ht]
  let v := sigma s-sigma 1
  have hv : |s-1|/2 ≤ |v| := by
    by_cases he : 1 ≤ s
    · rw [abs_of_nonneg (sub_nonneg.mpr he),abs_of_nonneg (sub_nonneg.mpr (sigma_mono (by norm_num) he))]
      exact sigma_lip_lower (by norm_num [delta]) he (ht.trans (by norm_num [delta,cutoff]))
    · have he' := le_of_not_ge he
      have hh := sigma_lip_lower hs he' (by norm_num [cutoff])
      rw [abs_of_nonpos (sub_nonpos.mpr he'),abs_of_nonpos (sub_nonpos.mpr (sigma_mono hs₀ he'))]
      linarith
  have hv₀ : |v| ≤ 1 := by
    have hl := sigma_le_one hs₀ (ht.trans (by norm_num [delta,cutoff]))
    have hr := sigma_le_one (s:=1) (by norm_num) (by norm_num [cutoff])
    exact abs_le.mpr ⟨by dsimp [v]; linarith [sigma_nonneg s], by dsimp [v]; linarith [sigma_nonneg 1]⟩
  have hvsq : v^2 ≤ 1 := by
    rw [←sq_abs]
    simpa using (sq_le_sq₀ (abs_nonneg v) zero_le_one).mpr hv₀
  have hr : Real.sqrt (1+v^2) ≤ 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  have hS : Real.sqrt (1+v^2)^2=1+v^2 := Real.sq_sqrt (by positivity)
  have hb : v^2 ≤ 3*sigma v := by
    have hF := mul_nonneg (sigma_nonneg v) (show 0 ≤ 2-Real.sqrt (1+v^2) by linarith)
    unfold sigma at *
    nlinarith only [hS,hF]
  have hc : (|s-1|/2)^2 ≤ |v|^2 :=
    (sq_le_sq₀ (by positivity) (abs_nonneg _)).2 hv
  rw [sq_abs, div_pow,sq_abs] at hc
  exact (show (s-1)^2/12 ≤ sigma v by linarith only [hb,hc])

#print axioms published_pair_eq
#print axioms pair_cut
#print axioms pair_close_lower
end
end Flock
