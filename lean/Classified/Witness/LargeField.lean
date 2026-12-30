module

public import Witness.FamilyBounds

@[expose] public section

open Real
namespace HS.AlmostSimple

private theorem log_linear_from {u v : ℝ} (hu : 0<u) (hv : 0<v) :
    log v  ≤  log u+(v/u-1) := by
  have h := log_le_sub_one_of_pos (div_pos hv hu)
  rw [log_div hv.ne' hu.ne'] at h
  linarith only [h]

/-- The original three-factor large-field screen. Each numerator factor
grows at most linearly in x/12, and the denominator dominates their
combined cubic growth. The constants at 12 are certified by rational
bounds for the logarithms and square root. -/
theorem largeField_numeric_screen (C r c a B D : ℕ)
    (hr : 0<r) (ha : 1 ≤ a) (hB : 1 ≤ B)
    (hLog : 12*r  ≤  2^B) (hSqrt : 12*c  ≤  D^2)
    (hBase : 6*(C+4)*B*D < 2^(12*a)) {x : ℝ} (hx : 12 ≤ x) :
    6*(C+logb 2 x)*log (r*x)*√(c*x)/(2:ℝ)^((a:ℝ)*x) < 1 := by
  let s := x/12
  have hx0 : 0<x := (by norm_num : (0:ℝ)<12).trans_le hx
  have hs : 1 ≤ s := by dsimp [s]; linarith only [hx]
  have hs0 : 0<s := zero_lt_one.trans_le hs
  have hr0 : (0:ℝ)<r := by exact_mod_cast hr
  have ha1 : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hb1 : (1:ℝ) ≤ B := by exact_mod_cast hB
  have hl2 : 0<log 2 := (by norm_num : (0:ℝ)<1/2).trans real_log_two_lower
  have h1 : C+logb 2 x ≤ (C+4)*s := by
    have hL := log_linear_from (by norm_num : (0:ℝ)<12) hx0
    have h12 : log (12:ℝ) ≤ 4*log 2 := by
      have h := Real.log_le_log (by norm_num : (0:ℝ)<12) (by norm_num : (12:ℝ)≤(2:ℝ)^(4:ℕ))
      simpa only [Real.log_pow,Nat.cast_ofNat] using h
    have hX : log x ≤ 4*log 2+(s-1) := by
      change log x ≤ log 12+(s-1) at hL
      linarith only [h12,hL]
    have hC : (2:ℝ) ≤ (C:ℝ)+4 := by
      have hC0 : (0:ℝ)≤C := by positivity
      linarith only [hC0]
    have hc := mul_le_mul_of_nonneg_right hC (sub_nonneg.mpr hs)
    have h₂ := mul_le_mul_of_nonneg_right real_log_two_lower.le (sub_nonneg.mpr hs)
    have hX' : log x ≤ (4+2*(s-1))*log 2 := by nlinarith only [hX,h₂]
    have hd := (div_le_iff₀ hl2).mpr hX'
    change logb 2 x  ≤  _ at hd
    nlinarith only [hc,hd]
  have h2 : log (r*x) ≤ B*s := by
    have hL := log_linear_from (mul_pos hr0 (by norm_num : (0:ℝ)<12)) (mul_pos hr0 hx0)
    have hBase' : log ((r:ℝ)*12) ≤ B := by
      have hl : (r:ℝ)*12 ≤ (2:ℝ)^B := by exact_mod_cast (mul_comm 12 r ▸ hLog)
      have hh := Real.log_le_log (mul_pos hr0 (by norm_num : (0:ℝ)<12)) hl
      rw [Real.log_pow] at hh
      exact hh.trans (by nlinarith only [mul_le_mul_of_nonneg_left real_log_two_upper.le (show (0:ℝ) ≤ B by positivity)])
    have he : (r:ℝ)*x/((r:ℝ)*12)=s := by
      dsimp [s]
      field_simp
    rw [he] at hL
    have hb := mul_le_mul_of_nonneg_right hb1 (sub_nonneg.mpr hs)
    nlinarith only [hb,hL,hBase']
  have h3 : √((c:ℝ)*x) ≤ D*s := by
    have he : (c:ℝ)*x=((c:ℝ)*12)*s := by dsimp [s]; ring
    have hd : √((c:ℝ)*12) ≤ D := by
      apply (Real.sqrt_le_left (by positivity)).mpr
      exact_mod_cast (mul_comm 12 c ▸ hSqrt)
    have hss : √s ≤ s := (Real.sqrt_le_left hs0.le).mpr (by
      nlinarith only [mul_nonneg hs0.le (sub_nonneg.mpr hs)])
    rw [he,Real.sqrt_mul (by positivity)]
    exact mul_le_mul hd hss (Real.sqrt_nonneg _) (by positivity)
  have hLogb0 : 0 ≤ logb 2 x := (Real.logb_pos (by norm_num) (by linarith only [hx])).le
  have hLog0 : 0 ≤ log ((r:ℝ)*x) := by
    have h : (1:ℝ) ≤ r := by exact_mod_cast hr
    exact Real.log_nonneg (by nlinarith only [mul_le_mul_of_nonneg_right h hx0.le,hx])
  have hProd : 6*(C+logb 2 x)*log (r*x)*√(c*x)  ≤  (6*(C+4)*B*D)*s^3 := by
    have hh : 6*(C+logb 2 x)≤6*((C:ℝ)+4)*s :=
      (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ)≤6)).trans_eq (by ring)
    have hp : 0≤(6*((C:ℝ)+4)*s) := by positivity
    have h12 := mul_le_mul hh h2 hLog0 hp
    have h12p : 0≤(6*((C:ℝ)+4)*s)*(B*s) := by positivity
    have h := mul_le_mul h12 h3 (Real.sqrt_nonneg _) h12p
    exact h.trans_eq (by ring)
  have hExp : s^3  ≤  (2:ℝ)^((a:ℝ)*(x-12)) := by
    apply (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos (by norm_num) _)).mp
    rw [Real.log_pow, Real.log_rpow (by norm_num)]
    have hl := log_le_sub_one_of_pos hs0
    have h1 := mul_le_mul_of_nonneg_right ha1 (sub_nonneg.mpr hx)
    have hnon : 0≤(a:ℝ)*(x-12) := mul_nonneg (by positivity) (sub_nonneg.mpr hx)
    have h2 := mul_le_mul_of_nonneg_left real_log_two_lower.le hnon
    have he : s-1=(x-12)/12 := by dsimp [s]; ring
    rw [he] at hl
    simp only [Nat.cast_ofNat]
    nlinarith only [hl,h1,h2,hx]
  have hNum0 : (0:ℝ) ≤ 6*((C:ℝ)+4)*B*D := by positivity
  have hBase' : (6*((C:ℝ)+4)*B*D) < (2:ℝ)^((a:ℝ)*12) := by
    rw [← Nat.cast_ofNat (R := ℝ) (n := 12), ← Nat.cast_mul,Real.rpow_natCast]
    exact_mod_cast (mul_comm 12 a ▸ hBase)
  have hDen : (2:ℝ)^((a:ℝ)*x)=(2:ℝ)^((a:ℝ)*12)*(2:ℝ)^((a:ℝ)*(x-12)) := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    congr 1
    ring
  apply (div_lt_one (Real.rpow_pos_of_pos (by norm_num) _)).mpr
  rw [hDen]
  exact (hProd.trans (mul_le_mul_of_nonneg_left hExp hNum0)).trans_lt
    (mul_lt_mul_of_pos_right hBase' (Real.rpow_pos_of_pos (by norm_num) _))

/-- Bridge from the stated bound on the socle mass and outer multiple to
the normal-extension smallness test at large field size. -/
theorem largeField_screen (C r c a B D : ℕ)
    (hr : 0<r) (ha : 1 ≤ a) (hB : 1 ≤ B)
    (hLog : 12*r  ≤  2^B) (hSqrt : 12*c  ≤  D^2)
    (hBase : 6*(C+4)*B*D < 2^(12*a)) {x : ℝ} (hx : 12 ≤ x)
    {t : ℕ} (ht : (t:ℝ) ≤ c*x) {j : ℝ}
    (hj : j  ≤  3*(C+logb 2 x)*log (r*x)/(2:ℝ)^((a:ℝ)*x)) :
    j*(quotientMassBound t : ℝ)<1 := by
  have hM : 0  ≤  quotientMassBound t := by
    by_cases ht0 : t=0
    · simp [ht0, quotientMassBound]
    · have hh := divisorSum_le_mul_bound ht0 (u := 1) Nat.one_pos
      exact (show 0 ≤ divisorSum t 1 from Nat.cast_nonneg _).trans (by simpa using hh)
  have hQ : (quotientMassBound t:ℝ)  ≤  2*√(c*x) :=
    (rat_quotientMassBound_le_real_sqrt t).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht) (by norm_num))
  have hlog : 0 ≤ log ((r:ℝ)*x) := by
    have h : (1:ℝ) ≤ r := by exact_mod_cast hr
    exact Real.log_nonneg (by nlinarith only [hx,mul_le_mul_of_nonneg_right h (show 0 ≤ x by linarith only [hx])])
  have hlog' : 0 ≤ logb 2 x := (Real.logb_pos (by norm_num) (by linarith only [hx])).le
  have hJ : 0  ≤  3*(C+logb 2 x)*log (r*x)/(2:ℝ)^((a:ℝ)*x) := by positivity
  have hh := (mul_le_mul_of_nonneg_right hj (by exact_mod_cast hM)).trans
    (mul_le_mul_of_nonneg_left hQ hJ)
  have hh' : 3*(C+logb 2 x)*log (r*x)/(2:ℝ)^((a:ℝ)*x)*(2*√(c*x)) =
      6*(C+logb 2 x)*log (r*x)*√(c*x)/(2:ℝ)^((a:ℝ)*x) := by ring
  exact (hh.trans_eq hh').trans_lt (largeField_numeric_screen C r c a B D hr ha hB hLog hSqrt hBase hx)

theorem largeField_linear_two {x j : ℝ} (hx : 12 ≤ x)
    {t : ℕ} (ht : (t:ℝ) ≤ 2*x)
    (hj : j ≤ 3*(5+logb 2 x)*log (4*x)/(2:ℝ)^x) :
    j*(quotientMassBound t:ℝ)<1 := by
  apply largeField_screen 5 4 2 1 6 5 <;> first | exact hx | exact ht |
    (norm_num at * <;> exact hj)

theorem largeField_other_classical {x j : ℝ} (hx : 12 ≤ x)
    {t : ℕ} (ht : (t:ℝ) ≤ 24*x)
    (hj : j ≤ 3*(31+logb 2 x)*log (144*x)/(2:ℝ)^(2*x)) :
    j*(quotientMassBound t:ℝ)<1 := by
  apply largeField_screen 31 144 24 2 11 17 <;> first | exact hx | exact ht | exact hj | decide +kernel

theorem largeField_exceptional {x j : ℝ} (hx : 12 ≤ x)
    {t : ℕ} (ht : (t:ℝ) ≤ 6*x)
    (hj : j ≤ 3*(166+logb 2 x)*log (248*x)/(2:ℝ)^(2*x)) :
    j*(quotientMassBound t:ℝ)<1 := by
  apply largeField_screen 166 248 6 2 12 9 <;> first | exact hx | exact ht | exact hj | decide +kernel

#print axioms largeField_numeric_screen
#print axioms largeField_linear_two
#print axioms largeField_other_classical
#print axioms largeField_exceptional

end HS.AlmostSimple
