import Mathlib

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace FOY
noncomputable section
open Real

/-- Matching the actual mean and variance incurs only bounded error
in the exponent at displacement O(r³), variance γr⁴+O(r²). -/
theorem exponent_error {γ r H L V z w s : ℝ}
    (hγ : 0<γ) (hr : 1 ≤ r) (hH : 0 ≤ H) (hL : 0 ≤ L) (hV : 0 ≤ V)
    (hd : |z-w| ≤ H) (hw : |w| ≤ L*r^3) (hs : |s-γ*r^4| ≤ V*r^2)
    (hsl : γ*r^4/2 ≤ s) :
    |z^2/(2*s)-w^2/(2*(γ*r^4))| ≤ (H*(H+2*L))/γ + L^2*V/γ^2 := by
  have hr₀ : 0<r := by linarith
  have hr3 : 1 ≤ r^3 := one_le_pow₀ hr
  have hr4 : 1 ≤ r^4 := one_le_pow₀ hr
  have hr34 : r^3 ≤ r^4 := by
    rw [pow_succ r 3]
    exact le_mul_of_one_le_right (by positivity) hr
  let s₀ := γ*r^4
  have hsl' : s₀ ≤ 2*s := by dsimp [s₀]; linarith
  have hs₀ : 0<s₀ := by dsimp [s₀]; positivity
  have hs' : 0<s := by linarith
  have hsum0 : |z+w| ≤ H+2*L*r^3 := by
    calc
      _ = |(z-w)+2*w| := by congr 1; ring
      _ ≤ |z-w|+|2*w| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
        have hh := mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 2)
        exact add_le_add hd (by nlinarith only [hh])
  have hsum : |z+w| ≤ (H+2*L)*r^4 := by
    apply hsum0.trans
    have h1 := mul_le_mul_of_nonneg_left hr4 hH
    have h2 := mul_le_mul_of_nonneg_left hr34 (by positivity : 0 ≤ 2*L)
    nlinarith only [h1,h2]
  have hdiff : |z^2-w^2| ≤ H*(H+2*L)*r^4 := by
    rw [show z^2-w^2=(z-w)*(z+w) by ring,abs_mul]
    exact (mul_le_mul hd hsum (abs_nonneg _) hH).trans_eq (by ring)
  have hPart1 : |z^2-w^2|/(2*s) ≤ H*(H+2*L)/γ := by
    apply (div_le_iff₀ (by positivity : 0<2*s)).mpr
    calc
      _ ≤ H*(H+2*L)*r^4 := hdiff
      _ = (H*(H+2*L)/γ)*s₀ := by
        dsimp [s₀]
        field_simp [hγ.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hsl' (by positivity)
  have hw2 : w^2 ≤ (L*r^3)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg w) hw 2
  have hVar : |s₀-s| ≤ V*r^2 := by
    rw [abs_sub_comm]
    exact hs
  have hPart2 : w^2*|s₀-s|/(2*s*s₀) ≤ L^2*V/γ^2 := by
    apply (div_le_iff₀ (by positivity : 0<2*s*s₀)).mpr
    calc
      _ ≤ (L*r^3)^2*(V*r^2) := mul_le_mul hw2 hVar (abs_nonneg _) (sq_nonneg _)
      _ = (L^2*V/γ^2)*(s₀*s₀) := by dsimp [s₀]; field_simp [hγ.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsl' hs₀.le) (by positivity)
  have hEq : z^2/(2*s)-w^2/(2*s₀) =
      (z^2-w^2)/(2*s)+w^2*(s₀-s)/(2*s*s₀) := by
    field_simp [hs'.ne',hs₀.ne']
    ring
  change |z^2/(2*s)-w^2/(2*s₀)| ≤ _
  rw [hEq]
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_div,abs_of_pos (show 0<2*s by positivity),
    abs_of_pos (show 0<2*s*s₀ by positivity),abs_mul,abs_of_nonneg (sq_nonneg w)]
  exact add_le_add hPart1 hPart2

theorem window_square_bound {γ r H L z w s : ℝ} (hγ : 0<γ) (hr : 1 ≤ r)
    (hH : 0 ≤ H) (_hL : 0 ≤ L) (hd : |z-w| ≤ H) (hw : |w| ≤ L*r^3) (hs : γ*r^4/2 ≤ s) :
    z^2/s ≤ (2*(H+L)^2/γ)*r^2 := by
  have hr3 : 1 ≤ r^3 := one_le_pow₀ hr
  have hs' : 0<s := (by positivity : 0<γ*r^4/2).trans_le hs
  have hAbs : |z| ≤ (H+L)*r^3 := by
    calc
      _ = |(z-w)+w| := by ring_nf
      _ ≤ |z-w|+|w| := abs_add_le _ _
      _ ≤ _ := by nlinarith only [hd,hw,mul_le_mul_of_nonneg_left hr3 hH]
  have hz : z^2 ≤ ((H+L)*r^3)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg z) hAbs 2
  apply (div_le_iff₀ hs').mpr
  calc
    z^2 ≤ ((H+L)*r^3)^2 := hz
    _ = (2*(H+L)^2/γ*r^2)*(γ*r^4/2) := by field_simp [hγ.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)

def normalMass (mean v l h : ℝ) : ℝ :=
  (gaussianReal mean v.toNNReal (Icc l h)).toReal

theorem normalMass_nonneg (m v l h : ℝ) : 0 ≤ normalMass m v l h := ENNReal.toReal_nonneg

/-- A closed interval bound for the genuine Gaussian measure
whose mean and variance are those of the observed information. -/
theorem normalMass_upper {m v l h q : ℝ} (hv : 1 ≤ v) (hI : l ≤ h)
    (hquad : ∀ x∈Icc l h, q ≤ (x-m)^2/(2*v)) :
    normalMass m v l h ≤ (h-l)*exp (-q) := by
  have hv₀ : 0<v := by linarith
  have hv' : (v.toNNReal:ℝ)=v := Real.coe_toNNReal _ hv₀.le
  have hvn : v.toNNReal≠0 := by
    intro h
    rw [h,NNReal.coe_zero] at hv'
    exact hv₀.ne' hv'.symm
  have hp : 1 ≤ sqrt (2*π*v) := by
    rw [← sqrt_one]
    apply sqrt_le_sqrt
    nlinarith only [pi_gt_three, mul_nonneg (show 0 ≤ π by positivity) (sub_nonneg.mpr hv)]
  have H (x : ℝ) (hx : x∈Icc l h) : gaussianPDFReal m v.toNNReal x ≤ exp (-q) := by
    rw [gaussianPDFReal_def,hv']
    have hn : 0 ≤ (sqrt (2*π*v))⁻¹ := inv_nonneg.mpr (sqrt_nonneg _)
    have h₁ : (sqrt (2*π*v))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp
    have h₂ : exp (-(x-m)^2/(2*v)) ≤ exp (-q) := exp_le_exp.mpr (by simpa only [neg_div] using neg_le_neg (hquad x hx))
    exact (mul_le_mul h₁ h₂ (exp_pos _).le (by norm_num)).trans_eq (one_mul _)
  have hm := setIntegral_mono_on ((integrable_gaussianPDFReal m v.toNNReal).integrableOn)
    (integrableOn_const (by simp : volume (Icc l h) ≠ ∞)) measurableSet_Icc H
  have hn : 0 ≤ ∫ x in Icc l h, gaussianPDFReal m v.toNNReal x :=
    integral_nonneg (fun _ => gaussianPDFReal_nonneg _ _ _)
  unfold normalMass
  rw [gaussianReal_apply_eq_integral m hvn,ENNReal.toReal_ofReal hn]
  calc
    _ ≤ ∫ _ in Icc l h, exp (-q) := hm
    _ = _ := by
      simp [Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr hI)]

theorem normalMass_pos {m v l h : ℝ} (hv : 0<v) (hI : l<h) : 0<normalMass m v l h := by
  have hvn : v.toNNReal ≠ 0 := by
    intro hn
    have he := Real.coe_toNNReal v hv.le
    rw [hn,NNReal.coe_zero] at he
    exact hv.ne' he.symm
  have hf := (integrable_gaussianPDFReal m v.toNNReal).integrableOn (s := Icc l h)
  have hpos : 0 < ∫ x in Icc l h, gaussianPDFReal m v.toNNReal x := by
    apply (integral_pos_iff_support_of_nonneg (fun _ => gaussianPDFReal_nonneg _ _ _) hf).mpr
    have hS : Function.support (gaussianPDFReal m v.toNNReal)=univ := by
      ext x
      exact iff_of_true (gaussianPDFReal_pos m v.toNNReal x hvn).ne' (mem_univ x)
    rw [hS,Measure.restrict_apply_univ,Real.volume_Icc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hI)
  unfold normalMass
  rw [gaussianReal_apply_eq_integral m hvn,ENNReal.toReal_ofReal hpos.le]
  exact hpos

#print axioms exponent_error
#print axioms normalMass_upper

end
end FOY
