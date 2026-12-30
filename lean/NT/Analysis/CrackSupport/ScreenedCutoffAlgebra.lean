import NT.Analysis.CrackSupport.Neumann

open Real

namespace MumfordShah

/-- Complete the square for a multiplier in a screened Dirichlet term.
Here a and b are the two derivatives of the residual, u its value,
χ the multiplier, q its horizontal derivative, and η the allowed error.
The conclusion is pointwise and does not assume an Euler–Lagrange equation. -/
theorem screened_cutoff_energy_bound {χ q μ η : ℝ} (hχ₀ : 0≤χ) (hχ₁ : χ≤1)
    (hη : 0≤η) (hq : q^2 ≤ (1-χ^2)*(μ^2*(1-χ^2)+η)) (a b u : ℝ) :
    (χ*a+q*u)^2+(χ*b)^2+μ^2*(χ*u)^2 ≤ a^2+b^2+μ^2*u^2+η*u^2 := by
  by_cases hχ : χ=1
  · subst χ
    have hq0 : q=0 := by
      norm_num at hq
      nlinarith only [hq,sq_nonneg q]
    subst q
    simp only [one_mul,zero_mul,add_zero]
    exact le_add_of_nonneg_right (mul_nonneg hη (sq_nonneg u))
  have hχ' : χ<1 := lt_of_le_of_ne hχ₁ hχ
  let d := 1-χ^2
  have hd : 0<d := by
    have h : χ^2<1 := (pow_lt_pow_left₀ hχ' hχ₀ (by norm_num : (2:ℕ)≠0)).trans_eq (one_pow 2)
    exact sub_pos.mpr h
  have hComp : d*((χ*a+q*u)^2-a^2) ≤ q^2*u^2 := by
    have he : q^2*u^2-d*((χ*a+q*u)^2-a^2) = (d*a-χ*q*u)^2 := by dsimp [d]; ring
    exact sub_nonneg.mp (he.symm ▸ sq_nonneg (d*a-χ*q*u))
  have hB : d*((χ*a+q*u)^2-a^2) ≤ d*((μ^2*d+η)*u^2) := by
    have hh := mul_le_mul_of_nonneg_right hq (sq_nonneg u)
    change _ ≤ d*(μ^2*d+η)*u^2 at hh
    exact hComp.trans (by simpa only [mul_assoc] using hh)
  have hA : (χ*a+q*u)^2-a^2 ≤ (μ^2*d+η)*u^2 := by
    by_contra! h
    exact (not_lt_of_ge hB) (mul_lt_mul_of_pos_left h hd)
  have hb : (χ*b)^2 ≤ b^2 := by
    rw [mul_pow]
    have h := pow_le_pow_left₀ hχ₀ hχ₁ 2
    simpa only [one_pow,one_mul] using mul_le_mul_of_nonneg_right h (sq_nonneg b)
  have he : (χ*a+q*u)^2-a^2-(μ^2*d+η)*u^2 =
      (χ*a+q*u)^2+μ^2*(χ*u)^2-(a^2+μ^2*u^2+η*u^2) := by dsimp [d]; ring
  linarith only [hA,hb,he]

/-- A collar core with speed |q| at most μ(1−χ) cannot increase the
screened energy, irrespective of the residual's values or derivatives. -/
theorem screened_cutoff_core {χ q μ : ℝ} (hχ₀ : 0≤χ) (hχ₁ : χ≤1) (hμ : 0≤μ)
    (hq : |q|≤μ*(1-χ)) (a b u : ℝ) :
    (χ*a+q*u)^2+(χ*b)^2+μ^2*(χ*u)^2 ≤ a^2+b^2+μ^2*u^2 := by
  have h1 : 1-χ ≤ 1-χ^2 := by
    nlinarith only [mul_nonneg hχ₀ (sub_nonneg.mpr hχ₁)]
  have h2 : |q|≤μ*(1-χ^2) := hq.trans (mul_le_mul_of_nonneg_left h1 hμ)
  have h3 := pow_le_pow_left₀ (abs_nonneg q) h2 2
  rw [sq_abs] at h3
  have hQ : q^2 ≤ (1-χ^2)*(μ^2*(1-χ^2)+(0:ℝ)) := by
    have he : (μ*(1-χ^2))^2=(1-χ^2)*(μ^2*(1-χ^2)+(0:ℝ)) := by ring
    exact h3.trans_eq he
  simpa only [zero_mul,add_zero] using screened_cutoff_energy_bound hχ₀ hχ₁ le_rfl hQ a b u

/-- For χ = 1−z²e, in the outer transition region, the exponentially
small factor e controls the error even at points where χ approaches one.
The two derivative factors satisfy |a|≤μ and |b|≤C. -/
theorem screened_cutoff_tail {z e E a b μ C : ℝ}
    (hz₀ : 0≤z) (hz₁ : z≤1) (he₀ : 0≤e) (he₁ : e≤1) (heE : e≤E)
    (ha : |a|≤μ) (hb : |b|≤C)
    (p s u : ℝ) :
    let χ := 1-z^2*e
    let q := z*e*(z*a-2*b)
    (χ*p+q*u)^2+(χ*s)^2+μ^2*(χ*u)^2 ≤
      p^2+s^2+μ^2*u^2+(E*(μ+2*C)^2)*u^2 := by
  dsimp only
  let χ := 1-z^2*e
  let q := z*e*(z*a-2*b)
  let η := E*(μ+2*C)^2
  have hz2 : z^2≤1 := by simpa only [one_pow] using pow_le_pow_left₀ hz₀ hz₁ 2
  have hze : 0≤z^2*e := mul_nonneg (sq_nonneg _) he₀
  have hze1 : z^2*e≤1 := mul_le_one₀ hz2 he₀ he₁
  have hc0 : 0≤χ := sub_nonneg.mpr hze1
  have hc1 : χ≤1 := sub_le_self _ hze
  have hGap : z^2*e≤1-χ^2 := by
    change z^2*e≤1-(1-z^2*e)^2
    nlinarith only [mul_nonneg hze (sub_nonneg.mpr hze1)]
  have hη : 0≤η := mul_nonneg (he₀.trans heE) (sq_nonneg _)
  have hFactor : |z*a-2*b|≤μ+2*C := by
    have h₁ := abs_add_le (z*a) (-(2*b))
    rw [← sub_eq_add_neg,abs_neg,abs_mul,abs_mul,abs_of_nonneg hz₀,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at h₁
    have h₂ : z*|a|≤μ := (mul_le_mul_of_nonneg_right hz₁ (abs_nonneg _)).trans (by simpa using ha)
    linarith only [h₁,h₂,hb]
  have hq : q^2≤(z^2*e)*η := by
    have hF := pow_le_pow_left₀ (abs_nonneg _) hFactor 2
    rw [sq_abs] at hF
    have hq0 : q^2 = (z^2*e)*(e*(z*a-2*b)^2) := by dsimp [q]; ring
    have h₁ := mul_le_mul_of_nonneg_left hF he₀
    have h₂ := mul_le_mul_of_nonneg_right heE (sq_nonneg (μ+2*C))
    rw [hq0]
    exact mul_le_mul_of_nonneg_left (h₁.trans h₂) hze
  have hQ : q^2≤(1-χ^2)*(μ^2*(1-χ^2)+η) := calc
    q^2 ≤ (z^2*e)*η := hq
    _ ≤ (1-χ^2)*η := mul_le_mul_of_nonneg_right hGap hη
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (mul_nonneg (sq_nonneg μ) (hze.trans hGap))) (hze.trans hGap)
  exact screened_cutoff_energy_bound hc0 hc1 hη hQ p s u

#print axioms screened_cutoff_energy_bound
#print axioms screened_cutoff_core
#print axioms screened_cutoff_tail

end MumfordShah
