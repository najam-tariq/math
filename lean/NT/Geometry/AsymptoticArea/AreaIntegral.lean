import NT.Geometry.AsymptoticArea.Bands

open Real Set Filter MeasureTheory GromovVisual
open scoped Topology

namespace GromovArea
noncomputable section

def excess (b r : ℝ) : ℝ := sinh r*(sqrt (1+(cosh r*speed b r)^2)-1)

def catArcArea (b r : ℝ) : ℝ :=
  2*π*(∫ t in b..r, sinh t*sqrt (1+(cosh t*speed b t)^2))

def planeDiskArea (r : ℝ) : ℝ := 2*π*(cosh r-1)

theorem simple_sqrt (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ sqrt (1+x^2)-1 ∧ sqrt (1+x^2)-1 ≤ x ∧ sqrt (1+x^2)-1 ≤ x^2 := by
  refine ⟨sub_nonneg.mpr (by
    calc 1 = sqrt 1 := sqrt_one.symm
         _ ≤ sqrt (1+x^2) := sqrt_le_sqrt (by linarith only [sq_nonneg x])),?_,?_⟩
  · have h : sqrt (1+x^2) ≤ 1+x := sqrt_le_iff.mpr ⟨by linarith,by nlinarith only [hx]⟩
    linarith
  · have h : sqrt (1+x^2) ≤ 1+x^2 := sqrt_le_iff.mpr
      ⟨by positivity,by nlinarith only [sq_nonneg x,sq_nonneg (x^2)]⟩
    linarith

theorem excess_nonneg {b r : ℝ} (hb : 0<b) (hr : b<r) : 0≤excess b r :=
  mul_nonneg (sinh_nonneg_iff.mpr (hb.trans hr).le)
    (simple_sqrt _ (mul_nonneg (cosh_pos _).le (speed_pos hb hr).le)).1

theorem excess_integrable {b : ℝ} (hb : 0<b) : IntegrableOn (excess b) (Ioi b) := by
  let T := b+1
  have hT : b < T := by dsimp [T]; linarith
  have hm : Measurable (excess b) := by unfold excess speed Q; fun_prop
  rw [← Ioc_union_Ioi_eq_Ioi hT.le]
  apply IntegrableOn.union
  · let M := sinh T*cosh T
    have HI := (speed_integrable hb.le).mono_set (Ioc_subset_Ioi_self : Ioc b T ⊆ Ioi b)
    apply Integrable.mono' (HI.const_mul M) hm.aestronglyMeasurable
    apply (ae_restrict_iff' measurableSet_Ioc).mpr
    refine Eventually.of_forall fun t ht => ?_
    have ht₀ : 0 ≤ t := (hb.trans ht.1).le
    have hS := sinh_le_sinh.mpr ht.2
    have hC : cosh t ≤ cosh T := cosh_le_cosh.mpr (by
      simpa [abs_of_nonneg ht₀,abs_of_pos (hb.trans hT)] using ht.2)
    have hP := (speed_pos hb ht.1).le
    have hE := (simple_sqrt _ (mul_nonneg (cosh_pos t).le hP)).2.1
    rw [Real.norm_of_nonneg (excess_nonneg hb ht.1)]
    calc
      excess b t ≤ sinh t*(cosh t*speed b t) :=
        mul_le_mul_of_nonneg_left hE (sinh_nonneg_iff.mpr ht₀)
      _ = (sinh t*cosh t)*speed b t := (mul_assoc ..).symm
      _ ≤ M*speed b t := mul_le_mul_of_nonneg_right
        (mul_le_mul hS hC (cosh_pos _).le (sinh_nonneg_iff.mpr (hb.trans hT).le)) hP
  · obtain ⟨K,hK,hfast⟩ := speed_fast b hb
    apply Integrable.mono' ((integrableOn_exp_mul_Ioi (by norm_num : (-3:ℝ)<0) T).const_mul (K^2))
      hm.aestronglyMeasurable
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    refine Eventually.of_forall fun t ht => ?_
    have H := (hfast t ht.le).2
    have hbt := hT.trans ht
    have hS := (sinh_lt_cosh t).le.trans (cosh_le_exp (hb.trans hbt).le)
    have hP := mul_nonneg (cosh_pos t).le (speed_pos hb hbt).le
    rw [Real.norm_of_nonneg (excess_nonneg hb hbt)]
    calc
      _ ≤ sinh t*(cosh t*speed b t)^2 :=
        mul_le_mul_of_nonneg_left (simple_sqrt _ hP).2.2 (sinh_nonneg_iff.mpr (hb.trans hbt).le)
      _ ≤ exp t*(K*exp (-2*t))^2 :=
        mul_le_mul hS (pow_le_pow_left₀ hP H 2) (sq_nonneg _) (exp_pos _).le
      _ = K^2 * exp (-3*t) := by
        rw [mul_pow,pow_two (exp (-2*t)),← exp_add]
        calc
          exp t * (K^2 * exp (-2*t+-2*t)) = K^2*(exp t*exp (-2*t+-2*t)) := by ring
          _ = _ := by rw [← exp_add,show t+(-2*t+-2*t) = -3*t by ring]

theorem cat_area_uniform {b : ℝ} (hb : 0<b) :
    ∃ M ≥ 0, ∀ r≥b, |catArcArea b r - 2*π*cosh r| ≤ M := by
  let D := ∫ t in Ioi b, excess b t
  have hnon : 0 ≤ᵐ[volume.restrict (Ioi b)] excess b :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun _ ht => excess_nonneg hb ht)
  have hD : 0 ≤ D := integral_nonneg_of_ae hnon
  refine ⟨2*π*(D+cosh b),by positivity,fun r hr => ?_⟩
  have hi := (excess_integrable hb).mono_set (Ioc_subset_Ioi_self : Ioc b r ⊆ Ioi b)
  have hig : IntervalIntegrable (excess b) volume b r := (intervalIntegrable_iff_integrableOn_Ioc_of_le hr).mpr hi
  have hsin : (∫ t in b..r, sinh t) = cosh r-cosh b :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_cosh t)
      (continuous_sinh.intervalIntegrable _ _)
  have hre : catArcArea b r - 2*π*cosh r =
      2*π*((∫ t in b..r, excess b t)-cosh b) := by
    unfold catArcArea
    have hIdent (t : ℝ) : sinh t*sqrt (1+(cosh t*speed b t)^2)=sinh t+excess b t := by
      unfold excess; ring
    simp_rw [hIdent]
    rw [intervalIntegral.integral_add (continuous_sinh.intervalIntegrable _ _) hig,hsin]
    ring
  have hi₀ : 0 ≤ ∫ t in b..r, excess b t := by
    rw [intervalIntegral.integral_of_le hr]
    exact integral_nonneg_of_ae ((ae_restrict_iff' measurableSet_Ioc).mpr
      (Eventually.of_forall fun _ ht => excess_nonneg hb ht.1))
  have hiD : (∫ t in b..r, excess b t) ≤ D := by
    rw [intervalIntegral.integral_of_le hr]
    exact setIntegral_mono_set (excess_integrable hb) hnon
      (Eventually.of_forall fun _ h => Ioc_subset_Ioi_self h)
  rw [hre,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*π)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact abs_le.mpr ⟨by linarith only [hD,hi₀],by linarith only [hiD,cosh_pos b]⟩

theorem cosh_cutoff_diff {R x y : ℝ} (hx : x ∈ Icc 0 R) (hy : y ∈ Icc 0 R) :
    |cosh x-cosh y| ≤ exp R*|x-y| := by
  have h := (convex_Icc 0 R).norm_image_sub_le_of_norm_deriv_le
    (f := cosh) (C := exp R) (fun u _ => (hasDerivAt_cosh u).differentiableAt)
    (fun u hu => by
      rw [Real.deriv_cosh,Real.norm_eq_abs,abs_of_nonneg (sinh_nonneg_iff.mpr hu.1)]
      exact ((sinh_lt_cosh u).le.trans (cosh_le_exp hu.1)).trans (exp_le_exp.mpr hu.2))
    hy hx
  simpa [Real.norm_eq_abs] using h

theorem band_area_fast {R r₁ r₂ z₁ z₂ K : ℝ} (hR : 0≤R) (hK : 0≤K)
    (hr₁ : r₁ ∈ Icc 0 R) (hr₂ : r₂ ∈ Icc 0 R)
    (hr : |r₂-r₁|≤2*(K*exp (-3*R))) (hz : |z₂-z₁|≤K*exp (-3*R)) :
    bandArea r₁ r₂ z₁ z₂ ≤ 6*π*K*exp (-R) := by
  have hs := band_estimate (z₁ := z₁) (z₂ := z₂) hr₁ hr₂
  have h₁ := mul_le_mul_of_nonneg_left (add_le_add hr
    (mul_le_mul_of_nonneg_left hz (exp_pos R).le)) (exp_pos R).le
  have h₂ := hs.2.trans (mul_le_mul_of_nonneg_left h₁ (show 0≤2*π by positivity))
  have e₁ : exp R*exp (-3*R) = exp (-2*R) := by rw [← exp_add]; congr 1; ring
  have e₂ : exp R*(exp R*exp (-3*R)) = exp (-R) := by
    rw [e₁,← exp_add,show R+-2*R= -R by ring]
  have e₃ : exp (-2*R) ≤ exp (-R) := exp_le_exp.mpr (by linarith)
  have hE : 2*π*(exp R*(2*(K*exp (-3*R))+exp R*(K*exp (-3*R)))) =
      2*π*K*(2*exp (-2*R)+exp (-R)) := by
    rw [← e₁,← e₂]; ring
  rw [hE] at h₂
  exact h₂.trans (by
    have hh := mul_le_mul_of_nonneg_left e₃ (show 0≤4*π*K by positivity)
    nlinarith only [hh])

#print axioms cat_area_uniform
#print axioms band_area_fast

end
end GromovArea
