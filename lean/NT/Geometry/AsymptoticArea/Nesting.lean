import NT.Geometry.AsymptoticArea.Waists
import NT.Shared.VisualGeometry.Lorentz

open Real Set Filter MeasureTheory GromovVisual
open scoped Topology

namespace GromovArea
noncomputable section

def primitive (b r : ℝ) : ℝ := ∫ t in b..r, (Ioi b).indicator (speed b) t

theorem primitive_eq {b r : ℝ} (hr : b ≤ r) :
    primitive b r = ∫ t in b..r, speed b t := by
  unfold primitive
  rw [intervalIntegral.integral_of_le hr,intervalIntegral.integral_of_le hr]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  exact indicator_of_mem ht.1 _

theorem primitive_integrand (b : ℝ) (hb : 0 ≤ b) :
    Integrable ((Ioi b).indicator (speed b)) :=
  (integrable_indicator_iff measurableSet_Ioi).mpr (speed_integrable hb)

theorem primitive_continuous {b : ℝ} (hb : 0 ≤ b) : Continuous (primitive b) :=
  (primitive_integrand b hb).continuous_primitive b

theorem split_opening {b r : ℝ} (hb : 0 ≤ b) (hr : b ≤ r) :
    primitive b r + tail b r = opening b := by
  rw [primitive_eq hr]
  exact intervalIntegral.integral_interval_add_Ioi (speed_integrable hb)
    ((speed_integrable hb).mono_set (Ioi_subset_Ioi hr))

theorem speed_continuousAt {b r : ℝ} (hb : 0 < b) (hr : b < r) :
    ContinuousAt (speed b) r := by
  unfold speed
  apply ContinuousAt.div continuousAt_const (by unfold Q; fun_prop)
  exact (mul_pos (cosh_pos _) (sqrt_pos.mpr (radical_pos hb hr))).ne'

theorem primitive_deriv {b r : ℝ} (hb : 0 < b) (hr : b < r) :
    HasDerivAt (primitive b) (speed b r) r := by
  let f := (Ioi b).indicator (speed b)
  have hf : Integrable f := primitive_integrand b hb.le
  have hE : f =ᶠ[𝓝 r] speed b :=
    (lt_mem_nhds hr).mono fun t ht => indicator_of_mem ht _
  have hC := (speed_continuousAt hb hr).congr hE.symm
  have hD := intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable (a := b) (b := r))
    (hf.aestronglyMeasurable.stronglyMeasurableAtFilter) hC
  have he : f r= speed b r := indicator_of_mem hr _
  rw [he] at hD
  exact hD

theorem tail_cont {b : ℝ} (hb : 0 ≤ b) : ContinuousOn (tail b) (Ici b) :=
  (continuousOn_const.sub (primitive_continuous hb).continuousOn).congr
    (fun r hr => by linarith only [split_opening hb hr])

theorem tail_deriv {b r : ℝ} (hb : 0 < b) (hr : b < r) :
    HasDerivAt (tail b) (-speed b r) r := by
  have h := (primitive_deriv hb hr).const_sub (opening b)
  apply h.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hr] with u hu
  linarith only [split_opening hb.le hu.le]

theorem tail_positive_at {b r : ℝ} (hb : 0 < b) (hr : b ≤ r) : 0 < tail b r := by
  obtain rfl | h := hr.eq_or_lt
  · exact opening_pos hb
  · exact tail_pos hb h (speed_integrable hb.le)

theorem tail_le_opening {b r : ℝ} (hb : 0 < b) (hr : b ≤ r) : tail b r ≤ opening b := by
  have hh := split_opening hb.le hr
  have h : 0 ≤ primitive b r := by
    rw [primitive_eq hr,intervalIntegral.integral_of_le hr]
    apply integral_nonneg_of_ae
    exact (ae_restrict_iff' measurableSet_Ioc).mpr
      (Eventually.of_forall fun t ht => (speed_pos hb ht.1).le)
  linarith only [hh,h]

theorem speed_strict {b₁ b₂ t : ℝ} (h₁ : 0 < b₁) (h₂ : b₁ < b₂) (ht : b₂ < t) :
    speed b₁ t < speed b₂ t := by
  have hQ := Q_lt_Q h₁.le h₂
  have hp₁ := Q_pos h₁
  have hp₂ := Q_pos (h₁.trans h₂)
  have hh₁ := radical_pos h₁ (h₂.trans ht)
  have hh₂ := radical_pos (h₁.trans h₂) ht
  have hrad : Q t^2-Q b₂^2 ≤ Q t^2-Q b₁^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hQ) (add_pos hp₁ hp₂)]
  have hs := mul_le_mul_of_nonneg_left (sqrt_le_sqrt hrad) (cosh_pos t).le
  unfold speed
  calc
    _ < Q b₂ / (cosh t*sqrt (Q t^2-Q b₁^2)) :=
      div_lt_div_of_pos_right hQ (mul_pos (cosh_pos _) (sqrt_pos.mpr hh₁))
    _ ≤ _ := div_le_div_of_nonneg_left hp₂.le (mul_pos (cosh_pos _) (sqrt_pos.mpr hh₂)) hs

theorem tail_strict {b₁ b₂ r : ℝ} (h₁ : 0 < b₁) (h₂ : b₁ < b₂) (hR : b₂ ≤ r) :
    tail b₁ r < tail b₂ r := by
  have hI₁ := (speed_integrable h₁.le).mono_set (Ioi_subset_Ioi (h₂.le.trans hR))
  have hI₂ := (speed_integrable (h₁.trans h₂).le).mono_set (Ioi_subset_Ioi hR)
  have hAE : 0 ≤ᵐ[volume.restrict (Ioi r)] (fun t => speed b₂ t-speed b₁ t) :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht =>
      sub_nonneg.mpr (speed_strict h₁ h₂ (hR.trans_lt ht)).le)
  have hM := measure_mono (μ := volume.restrict (Ioi r))
    (show Ioi r ⊆ Function.support (fun t => speed b₂ t-speed b₁ t) from
      fun t ht => (sub_pos.mpr (speed_strict h₁ h₂ (hR.trans_lt ht))).ne')
  rw [Measure.restrict_apply measurableSet_Ioi,inter_self,Real.volume_Ioi] at hM
  have h := (integral_pos_iff_support_of_nonneg_ae hAE (hI₂.sub hI₁)).mpr
    (ENNReal.zero_lt_top.trans_le hM)
  rw [integral_sub hI₂ hI₁] at h
  exact sub_pos.mp h

def zEnd (a b : ℝ) (upper : Bool) (r : ℝ) : ℝ :=
  if upper then a-tail b r else -(a-tail b r)

def sphereCat (a b : ℝ) : Set Vec := {x | ∃ r ≥ b, ∃ (up : Bool) (θ : ℝ), x=X r (zEnd a b up r) θ}

theorem zEnd_bounds {a b r : ℝ} (hb : 0 < b) (hR : b ≤ r)
    (ha : opening b=a) (up : Bool) :
    -a < zEnd a b up r ∧ zEnd a b up r < a := by
  have h₁ := tail_positive_at hb hR
  have h₂ := tail_le_opening hb hR
  rw [ha] at h₂
  cases up <;> simp [zEnd] <;> constructor <;> linarith only [h₁,h₂]

theorem X_meridian_inj {r s z q θ φ : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (h : X r z θ = X s q φ) : r=s ∧ z=q := by
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  simp [X] at h1 h2 h3
  have he (r u : ℝ) : (sinh r*cos u)^2 + (sinh r*sin u)^2 = sinh r^2 := by
    have hT := congrArg (fun t : ℝ => sinh r^2*t) (sin_sq_add_cos_sq u)
    nlinarith only [hT]
  have he' := he r θ
  rw [h1,h2,he] at he'
  have hS : sinh r = sinh s := (sq_eq_sq₀ (sinh_nonneg_iff.mpr hr)
    (sinh_nonneg_iff.mpr hs)).mp he'.symm
  have hR := sinh_injective hS
  refine ⟨hR,sinh_injective ?_⟩
  rw [hR] at h3
  exact mul_left_cancel₀ (cosh_pos s).ne' h3

theorem nested_disjoint {a b₁ b₂ : ℝ} (h₁ : 0 < b₁) (h₂ : b₁ < b₂)
    (_hA₁ : opening b₁=a) (hA₂ : opening b₂=a) :
    Disjoint (sphereCat a b₁) (sphereCat a b₂) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨r,hr,u,θ,hx⟩ ⟨s,hs,v,φ,hy⟩
  have ⟨hRS,hZ⟩ := X_meridian_inj (h₁.le.trans hr) ((h₁.trans h₂).le.trans hs) (hx.symm.trans hy)
  subst s
  have h := tail_strict h₁ h₂ hs
  have hAt := tail_le_opening (h₁.trans h₂) hs
  rw [hA₂] at hAt
  cases u <;> cases v <;> simp [zEnd] at hZ <;> linarith only [h,hAt,hZ]

#print axioms nested_disjoint

end
end GromovArea
