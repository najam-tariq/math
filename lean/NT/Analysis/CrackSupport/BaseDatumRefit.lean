import NT.Analysis.CrackSupport.Datum
import NT.Analysis.CrackSupport.RefitWeak
import NT.Analysis.CrackSupport.RefitSlopeMaximum

open Set Filter MeasureTheory Real
open scoped Topology Interval

namespace MumfordShah
noncomputable section

/-- A global slope bound on the literal unperturbed datum. This uses the
actual disjoint dyadic supports rather than a bound on an auxiliary datum. -/
theorem baseDatum_slope_bounds (x : ℝ) : 0 < slope x ∧ slope x < 2 := by
  by_cases hx : ∃ j, InHalo j x
  · obtain ⟨j,hj⟩ := hx
    have hp := (eta_pos j).le
    have he : siteEta j ≤ 1/2 := (eta_le_center j).trans (center_le j)
    have hc : siteEta j^3 ≤ (1/2 : ℝ)^3 := pow_le_pow_left₀ hp he _
    let t := (x-center j)/radius j
    have h₁ : 0 ≤ siteEta j * bump.f t := mul_nonneg hp (bump.nonneg t)
    have h₂ : siteEta j * bump.f t ≤ siteEta j := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (bump.leOne t) hp
    have h₃ : 0 ≤ siteEta j^3 * halo.f t := mul_nonneg (pow_nonneg hp _) (halo.nonneg t)
    have h₄ : siteEta j^3 * halo.f t ≤ siteEta j^3 := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (halo.leOne t) (pow_nonneg hp 3)
    rw [local_slope hj]
    change 0 < 1+(siteEta j*bump.f t-siteEta j^3*halo.f t) ∧
      1+(siteEta j*bump.f t-siteEta j^3*halo.f t)<2
    constructor <;> linarith only [h₁,h₂,h₃,h₄,he,hc]
  · have hz (j : ℕ) : slopeTerm j x = 0 := by
      have h := outside_coordinate (fun hj => hx ⟨j,hj⟩)
      rw [slopeTerm,bump.zero _ ((by norm_num : (1:ℝ)≤14).trans h),halo.zero _ h]
      ring
    simp [slope,hz]

theorem baseDatum_continuous_refit : Continuous baseDatum :=
  continuous_iff_continuousAt.mpr fun x => (baseDatum_derivative x).continuousAt

/-- Testing a refit by the actual datum on an interval. -/
def baseTrial (a b : ℝ) : SegmentFit a b where
  f := baseDatum
  d := slope
  cont := baseDatum_continuous_refit.continuousOn
  derivative := fun x _ => baseDatum_derivative x
  d_int := slope_continuous.intervalIntegrable _ _
  sq_int := (slope_continuous.pow 2).intervalIntegrable _ _

private theorem baseTrial_bulk_le (μ : ℝ) {a b : ℝ} (hab : a≤b) :
    (baseTrial a b).bulk μ baseDatum ≤ 4*(b-a) := by
  unfold SegmentFit.bulk
  have he : (fun x => ((baseTrial a b).d x)^2+μ^2*((baseTrial a b).f x-baseDatum x)^2) =
      fun x => (slope x)^2 := by
    funext x
    simp [baseTrial]
  rw [he]
  have h := intervalIntegral.integral_mono_on (μ := volume) hab ((slope_continuous.pow 2).intervalIntegrable a b)
    (continuous_const.intervalIntegrable a b) (fun x _ => by
      obtain ⟨h₀,h₂⟩ := baseDatum_slope_bounds x
      change (slope x)^2 ≤ (4:ℝ)
      calc
        _ ≤ (2:ℝ)^2 := pow_le_pow_left₀ h₀.le h₂.le 2
        _ = _ := by norm_num)
  simpa [intervalIntegral.integral_const,smul_eq_mul,mul_comm] using h

/-- All comparison bounds for the unperturbed datum on a free segment. -/
theorem baseDatum_neumann_bounds {μ a b : ℝ} (hμ : 0<μ) (hab : a<b) :
    let u := neumannRefit μ a b baseDatum baseDatum_continuous_refit
    (∀ t ∈ Icc a b, 0 ≤ u.d t ∧ u.d t ≤ 2) ∧
      0 ≤ bulk μ a b baseDatum u ∧ bulk μ a b baseDatum u ≤ 4*(b-a) := by
  let u := neumannRefit μ a b baseDatum baseDatum_continuous_refit
  have hf : Fitted μ baseDatum u a b := neumannRefit_fitted μ a b baseDatum_continuous_refit
  have hd := fitted_slope_bounds hab hμ (show (0:ℝ)≤2 by norm_num) hf
    (fun t _ => baseDatum_derivative t) (fun t _ => ⟨(baseDatum_slope_bounds t).1.le,(baseDatum_slope_bounds t).2.le⟩)
    (Or.inl (neumannRefit_endpoints hμ hab baseDatum_continuous_refit))
  refine ⟨hd,?_,?_⟩
  · apply intervalIntegral.integral_nonneg_of_forall hab.le
    intro t
    positivity
  · exact (neumannRefit_minimizes_weak hμ hab baseDatum_continuous_refit (baseTrial a b)).trans (baseTrial_bulk_le μ hab.le)

/-- The same derivative and energy bounds for the actual matching twist,
with no cut in the fundamental interval. -/
theorem baseDatum_twisted_bounds {μ a b : ℝ} (hμ : 0<μ) (hab : a<b) :
    let u := twistedRefit μ a b (baseDatum b-baseDatum a) baseDatum baseDatum_continuous_refit
    (∀ t ∈ Icc a b, 0 ≤ u.d t ∧ u.d t ≤ 2) ∧
      0 ≤ bulk μ a b baseDatum u ∧ bulk μ a b baseDatum u ≤ 4*(b-a) := by
  let Δ := baseDatum b-baseDatum a
  let u := twistedRefit μ a b Δ baseDatum baseDatum_continuous_refit
  have hf : Fitted μ baseDatum u a b := twistedRefit_fitted μ a b Δ baseDatum_continuous_refit
  obtain ⟨hv,he⟩ := twistedRefit_endpoints hμ hab Δ baseDatum_continuous_refit
  have hd := fitted_slope_bounds hab hμ (show (0:ℝ)≤2 by norm_num) hf
    (fun t _ => baseDatum_derivative t) (fun t _ => ⟨(baseDatum_slope_bounds t).1.le,(baseDatum_slope_bounds t).2.le⟩)
    (Or.inr ⟨he.symm,hv⟩)
  refine ⟨hd,?_,?_⟩
  · apply intervalIntegral.integral_nonneg_of_forall hab.le
    intro t
    positivity
  · exact (twistedRefit_minimizes_weak hμ hab baseDatum_continuous_refit (baseTrial a b) (hΔ := rfl)).trans
      (baseTrial_bulk_le μ hab.le)

/-- The optimized free-interval cost extended by zero at a collision. -/
def baseIntervalCost (μ : ℝ) (ab : ℝ × ℝ) : ℝ :=
  if ab.1 < ab.2 then bulk μ ab.1 ab.2 baseDatum
    (neumannRefit μ ab.1 ab.2 baseDatum baseDatum_continuous_refit) else 0

/-- Colliding endpoints contribute zero continuously, even though the
particular boundary-coefficient formula divides by the interval length. -/
theorem baseIntervalCost_continuousAt_collision {μ : ℝ} (hμ : 0<μ) (x : ℝ) :
    ContinuousAt (baseIntervalCost μ) (x,x) := by
  have h₀ : baseIntervalCost μ (x,x) = 0 := if_neg (lt_irrefl _)
  have hb (ab : ℝ × ℝ) : 0 ≤ baseIntervalCost μ ab ∧ baseIntervalCost μ ab ≤ 4*max (ab.2-ab.1) 0 := by
    by_cases h : ab.1 < ab.2
    · have hv := (baseDatum_neumann_bounds hμ h).2
      simpa [baseIntervalCost,h,max_eq_left (sub_nonneg.mpr h.le)] using hv
    · exact ⟨by simp [baseIntervalCost,h], by simp [baseIntervalCost,h]⟩
  have h : Continuous (fun ab : ℝ × ℝ => (4:ℝ)*max (ab.2-ab.1) 0) :=
    continuous_const.mul ((continuous_snd.sub continuous_fst).max continuous_const)
  have he : Tendsto (fun ab : ℝ × ℝ => (4:ℝ)*max (ab.2-ab.1) 0) (𝓝 (x,x)) (𝓝 0) := by
    simpa using (h.continuousAt (x := (x,x))).tendsto
  rw [ContinuousAt,h₀]
  exact squeeze_zero (fun ab => (hb ab).1) (fun ab => (hb ab).2) he

#print axioms baseDatum_slope_bounds
#print axioms baseDatum_neumann_bounds
#print axioms baseDatum_twisted_bounds
#print axioms baseIntervalCost_continuousAt_collision

end
end MumfordShah
