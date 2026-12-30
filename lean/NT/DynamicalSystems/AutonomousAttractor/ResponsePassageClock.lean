import NT.DynamicalSystems.AutonomousAttractor.ResponseIsotopyAngle
import NT.DynamicalSystems.AutonomousAttractor.ClockRoofRegularity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace AutonomousStrange.BaseProjective

open Function Filter Set MeasureTheory
open scoped Topology
noncomputable section

/-- A normalized pulse supported strictly between the section collars.
Using the cutoff derivative supplies the integral normalization exactly. -/
def sectionPulse (s : ℝ) : ℝ := deriv sectionCutoff s

theorem sectionPulse_smooth : ContDiff ℝ chartSmoothOrder sectionPulse := by
  have hc : ContDiff ℝ (chartSmoothOrder+1) sectionCutoff := by
    simpa [chartSmoothOrder] using sectionCutoff_smooth
  exact hc.deriv'

theorem sectionCutoff_mono : Monotone sectionCutoff := by
  intro a b hab
  exact Real.smoothTransition.monotone (show 3*a-1≤3*b-1 by linarith only [hab])

theorem sectionPulse_nonneg (s : ℝ) : 0 ≤ sectionPulse s := sectionCutoff_mono.deriv_nonneg

theorem sectionPulse_zero_left {s : ℝ} (hs : s<1/3) : sectionPulse s=0 := by
  have he : sectionCutoff =ᶠ[𝓝 s] fun _ => (0:ℝ) := by
    filter_upwards [gt_mem_nhds hs] with x hx
    exact sectionCutoff_left hx.le
  simpa only [sectionPulse,deriv_const] using he.deriv_eq

theorem sectionPulse_zero_right {s : ℝ} (hs : (2/3:ℝ)<s) : sectionPulse s=0 := by
  have he : sectionCutoff =ᶠ[𝓝 s] fun _ => (1:ℝ) := by
    filter_upwards [lt_mem_nhds hs] with x hx
    exact sectionCutoff_right hx.le
  simpa only [sectionPulse,deriv_const] using he.deriv_eq

theorem sectionPulse_bounded : ∃ B : ℝ, 0≤B ∧ ∀ s, sectionPulse s≤B := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (1/3:ℝ)) (b := (2/3:ℝ))).bddAbove_image
    sectionPulse_smooth.continuous.continuousOn
  refine ⟨max B 0,le_max_right _ _,fun s => ?_⟩
  by_cases h : s∈Icc (1/3:ℝ) (2/3)
  · exact (hB ⟨s,h,rfl⟩).trans (le_max_left _ _)
  · rw [mem_Icc,not_and_or] at h
    rcases h with h|h
    · rw [sectionPulse_zero_left (lt_of_not_ge h)]
      exact le_max_right _ _
    · rw [sectionPulse_zero_right (lt_of_not_ge h)]
      exact le_max_right _ _

theorem sectionPulse_integral : (∫ s in (0:ℝ)..1, sectionPulse s)=1 := by
  have h := intervalIntegral.integral_deriv_eq_sub' sectionCutoff rfl
    (fun x _ => (sectionCutoff_smooth.differentiable (by simp)) x)
    (sectionPulse_smooth.continuous.continuousOn) (a := (0:ℝ)) (b := (1:ℝ))
  simpa only [sectionPulse,sectionCutoff_right (by norm_num : (2/3:ℝ)≤1),
    sectionCutoff_left (by norm_num : (0:ℝ)≤1/3),sub_zero] using h

/-- Physical time at phase s for a passage of prescribed total length R. -/
def passageTime (R s : ℝ) : ℝ := s+sectionCutoff s*(R-1)

theorem passageTime_joint_smooth :
    ContDiff ℝ chartSmoothOrder (fun z : ℝ×ℝ => passageTime z.1 z.2) :=
  contDiff_snd.add ((sectionCutoff_smooth.comp contDiff_snd).mul (contDiff_fst.sub contDiff_const))

theorem passageTime_deriv (R s : ℝ) :
    HasDerivAt (passageTime R) (1+sectionPulse s*(R-1)) s :=
  (hasDerivAt_id s).add (((sectionCutoff_smooth.differentiable (by simp)) s).hasDerivAt.mul_const _)

theorem passageTime_left (R : ℝ) {s : ℝ} (hs : s≤1/3) : passageTime R s=s := by
  simp [passageTime,sectionCutoff_left hs]

theorem passageTime_right (R : ℝ) {s : ℝ} (hs : (2/3:ℝ) ≤ s) :
    passageTime R s=s+(R-1) := by
  simp [passageTime,sectionCutoff_right hs]

theorem passageTime_zero (R : ℝ) : passageTime R 0=0 := passageTime_left R (by norm_num)
theorem passageTime_one (R : ℝ) : passageTime R 1=R := by
  rw [passageTime_right R (by norm_num : (2/3:ℝ)≤1)]
  ring

theorem passageSpeed_bounds {B R : ℝ} (hB : 0≤B) (hPulse : ∀ s, sectionPulse s≤B)
    (hClose : |R-1|≤(2*(B+1))⁻¹) (s : ℝ) :
    1+sectionPulse s*(R-1) ∈ Icc (1/2:ℝ) (3/2) := by
  have hQ : 0<(2*(B+1))⁻¹ := by positivity
  have hM : |sectionPulse s*(R-1)|≤1/2 := by
    rw [abs_mul,abs_of_nonneg (sectionPulse_nonneg s)]
    calc
      _ ≤ B*(2*(B+1))⁻¹ := mul_le_mul (hPulse s) hClose (abs_nonneg _) hB
      _ ≤ (B+1)*(2*(B+1))⁻¹ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hQ.le
      _ = 1/2 := by
        have hb : B+1≠0 := by positivity
        field_simp [hb]
  have ⟨hl,hu⟩ := abs_le.mp hM
  exact ⟨by linarith only [hl],by linarith only [hu]⟩

theorem passageTime_strictMono {B R : ℝ} (hB : 0≤B) (hPulse : ∀ s, sectionPulse s≤B)
    (hClose : |R-1|≤(2*(B+1))⁻¹) :
    StrictMono (passageTime R) := by
  apply strictMono_of_deriv_pos
  intro s
  rw [(passageTime_deriv R s).deriv]
  exact (by norm_num : (0:ℝ)<1/2).trans_le (passageSpeed_bounds hB hPulse hClose s).1

theorem passageTime_surjective (R : ℝ) : Surjective (passageTime R) := by
  intro t
  let lo := min 0 t
  let hi := max 1 (t-(R-1))
  have hl : lo≤0 := min_le_left _ _
  have hh : 1≤hi := le_max_left _ _
  have hRange : t∈Icc (passageTime R lo) (passageTime R hi) := by
    rw [passageTime_left R (hl.trans (by norm_num)),passageTime_right R ((by norm_num : (2/3:ℝ)≤1).trans hh)]
    exact ⟨min_le_right _ _,by linarith only [le_max_right (1:ℝ) (t-(R-1))]⟩
  have hcont : Continuous (passageTime R) :=
    passageTime_joint_smooth.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨s,_,hs⟩ := intermediate_value_Icc (hl.trans (zero_le_one.trans hh)) hcont.continuousOn hRange
  exact ⟨s,hs⟩

/-- The scalar passage clock has a continuous, strictly increasing inverse;
its phase interval [0,1] corresponds exactly to physical time [0,R]. -/
def passageTimeHomeomorph {B R : ℝ} (hB : 0≤B) (hPulse : ∀ s, sectionPulse s≤B)
    (hClose : |R-1|≤(2*(B+1))⁻¹) : ℝ ≃ₜ ℝ :=
  ((passageTime_strictMono hB hPulse hClose).orderIsoOfSurjective (passageTime R)
    (passageTime_surjective R)).toHomeomorph

theorem passageTime_maps_unit_interval {B R : ℝ} (hB : 0≤B) (hPulse : ∀ s, sectionPulse s≤B)
    (hClose : |R-1|≤(2*(B+1))⁻¹) :
    BijOn (passageTime R) (Icc 0 1) (Icc 0 R) := by
  have hm := passageTime_strictMono hB hPulse hClose
  have he (x : ℝ) : passageTime R x∈Icc 0 R ↔ x∈Icc 0 1 := by
    have h₀ : passageTime R 0≤passageTime R x ↔ 0≤x := hm.le_iff_le
    have h₁ : passageTime R x≤passageTime R 1 ↔ x≤1 := hm.le_iff_le
    rw [passageTime_zero] at h₀
    rw [passageTime_one] at h₁
    exact and_congr h₀ h₁
  refine ⟨fun x hx => (he x).2 hx,hm.injective.injOn,?_⟩
  intro t ht
  obtain ⟨x,hx⟩ := passageTime_surjective R t
  exact ⟨x,(he x).1 (hx.symm ▸ ht),hx⟩

/-- For a nonempty interval of roof coefficients, the literal cosine roof
can be implemented by a collared phase clock of speed bounded away from
zero. The passage time of one whole phase interval is exactly that roof. -/
theorem cosineRoof_passage_interval {q : ℕ→ℕ} (hq : StrictMono q) :
    ∃ ε>0, ∀ c : ℝ, 0<c → c<ε → ∀ x s,
      (∀ y, deriv (passageTime (cosineRoof q c x)) y ∈ Icc (1/2:ℝ) (3/2)) ∧
      BijOn (passageTime (cosineRoof q c x)) (Icc 0 1) (Icc 0 (cosineRoof q c x)) ∧
      HasDerivAt (passageTime (cosineRoof q c x))
        (1+sectionPulse s*(cosineRoof q c x-1)) s := by
  obtain ⟨B,hB,hPulse⟩ := sectionPulse_bounded
  let W := ∑' j, clockWeight q j
  have hW : 0≤W := tsum_nonneg fun _ => (weight_pos _ _).le
  let D := (2*(B+1))⁻¹
  have hD : 0<D := by unfold D; positivity
  refine ⟨D/(W+1),by positivity,?_⟩
  intro c hc hcε x s
  have hR : |cosineRoof q c x-1|≤D := calc
    _ ≤ |c| *W := cosineRoof_abs_sub_one hq c x
    _ ≤ (D/(W+1))*W := by rw [abs_of_pos hc]; exact mul_le_mul_of_nonneg_right hcε.le hW
    _ ≤ (D/(W+1))*(W+1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
    _ = D := div_mul_cancel₀ _ (by positivity)
  refine ⟨fun y => ?_,passageTime_maps_unit_interval hB hPulse hR,passageTime_deriv _ _⟩
  rw [(passageTime_deriv _ _).deriv]
  exact passageSpeed_bounds hB hPulse hR y

#print axioms sectionPulse_smooth
#print axioms sectionPulse_integral
#print axioms passageTimeHomeomorph
#print axioms cosineRoof_passage_interval

end
end AutonomousStrange.BaseProjective
