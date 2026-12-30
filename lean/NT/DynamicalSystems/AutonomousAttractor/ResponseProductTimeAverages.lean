import NT.DynamicalSystems.AutonomousAttractor.RoofTimeAverages
import NT.DynamicalSystems.AutonomousAttractor.CosineRoofAverage
import NT.DynamicalSystems.AutonomousAttractor.ResponseProductInvariantMeasure

namespace AutonomousStrange.BaseProjective

open Filter Function Set MeasureTheory
open scoped Topology
noncomputable section

open ResponseTriangular

variable (p : Parameter) (i : SmoothResponseChoice) (d : ClockDenominators)
  (line : UnitAddCircle→UnitAddCircle)
  (c : ℝ) {B : ℝ} (hB : 0≤B) (hPulse : ∀ s, sectionPulse s≤B)
  (hR : ∀ x, |cosineRoof d.q c x-1|≤(2*(B+1))⁻¹)

local notation "C" => productRoof p d.beta i d.strict c hB hR
local notation "D" => sourceResponseClock p d c hB hR
local notation "F" => roofToProduct p d.beta i d.strict c hB hPulse hR
local notation "G" => productToRoof p d.beta i d.strict c hB hPulse hR
local notation "T" => productTime p d.beta i d.strict c hB hPulse hR
local notation "L" => invariantSectionLift p i line
local notation "J" => invariantFlowLift p i d line c hB hPulse hR
local notation "μ" => sourceResponseMeasure p d c hB hR
local notation "ν" => invariantProductMeasure p i d line c hB hPulse hR
local notation "μ₀" => ClockDenominators.sectionHaar

/-- The actual product flow has asymptotic mean section-return time one
from each section phase. No almost-everywhere hypothesis is needed. -/
theorem responseRoof_height_average_one (hβ : Irrational d.beta) (x : SectionState) :
    Tendsto (fun n : ℕ => (C).height x (n:ℤ)/(n:ℝ)) atTop (𝓝 1) := by
  obtain ⟨q,hq⟩ := reduceSection_openQuotient.surjective x
  subst x
  have h := roofSum_average_one d.strict d.pos hβ c q.1.2
  simpa only [responseClock_height_nat] using h

/-- Fubini identifies the integral for the actual product probability with
the Haar average of the original section-passage integral. -/
theorem invariantProductMeasure_integral_eq_passage (hmeas : Measurable line)
    (f : ProductPhaseSpace→ℝ) (hf : Continuous f) {A : ℝ} (hA : ∀ z, |f z|≤A) :
    (∫ z, f z ∂ν)=∫ a, (C).passageIntegral (f ∘ F) (L a) ∂μ₀ := by
  let S := roofStrip (D).roof
  have hS : MeasurableSet S := measurableSet_roofStrip (D).roof_measurable
  have hJ := measurable_invariantFlowLift p i d line c hB hPulse hR hmeas
  haveI : IsFiniteMeasure μ := (D).roofStrip_restrict_finite μ₀ (3/2)
    (fun a => productRoof_upper p d.beta i d.strict c hB hR (L a))
  let g := f ∘ J
  have hg : Integrable g μ :=
    (integrable_const A).mono' (hf.measurable.comp hJ).aestronglyMeasurable
      (Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hA (J z))
  have hi : Integrable (S.indicator g) ((μ₀).prod volume) :=
    (integrable_indicator_iff hS).2 hg
  have he : (∫ z, f z ∂ν) = ∫ z, g z ∂μ :=
    integral_map hJ.aemeasurable hf.aestronglyMeasurable
  rw [he]
  change (∫ z in S, g z ∂((μ₀).prod volume))=_
  rw [← integral_indicator hS,integral_prod _ hi]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro a
  have hRoof : (D).roof a=(C).roof (L a) := rfl
  have hPos : 0≤(C).roof (L a) := (C).lower_pos.le.trans ((C).lower_le _)
  have hEq (s : ℝ) : S.indicator g (a,s) =
      (Ico 0 ((C).roof (L a))).indicator (fun t => f (F ((C).normalize (L a,t)))) s := by
    have hs : (a,s)∈S ↔ s∈Ico 0 ((C).roof (L a)) := by
      change (0 ≤ s ∧ s < (D).roof a) ↔ (0 ≤ s ∧ s < (C).roof (L a))
      rw [hRoof]
    by_cases hm : (a,s)∈S
    · rw [indicator_of_mem hm,indicator_of_mem (hs.mp hm)]
      rfl
    · rw [indicator_of_notMem hm,indicator_of_notMem (hs.not.mp hm)]
  simp_rw [hEq]
  rw [integral_indicator measurableSet_Ico,integral_Ico_eq_integral_Ioc]
  exact (intervalIntegral.integral_of_le hPos).symm

/-- For any starting point where the original section passage averages
converge to the stated Haar average, the actual physical-time average
converges to the invariant product probability. -/
theorem invariantProductMeasure_timeAverage_of_section (hmeas : Measurable line)
    (hβ : Irrational d.beta) (f : ProductPhaseSpace→ℝ) (hf : Continuous f)
    {A : ℝ} (hA : ∀ z, |f z|≤A) (y : ProductPhaseSpace)
    (hSection : Tendsto
      (fun n : ℕ => (C).sectionPassageSum (f ∘ F) (G y).val.1 n/(n:ℝ)) atTop
      (𝓝 (∫ a, (C).passageIntegral (f ∘ F) (L a) ∂μ₀))) :
    Tendsto (fun t : ℝ => (∫ s in (0:ℝ)..t, f (T s y))/t) atTop (𝓝 (∫ z, f z ∂ν)) := by
  have hF : Continuous F := (responseProductHomeomorph p d.beta i d.strict c hB hPulse hR).continuous
  have h := (C).timeAverage_tendsto_of_section (f ∘ F) (hf.comp hF) (fun x => hA (F x))
    (productRoof_upper p d.beta i d.strict c hB hR) (G y) zero_lt_one hSection
    (responseRoof_height_average_one p i d c hB hR hβ (G y).val.1)
  rw [div_one,← invariantProductMeasure_integral_eq_passage p i d line c hB hPulse hR hmeas f hf hA] at h
  exact h

/-- The exact condition on the section empirical distribution that remains
to be proved for typical ambient initial points. -/
def SectionEmpiricalLimit (x : SectionState) : Prop :=
  ∀ f : SectionState→ℝ, Continuous f → (∃ A : ℝ, ∀ z, |f z|≤A) →
    Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, f ((C).iterate (j:ℤ) x))/(n:ℝ)) atTop
      (𝓝 (∫ a, f (L a) ∂μ₀))

/-- Convergence of section empirical distributions implies convergence of
all bounded continuous observables for the original flow in physical time. -/
theorem invariantProductMeasure_physical_of_section (hmeas : Measurable line)
    (hβ : Irrational d.beta) (y : ProductPhaseSpace)
    (hSection : SectionEmpiricalLimit p i d line c hB hR (G y).val.1) :
    ∀ f : ProductPhaseSpace→ℝ, Continuous f → (∃ A : ℝ, ∀ z, |f z|≤A) →
      Tendsto (fun t : ℝ => (∫ s in (0:ℝ)..t, f (T s y))/t) atTop (𝓝 (∫ z, f z ∂ν)) := by
  rintro f hf ⟨A,hA⟩
  apply invariantProductMeasure_timeAverage_of_section p i d line c hB hPulse hR hmeas hβ f hf hA y
  have hF : Continuous F := (responseProductHomeomorph p d.beta i d.strict c hB hPulse hR).continuous
  have hC := responseRoof_topologicalData p d.beta i d.strict c (fun x => roof_mem_of_close hB (hR x))
  exact hSection ((C).passageIntegral (f ∘ F))
    ((C).continuous_passageIntegral hC (f ∘ F) (hf.comp hF) (fun x => hA (F x)))
    ⟨A*(3/2), (C).abs_passageIntegral_le (f ∘ F) (fun x => hA (F x))
      (productRoof_upper p d.beta i d.strict c hB hR)⟩

#print axioms responseRoof_height_average_one
#print axioms invariantProductMeasure_integral_eq_passage
#print axioms invariantProductMeasure_timeAverage_of_section
#print axioms invariantProductMeasure_physical_of_section

end
end AutonomousStrange.BaseProjective
