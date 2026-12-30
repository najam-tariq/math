import NT.DynamicalSystems.InformationDimension.ChartMoments
import NT.DynamicalSystems.InformationDimension.ChartRareBin
import NT.DynamicalSystems.InformationDimension.WindowConclusion

open Set Filter Real MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped Topology BigOperators ENNReal ProbabilityTheory

namespace FOY
noncomputable section

/-- Grid size parametrized by the fourth root of the stopping scale. -/
def comparisonEps (C r : ℝ) : ℝ := exp (-(r^4))/C

theorem comparisonEps_pos {C : ℝ} (hC : 0<C) (r : ℝ) : 0 < comparisonEps C r :=
  div_pos (exp_pos _) hC

theorem comparisonEps_le_one {C : ℝ} (hC : 1≤C) (r : ℝ) :
    comparisonEps C r ≤ 1 := by
  have hp : 0<C := zero_lt_one.trans_le hC
  apply (div_le_iff₀ hp).mpr
  rw [one_mul]
  exact (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))).trans hC

theorem comparisonEps_scale {C : ℝ} (hC : 0<C) (r : ℝ) :
    stoppedScale C (comparisonEps C r) = r^4 := by
  rw [stoppedScale,comparisonEps,show C*(exp (-(r^4))/C)=exp (-(r^4)) by field_simp,
    one_div,← exp_neg,neg_neg,log_exp]

theorem comparisonEps_log {C : ℝ} (hC : 0<C) (r : ℝ) :
    log (1/comparisonEps C r) = r^4 + log C := by
  rw [log_div one_ne_zero (comparisonEps_pos hC r).ne',log_one,comparisonEps,
    log_div (exp_pos _).ne' hC.ne',log_exp]
  ring

namespace Strips

variable (B : Strips)

def planeInformation (ε : ℝ) (z : ℂ) : ℝ :=
  -log (B.annularLaw.real (fiber (gridIndex ε) (gridIndex ε z)))

theorem planeInformation_measurable (ε : ℝ) : Measurable (B.planeInformation ε) :=
  (Measurable.of_discrete : Measurable
    (fun j : ℤ × ℤ => -log (B.annularLaw.real (fiber (gridIndex ε) j)))).comp (gridIndex_measurable ε)

def informationLaw (ε : ℝ) : Measure ℝ := (B.annularLaw).map (B.planeInformation ε)

instance (ε : ℝ) : IsProbabilityMeasure (B.informationLaw ε) :=
  isProbabilityMeasure_map (B.planeInformation_measurable ε).aemeasurable

theorem informationLaw_eq_chart (ε : ℝ) :
    B.informationLaw ε = B.chartLaw.map (B.chartInformation ε) := by
  rw [informationLaw, B.annularLaw_from_addressLaw,← chartLaw,
    Measure.map_map (B.planeInformation_measurable ε) B.codedPoint_measurable]
  congr 1
  funext z
  change -log (B.annularLaw.real (fiber (gridIndex ε) (B.label ε z))) =
    -log (B.chartLaw.real (fiber (B.label ε) (B.label ε z)))
  have hm : MeasurableSet (fiber (gridIndex ε) (B.label ε z)) :=
    gridIndex_measurable ε (MeasurableSet.singleton _)
  rw [B.annularLaw_from_addressLaw,← chartLaw,measureReal_def,Measure.map_apply
    B.codedPoint_measurable hm]
  rfl

theorem informationLaw_mean (ε : ℝ) :
    (∫ y, y ∂B.informationLaw ε) = ∫ z, B.chartInformation ε z ∂B.chartLaw := by
  rw [B.informationLaw_eq_chart]
  exact integral_map (B.chartInformation_measurable ε).aemeasurable aestronglyMeasurable_id

def lawMean (ε : ℝ) : ℝ := ∫ y, y ∂B.informationLaw ε

def lawVariance (ε : ℝ) : ℝ := ∫ y, (y-B.lawMean ε)^2 ∂B.informationLaw ε

theorem informationLaw_variance (ε : ℝ) :
    B.lawVariance ε = Var[B.chartInformation ε; B.chartLaw] := by
  have he : B.lawVariance ε = Var[id;B.informationLaw ε] :=
    (variance_eq_integral measurable_id.aemeasurable).symm
  rw [he,B.informationLaw_eq_chart]
  exact variance_map measurable_id.aemeasurable (B.chartInformation_measurable ε).aemeasurable

theorem informationLaw_mass (ε : ℝ) {D : Set ℝ} (hD : MeasurableSet D) :
    (B.informationLaw ε D).toReal = B.chartLaw.real (B.chartInformation ε ⁻¹' D) := by
  rw [B.informationLaw_eq_chart,Measure.map_apply (B.chartInformation_measurable ε) hD]
  rfl

def rareCenter (C r : ℝ) : ℝ :=
  log (1/comparisonEps C r)+(kCount B.param r:ℝ)*B.param.b (roundedQ B.param r)

def rareLower (C r : ℝ) : ℝ := B.rareCenter C r-log (3*sqrt 2)

def rareUpper (C L r : ℝ) : ℝ := B.rareCenter C r+L

/-- Constructs the observed-law inputs from the actual annular grid. -/
theorem realized_observed {C : ℝ} (hC : 1≤C) (hGap : sqrt 2 ≤ B.gap*C)
    (hd : 0≤B.param.d) :
    ∃ L : ℝ, 0<L ∧ ∃ M : Observed B.param,
      M.law = (fun r => B.informationLaw (comparisonEps C r)) ∧
      M.location = (fun r => log (1/comparisonEps C r)) ∧
      M.loErr = log (3*sqrt 2) ∧ M.hiErr = L := by
  have hC' : 0<C := zero_lt_one.trans_le hC
  obtain ⟨L,hL,hLbin⟩ := B.chart_bin_lower_of_event hC' hGap
  obtain ⟨M,V,hM,hV,hMom⟩ := B.chart_moment_bounds hC' hGap
  have hlo : 0 ≤ log (3*sqrt 2) := by
    apply log_nonneg
    have h : (1:ℝ) ≤ sqrt 2 := by norm_num
    linarith only [h]
  refine ⟨L,hL,⟨{
    law := fun r => B.informationLaw (comparisonEps C r)
    probability := fun _ => inferInstance
    location := fun r => log (1/comparisonEps C r)
    loErr := log (3*sqrt 2)
    hiErr := L
    loErr_nonneg := hlo
    hiErr_pos := hL
    meanErr := M
    varErr := V
    meanErr_nonneg := hM
    varErr_nonneg := hV
    mean_bound := ?_
    var_bound := ?_
    bin_lower := ?_ }, rfl,rfl,rfl,rfl⟩⟩
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
    rw [B.informationLaw_mean]
    exact (hMom hr (comparisonEps_pos hC' r) (comparisonEps_le_one hC r)
      (comparisonEps_scale hC' r)).1
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
    change |B.lawVariance (comparisonEps C r)-B.param.varianceRate*r^4| ≤ V*r^2
    rw [B.informationLaw_variance]
    exact (hMom hr (comparisonEps_pos hC' r) (comparisonEps_le_one hC r)
      (comparisonEps_scale hC' r)).2
  · filter_upwards [B.chart_rounded_type hd] with r htype
    rw [B.informationLaw_mass _ measurableSet_Icc,← htype.1]
    have hh := hLbin (comparisonEps_pos hC' r) (comparisonEps_le_one hC r)
      (Params.typeEvent (kCount B.param r) (mCount B.param r))
      ((kCount B.param r:ℝ)*B.param.b (roundedQ B.param r))
    apply hh
    rw [comparisonEps_scale hC' r]
    exact fun x hx => (htype.2 x hx).2

theorem annular_grid_gaussian_failure {C : ℝ} (hC : 1≤C) (hGap : sqrt 2 ≤ B.gap*C)
    (hd : 0≤B.param.d) (hK : B.param.K≠0) (hΓ : B.param.cubic≠0) :
    ∃ L c W : ℝ, 0<L ∧ 0<c ∧ ∀ᶠ r in atTop,
      (∀ y∈Icc (B.rareLower C r) (B.rareUpper C L r),
        (y - B.lawMean (comparisonEps C r))^2 / B.lawVariance (comparisonEps C r) ≤ W*r^2) ∧
      exp (c*r) ≤ (B.informationLaw (comparisonEps C r)
        (Icc (B.rareLower C r) (B.rareUpper C L r))).toReal /
        normalMass (B.lawMean (comparisonEps C r)) (B.lawVariance (comparisonEps C r))
          (B.rareLower C r) (B.rareUpper C L r) := by
  obtain ⟨L,hL,M,hLaw,hLoc,hLo,hHi⟩ := B.realized_observed hC hGap hd
  obtain ⟨c,W,hc,hG⟩ := M.relative_window_failure_of_observed hd hK hΓ
  refine ⟨L,c,W,hL,hc,?_⟩
  simpa only [Observed.bin,Observed.mass,Observed.mean,Observed.var,Observed.lower,Observed.upper,
    Observed.center,Strips.rareLower,Strips.rareUpper,Strips.rareCenter,Strips.lawMean,
    Strips.lawVariance,hLaw,hLoc,hLo,hHi] using hG

/-- The standardized displacement is uniformly little-o of the
information scale across the full bin, as required by Eq. (28). -/
theorem annular_grid_failure_inside_window {C : ℝ} (hC : 1≤C) (hGap : sqrt 2 ≤ B.gap*C)
    (hd : 0≤B.param.d) (hK : B.param.K≠0) (hΓ : B.param.cubic≠0) :
    ∃ L c : ℝ, 0<L ∧ 0<c ∧ ∀ η>0, ∀ᶠ r in atTop,
      (∀ y∈Icc (B.rareLower C r) (B.rareUpper C L r),
        (y - B.lawMean (comparisonEps C r))^2 / B.lawVariance (comparisonEps C r) ≤
          η*log (1/comparisonEps C r)) ∧
      exp (c*r) ≤ (B.informationLaw (comparisonEps C r)
        (Icc (B.rareLower C r) (B.rareUpper C L r))).toReal /
        normalMass (B.lawMean (comparisonEps C r)) (B.lawVariance (comparisonEps C r))
          (B.rareLower C r) (B.rareUpper C L r) := by
  obtain ⟨L,c,W,hL,hc,hG⟩ := B.annular_grid_gaussian_failure hC hGap hd hK hΓ
  refine ⟨L,c,hL,hc,fun η hη => ?_⟩
  filter_upwards [hG,eventually_ge_atTop (max 1 (W/η))] with r hr hr'
  refine ⟨fun y hy => (hr.1 y hy).trans ?_,hr.2⟩
  have hr1 : 1≤r := (le_max_left _ _).trans hr'
  have hW : W ≤ η*r := by
    have hh := (div_le_iff₀ hη).mp ((le_max_right _ _).trans hr')
    simpa [mul_comm] using hh
  have hr0 : 0≤r := by linarith only [hr1]
  have hrs : 0≤r*(r-1) := mul_nonneg hr0 (sub_nonneg.mpr hr1)
  have hrr : r≤r^2 := by nlinarith only [hrs]
  have hW' : W≤η*r^2 := hW.trans (mul_le_mul_of_nonneg_left hrr hη.le)
  rw [comparisonEps_log (zero_lt_one.trans_le hC)]
  calc
    W*r^2 ≤ (η*r^2)*r^2 := mul_le_mul_of_nonneg_right hW' (sq_nonneg _)
    _ = η*r^4 := by ring
    _ ≤ η*(r^4+log C) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (log_nonneg hC)) hη.le

#print axioms Strips.realized_observed
#print axioms Strips.annular_grid_gaussian_failure
#print axioms Strips.annular_grid_failure_inside_window

end Strips
end
end FOY
