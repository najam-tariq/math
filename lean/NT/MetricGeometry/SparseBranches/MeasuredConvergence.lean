import NT.MetricGeometry.SparseBranches.TowerGeometry
import Mathlib.Topology.MetricSpace.GromovHausdorff
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace SparseBranching
noncomputable section

def couplingGap (n : ℕ) : ℝ := distortionBudget n+radius n

lemma couplingGap_pos (n : ℕ) : 0<couplingGap n :=
  add_pos_of_nonneg_of_pos (distortionBudget_nonneg _) (radius_pos _)

theorem couplingGap_tendsto_zero : Tendsto couplingGap atTop (𝓝 0) := by
  have hr : Tendsto radius atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa only [zero_add] using distortionBudget_tendsto_zero.add hr

/-- A common metric space in which each point of the limit and its
projection are exactly one coupling gap apart. -/
def Coupled (n : ℕ) := TowerLimit ⊕ Point n

instance coupled_metric (n : ℕ) : MetricSpace (Coupled n) :=
  Metric.glueMetricApprox (id : TowerLimit → TowerLimit) (project n) (couplingGap n)
    (couplingGap_pos n) fun p q => by
      have h := project_dist_error n p q
      have hb := project_dist_le n p q
      change |dist p q-dist (project n p) (project n q)|≤2*couplingGap n
      rw [abs_of_nonneg (sub_nonneg.mpr hb)]
      unfold couplingGap
      linarith [distortionBudget_nonneg n, radius_pos n]

instance coupled_measurable (n : ℕ) : MeasurableSpace (Coupled n) := borel (Coupled n)
instance coupled_borel (n : ℕ) : BorelSpace (Coupled n) := ⟨rfl⟩

def embedLimit (n : ℕ) (p : TowerLimit) : Coupled n := .inl p
def embedLevel (n : ℕ) (p : Point n) : Coupled n := .inr p

theorem embedLimit_isometry (n : ℕ) : Isometry (embedLimit n) :=
  Isometry.of_dist_eq fun _ _ => rfl

theorem embedLevel_isometry (n : ℕ) : Isometry (embedLevel n) :=
  Isometry.of_dist_eq fun _ _ => rfl

theorem coupled_dist_project (n : ℕ) (p : TowerLimit) :
    dist (embedLimit n p) (embedLevel n (project n p))=couplingGap n :=
  Metric.glueDist_glued_points id (project n) (couplingGap n) p

theorem coupled_hausdorff_bound (n : ℕ) :
    Metric.hausdorffDist (range (embedLimit n)) (range (embedLevel n))≤couplingGap n := by
  apply Metric.hausdorffDist_le_of_mem_dist (couplingGap_pos n).le
  · rintro _ ⟨p,rfl⟩
    exact ⟨_,⟨project n p,rfl⟩,(coupled_dist_project n p).le⟩
  · rintro _ ⟨p,rfl⟩
    obtain ⟨q,rfl⟩ := project_surjective n p
    exact ⟨_,⟨q,rfl⟩,by rw [dist_comm,coupled_dist_project]⟩

theorem coupled_levyProkhorov_bound (n : ℕ) :
    levyProkhorovDist (limitLaw.map (embedLimit n)) ((levelLaw n).map (embedLevel n))≤couplingGap n := by
  letI := levelLaw_probability n
  have hL := (embedLimit_isometry n).continuous.measurable
  have hR := (embedLevel_isometry n).continuous.measurable
  letI := Measure.isProbabilityMeasure_map (μ:=limitLaw) hL.aemeasurable
  letI := Measure.isProbabilityMeasure_map (μ:=levelLaw n) hR.aemeasurable
  apply levyProkhorovDist_le_of_forall_le _ _ (couplingGap_pos n).le
  intro ε B hε hB
  have hT := Metric.isOpen_thickening (δ:=ε) (E:=B) |>.measurableSet
  rw [Measure.map_apply hL hB,← limitLaw_map_project,Measure.map_map hR (project_measurable n),
    Measure.map_apply (hR.comp (project_measurable n)) hT]
  apply le_trans (measure_mono ?_) (le_add_of_nonneg_right bot_le)
  intro p hp
  apply Metric.mem_thickening_iff.mpr
  exact ⟨embedLimit n p,hp,by
    change dist (embedLevel n (project n p)) (embedLimit n p) < ε
    rw [dist_comm,coupled_dist_project]
    exact hε⟩

/-- Simultaneous Hausdorff and Prokhorov control in explicit common
metric spaces, with constants tending to zero. -/
theorem measured_GH_approximation (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n in atTop,
      Metric.hausdorffDist (range (embedLimit n)) (range (embedLevel n)) < ε ∧
      levyProkhorovDist (limitLaw.map (embedLimit n)) ((levelLaw n).map (embedLevel n)) < ε :=
  (couplingGap_tendsto_zero.eventually (gt_mem_nhds hε)).mono fun n hn =>
    ⟨(coupled_hausdorff_bound n).trans_lt hn,(coupled_levyProkhorov_bound n).trans_lt hn⟩

#print axioms measured_GH_approximation

end
end SparseBranching
