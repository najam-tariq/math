import NT.DynamicalSystems.BasinCrisis.LongPlaqueLimit
import NT.DynamicalSystems.BasinCrisis.JointPlaqueMixtures

namespace BasinCrisis

open Filter Function Set MeasureTheory
open scoped Topology ENNReal NNReal BoundedContinuousFunction

noncomputable section

abbrev HistoryCharts (X : Type*) [PseudoMetricSpace X] :=
  ℕ→UnitLipPlaque PlaqueInterval X

scoped instance chartContinuousMeasurableSpace (X : Type*) [PseudoMetricSpace X] :
    MeasurableSpace C(PlaqueInterval,X) := borel _

scoped instance chartContinuousBorelSpace (X : Type*) [PseudoMetricSpace X] :
    BorelSpace C(PlaqueInterval,X) := ⟨rfl⟩

open scoped BasinCrisis

def chartEvaluation {X : Type*} [PseudoMetricSpace X] (p : HistoryCharts X × PlaqueInterval) :
    ℕ→X := fun i => (p.1 i).1 p.2

theorem chartEvaluation_continuous {X : Type*} [PseudoMetricSpace X] :
    Continuous (chartEvaluation : HistoryCharts X × PlaqueInterval→ℕ→X) := by
  refine continuous_pi fun i => ?_
  have hi : Continuous (fun p : HistoryCharts X × PlaqueInterval => (p.1 i).1) :=
    continuous_subtype_val.comp ((continuous_apply i).comp continuous_fst)
  exact hi.eval continuous_snd

def chartWrapSet {X : Type*} [PseudoMetricSpace X] (base : X→Circle) : Set (HistoryCharts X) :=
  {Γ | ∀ t : PlaqueInterval, base ((Γ 0).1 t)=((t:ℝ):Circle)}

def chartGoodAt {X : Type*} [PseudoMetricSpace X] (F : X→X) (Λ : ℝ) (i : ℕ) :
    Set (HistoryCharts X) :=
  {Γ | (∀ t : PlaqueInterval, F ((Γ (i+1)).1 t)=((Γ i).1 t)) ∧
       (∀ s t : PlaqueInterval, dist ((Γ i).1 s) ((Γ i).1 t)≤(Λ⁻¹)^i*dist s t)}

private theorem chart_apply_continuous {X : Type*} [PseudoMetricSpace X] (i : ℕ) (t : PlaqueInterval) :
    Continuous (fun Γ : HistoryCharts X => (Γ i).1 t) :=
  (continuous_eval_const t).comp (continuous_subtype_val.comp (continuous_apply i))

theorem chartWrapSet_closed {X : Type*} [PseudoMetricSpace X] {base : X→Circle} (h : Continuous base) :
    IsClosed (chartWrapSet base) := by
  rw [show chartWrapSet base=⋂ t : PlaqueInterval, {Γ | base ((Γ 0).1 t)=((t:ℝ):Circle)} by
    ext Γ; simp [chartWrapSet]]
  exact isClosed_iInter fun t => isClosed_eq (h.comp (chart_apply_continuous 0 t)) continuous_const

theorem chartGoodAt_closed {X : Type*} [MetricSpace X] {F : X→X} (hF : Continuous F) (Λ : ℝ) (i : ℕ) :
    IsClosed (chartGoodAt F Λ i) := by
  rw [show chartGoodAt F Λ i =
    (⋂ t : PlaqueInterval, {Γ | F ((Γ (i+1)).1 t)=((Γ i).1 t)}) ∩
    (⋂ s : PlaqueInterval, ⋂ t : PlaqueInterval,
      {Γ | dist ((Γ i).1 s) ((Γ i).1 t)≤(Λ⁻¹)^i*dist s t}) by ext Γ; simp only [chartGoodAt,mem_setOf_eq,mem_inter_iff,mem_iInter]]
  exact (isClosed_iInter fun t =>
    isClosed_eq (hF.comp (chart_apply_continuous (i+1) t)) (chart_apply_continuous i t)).inter
    (isClosed_iInter fun s => isClosed_iInter fun t =>
      isClosed_le ((chart_apply_continuous i s).dist (chart_apply_continuous i t)) continuous_const)

/-- A continuous retraction to the parameter interval. A cut
piece already takes values in the interval, so clipping leaves
its true parameter unchanged almost everywhere. -/
def unitize (r : ℝ) : PlaqueInterval :=
  ⟨max 0 (min r 1),le_max_left _ _,max_le (by norm_num) (min_le_right _ _)⟩

theorem unitize_continuous : Continuous unitize :=
  (continuous_const.max (continuous_id.min continuous_const)).subtype_mk _

@[simp] theorem unitize_coe (x : PlaqueInterval) : unitize (x:ℝ)=x := by
  apply Subtype.ext
  exact (max_eq_right (le_min x.property.1 (by norm_num))).trans (min_eq_left x.property.2)

theorem unitize_mapped_law (μ : Measure ℝ) (u : ℝ→ℝ) (hu : Measurable u)
    (h : ∀ᵐ x ∂μ, u x∈Icc (0:ℝ) 1) :
    μ.map (unitize ∘ u)=(μ.map u).comap Subtype.val := by
  rw [←Measure.map_map unitize_continuous.measurable hu]
  refine Measure.map_eq_comap unitize_continuous.measurable
    (MeasurableEmbedding.subtype_coe measurableSet_Icc) ?_ unitize_coe
  rw [Subtype.range_coe]
  exact (ae_map_iff hu.aemeasurable (measurableSet_Icc (a:=(0:ℝ)) (b:=1))).mpr h

end
end BasinCrisis
