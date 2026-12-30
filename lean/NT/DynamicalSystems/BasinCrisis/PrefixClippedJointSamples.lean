import NT.DynamicalSystems.BasinCrisis.UnstablePrefixInputLaw
import NT.DynamicalSystems.BasinCrisis.UnstablePrefixSamples

namespace BasinCrisis

open Filter Function Set MeasureTheory
open scoped Topology ENNReal NNReal BoundedContinuousFunction BasinCrisis

noncomputable section

def clipHistoryCharts {X : Type*} [PseudoMetricSpace X] (n : ℕ)
    (Γ : HistoryCharts X) : HistoryCharts X := fun i => Γ (min n i)

theorem clipHistoryCharts_continuous {X : Type*} [PseudoMetricSpace X] (n : ℕ) :
    Continuous (clipHistoryCharts (X:=X) n) :=
  continuous_pi fun i => continuous_apply (min n i)

def clipJointHistory {X : Type*} [PseudoMetricSpace X] (n : ℕ) :
    HistoryCharts X × PlaqueInterval → HistoryCharts X × PlaqueInterval :=
  Prod.map (clipHistoryCharts n) id

theorem clipJointHistory_continuous {X : Type*} [PseudoMetricSpace X] (n : ℕ) :
    Continuous (clipJointHistory (X:=X) n) :=
  (clipHistoryCharts_continuous n).prodMap continuous_id

/-- The product reference measure for the density estimate is functorial
in the chart coordinate, since horizontal length is untouched. -/
theorem plaqueProduct_chart_map {P U : Type*} [MeasurableSpace P] [MeasurableSpace U]
    (dx : Measure U) [SFinite dx] (ζ : Measure (P×U)) [SFinite ζ]
    {f : P→P} (hf : Measurable f) :
    (plaqueProduct dx ζ).map (Prod.map f id) =
      plaqueProduct dx (ζ.map (Prod.map f id)) := by
  unfold plaqueProduct
  rw [←Measure.map_prod_map (ζ.map Prod.fst) dx hf measurable_id, Measure.map_id,
    Measure.map_map hf measurable_fst,Measure.map_map measurable_fst (hf.prodMap measurable_id)]
  rfl

theorem clip_joint_history_density {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (n : ℕ) (ζ : ProbabilityMeasure (HistoryCharts X × PlaqueInterval)) {c C : ℝ≥0∞}
    (hLo : c • plaqueProduct (unitPlaqueLength : Measure PlaqueInterval) (ζ : Measure (HistoryCharts X × PlaqueInterval))≤(ζ : Measure (HistoryCharts X × PlaqueInterval)))
    (hHi : (ζ : Measure (HistoryCharts X × PlaqueInterval))≤C • plaqueProduct (unitPlaqueLength : Measure PlaqueInterval) (ζ : Measure (HistoryCharts X × PlaqueInterval))) :
    let ξ := (ζ : Measure (HistoryCharts X × PlaqueInterval)).map (clipJointHistory n)
    c • plaqueProduct (unitPlaqueLength : Measure PlaqueInterval) ξ≤ξ ∧
      ξ≤C • plaqueProduct (unitPlaqueLength : Measure PlaqueInterval) ξ := by
  let f : HistoryCharts X × PlaqueInterval → HistoryCharts X × PlaqueInterval := clipJointHistory n
  have hf : Measurable f := (clipJointHistory_continuous n).measurable
  let dx := (unitPlaqueLength : Measure PlaqueInterval)
  have hEq : (plaqueProduct dx (ζ : Measure (HistoryCharts X × PlaqueInterval))).map f=plaqueProduct dx ((ζ : Measure (HistoryCharts X × PlaqueInterval)).map f) :=
    plaqueProduct_chart_map dx (ζ : Measure (HistoryCharts X × PlaqueInterval)) (clipHistoryCharts_continuous n).measurable
  have hLo' := Measure.map_mono hLo hf
  have hHi' := Measure.map_mono hHi hf
  rw [Measure.map_smul,hEq] at hLo' hHi'
  exact ⟨hLo',hHi'⟩

theorem clip_joint_history_carries {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (n : ℕ) (ζ : ProbabilityMeasure (HistoryCharts X × PlaqueInterval))
    {R S : Set (HistoryCharts X)} (hS : MeasurableSet S)
    (hR : (ζ : Measure (HistoryCharts X × PlaqueInterval)) ((Prod.fst ⁻¹' R)ᶜ)=0)
    (hPres : MapsTo (clipHistoryCharts n) R S) :
    ((ζ : Measure (HistoryCharts X × PlaqueInterval)).map (clipJointHistory n))
      ((Prod.fst ⁻¹' S)ᶜ)=0 := by
  rw [Measure.map_apply (clipJointHistory_continuous n).measurable (hS.preimage measurable_fst).compl]
  refine measure_mono_null ?_ hR
  intro x hx hxR
  exact hx (hPres hxR)

theorem clipHistoryCharts_carries_wrap {X : Type*} [PseudoMetricSpace X] (base : X→Circle) (n : ℕ) :
    MapsTo (clipHistoryCharts n) (chartWrapSet base) (chartWrapSet base) :=
  fun _ h => by simpa only [chartWrapSet,mem_setOf_eq,clipHistoryCharts,Nat.min_zero] using h

theorem clipHistoryCharts_carries_good {X : Type*} [PseudoMetricSpace X] (F : X→X) (Λ : ℝ)
    (n i : ℕ) (hi : i<n) :
    MapsTo (clipHistoryCharts n) (chartGoodAt F Λ i) (chartGoodAt F Λ i) := by
  intro Γ h
  have heq : min n (i+1)=i+1 := min_eq_right (by omega)
  simpa only [chartGoodAt,mem_setOf_eq,clipHistoryCharts,heq,min_eq_right hi.le] using h

/-- Clipping a finite comparison window preserves the exact common
part and does not change either error mass. -/
theorem clip_joint_history_common_part {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (n : ℕ) (ζ : ProbabilityMeasure (HistoryCharts X × PlaqueInterval))
    (σ : ProbabilityMeasure (ℕ→X)) {err : ℝ≥0∞}
    (h : ∃ common a b : Measure (ℕ→X),
      (σ : Measure _)=common+a ∧ (ζ : Measure _).map chartEvaluation=common+b ∧
      a univ≤err ∧ b univ≤err) :
    ∃ common a b : Measure (ℕ→X),
      (σ : Measure _).map (clipPrefixHistory n)=common+a ∧
        ((ζ : Measure _).map (clipJointHistory n)).map chartEvaluation=common+b ∧
      a univ≤err ∧ b univ≤err := by
  obtain ⟨p,a,b,hσ,hζ,ha,hb⟩ := h
  let T : (ℕ→X)→(ℕ→X) := clipPrefixHistory n
  have hT : Measurable T := (clipPrefixHistory_continuous n).measurable
  have hA : (a.map T) univ≤err := by rw [Measure.map_apply hT MeasurableSet.univ,preimage_univ]; exact ha
  have hB : (b.map T) univ≤err := by rw [Measure.map_apply hT MeasurableSet.univ,preimage_univ]; exact hb
  refine ⟨p.map T,a.map T,b.map T,?_,?_,hA,hB⟩
  · change (σ : Measure _).map T=_
    rw [hσ,Measure.map_add _ _ hT]
  · rw [←Measure.map_add _ _ hT,←hζ,
      Measure.map_map hT chartEvaluation_continuous.measurable,
      Measure.map_map chartEvaluation_continuous.measurable (clipJointHistory_continuous n).measurable]
    rfl

/-- A finite shared-mass comparison controls each bounded observable
at a fixed age, which is the form that survives weak limits. -/
theorem observable_gap_of_common_mass {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (μ ν : ProbabilityMeasure Y)
    {p a b : Measure Y} (hμ : (μ : Measure Y)=p+a) (hν : (ν : Measure Y)=p+b)
    {err : ℝ} (he : 0≤err) (ha : a univ≤ENNReal.ofReal err) (hb : b univ≤ENNReal.ofReal err)
    (f : Y→ᵇ ℝ) :
    ‖(∫ x, f x ∂(μ : Measure Y))-(∫ x, f x ∂(ν : Measure Y))‖≤(2*‖f‖)*err := by
  have hP : p ≤ (μ : Measure Y) := hμ ▸ Measure.le_add_right le_rfl
  have hA : a ≤ (μ : Measure Y) := hμ ▸ Measure.le_add_left le_rfl
  have hB : b ≤ (ν : Measure Y) := hν ▸ Measure.le_add_left le_rfl
  letI : IsFiniteMeasure p := isFiniteMeasure_of_le _ hP
  letI : IsFiniteMeasure a := isFiniteMeasure_of_le _ hA
  letI : IsFiniteMeasure b := isFiniteMeasure_of_le _ hB
  rw [hμ,hν,integral_add_measure (f.integrable (μ:=p)) (f.integrable (μ:=a)),
    integral_add_measure (f.integrable (μ:=p)) (f.integrable (μ:=b)),add_sub_add_left_eq_sub]
  have hBound (ω : Measure Y) [IsFiniteMeasure ω] (hω : ω univ≤ENNReal.ofReal err) :
      ‖∫ x, f x ∂ω‖≤‖f‖*err := by
    apply (norm_integral_le_of_norm_le_const (μ:=ω) (ae_of_all _ f.norm_coe_le_norm)).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg f)
    simpa only [ENNReal.toReal_ofReal he] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hω
  exact (norm_sub_le _ _).trans ((add_le_add (hBound _ ha) (hBound _ hb)).trans_eq (by ring))

set_option maxHeartbeats 900000 in
theorem weak_clipped_joint_observable_gap {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (n : ℕ)
    (ζ : ℕ→ProbabilityMeasure (HistoryCharts X × PlaqueInterval)) (σ : ℕ→ProbabilityMeasure (ℕ→X))
    {ξ : ProbabilityMeasure (HistoryCharts X × PlaqueInterval)} {ν : ProbabilityMeasure (ℕ→X)}
    (hξ : Tendsto (fun i => (ζ i).map (clipJointHistory_continuous n).measurable.aemeasurable)
      atTop (𝓝 ξ))
    (hν : Tendsto (fun i => (σ i).map (clipPrefixHistory_continuous n).measurable.aemeasurable)
      atTop (𝓝 ν))
    {err : ℝ} (he : 0≤err)
    (hCompare : ∀ i, ∃ p a b : Measure (ℕ→X),
      (σ i : Measure _)=p+a ∧ (ζ i : Measure _).map chartEvaluation=p+b ∧
      a univ≤ENNReal.ofReal err ∧ b univ≤ENNReal.ofReal err) :
    ∀ f : (ℕ→X)→ᵇ ℝ,
      ‖(∫ x, f x ∂(ν : Measure _))-(∫ x, f x ∂((ξ : Measure _).map chartEvaluation))‖≤
        (2*‖f‖)*err := by
  intro f
  let γ (i : ℕ) := (ζ i).map (clipJointHistory_continuous n).measurable.aemeasurable
  let θ (i : ℕ) := (σ i).map (clipPrefixHistory_continuous n).measurable.aemeasurable
  let ψ (i : ℕ) := (γ i).map chartEvaluation_continuous.measurable.aemeasurable
  let ψ₀ := ξ.map chartEvaluation_continuous.measurable.aemeasurable
  have heval : Measurable (chartEvaluation : HistoryCharts X × PlaqueInterval→ℕ→X) :=
    chartEvaluation_continuous.measurable
  have hψ : Tendsto ψ atTop (𝓝 ψ₀) :=
    (ProbabilityMeasure.continuous_map chartEvaluation_continuous).continuousAt.tendsto.comp hξ
  have hθf := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν f
  have hψf := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hψ f
  apply le_of_tendsto (continuous_norm.continuousAt.tendsto.comp (hθf.sub hψf))
  filter_upwards with i
  obtain ⟨p,a,b,hA,hB,ha,hb⟩ := clip_joint_history_common_part n (ζ i) (σ i) (hCompare i)
  exact observable_gap_of_common_mass (θ i) (ψ i) hA hB he ha hb f

#print axioms plaqueProduct_chart_map
#print axioms clip_joint_history_density
#print axioms clip_joint_history_carries
#print axioms clipHistoryCharts_carries_wrap
#print axioms clipHistoryCharts_carries_good
#print axioms clip_joint_history_common_part
#print axioms observable_gap_of_common_mass
#print axioms weak_clipped_joint_observable_gap

end
end BasinCrisis
