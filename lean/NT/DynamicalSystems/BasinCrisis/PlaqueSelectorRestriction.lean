import NT.DynamicalSystems.BasinCrisis.PlaqueEmpiricalSelector

namespace BasinCrisis

open Filter Function Set MeasureTheory
open scoped Topology ENNReal NNReal BoundedContinuousFunction BasinCrisis

noncomputable section

/-- Conditioning on a measurable collection of whole graphs
commutes with taking the reference product law. -/
theorem plaqueProduct_restrict_graphs {P I : Type*} [MeasurableSpace P] [MeasurableSpace I]
    (dx : Measure I) [SFinite dx] (ζ : Measure (P×I)) [IsFiniteMeasure ζ] (E : Set P) (hE : MeasurableSet E) :
    plaqueProduct dx (ζ.restrict (Prod.fst ⁻¹' E))=(plaqueProduct dx ζ).restrict (Prod.fst ⁻¹' E) := by
  unfold plaqueProduct
  rw [←Measure.restrict_map measurable_fst hE]
  have hSet : Prod.fst ⁻¹' E = E ×ˢ (univ : Set I) := by ext p; simp
  rw [hSet,←Measure.prod_restrict,Measure.restrict_univ]

theorem density_restrict_graphs {P I : Type*} [MeasurableSpace P] [MeasurableSpace I]
    (dx : Measure I) [SFinite dx] (ζ : Measure (P×I)) [IsFiniteMeasure ζ] (E : Set P) (hE : MeasurableSet E)
    (c C : ℝ≥0∞) (hl : c • plaqueProduct dx ζ≤ζ) (hu : ζ≤C • plaqueProduct dx ζ) :
    let ξ := ζ.restrict (Prod.fst ⁻¹' E)
    c • plaqueProduct dx ξ≤ξ ∧ ξ≤C • plaqueProduct dx ξ := by
  dsimp only
  rw [plaqueProduct_restrict_graphs dx ζ E hE,←Measure.restrict_smul,←Measure.restrict_smul]
  exact ⟨Measure.restrict_mono_measure hl _,Measure.restrict_mono_measure hu _⟩

set_option maxHeartbeats 850000 in
/-- Empirical backward law assignment factors through complete
plaques. Restricting to any measurable class of assigned laws
preserves the density inequalities and history invariance. No
positive mass is assumed for an individual selected law. -/
theorem empirical_assignment_preserves_plaque_parts {X : Type*}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (F : X→X) (hF : Continuous F) {Λ : ℝ} (hΛ : 1 < Λ)
    (Ξ : ProbabilityMeasure (HistoryCharts X × PlaqueInterval))
    (hInv : let μ := (Ξ : Measure (HistoryCharts X × PlaqueInterval)).map chartEvaluation
      MeasurePreserving (appendPresent F) μ μ)
    (hGood : ∀ i, (Ξ : Measure (HistoryCharts X × PlaqueInterval)) ((Prod.fst ⁻¹' chartGoodAt F Λ i)ᶜ)=0)
    (c C : ℝ≥0∞)
    (hLo : c • plaqueProduct (unitPlaqueLength : Measure PlaqueInterval) (Ξ : Measure (HistoryCharts X × PlaqueInterval))≤(Ξ : Measure (HistoryCharts X × PlaqueInterval)))
    (hHi : (Ξ : Measure (HistoryCharts X × PlaqueInterval))≤C • plaqueProduct (unitPlaqueLength : Measure PlaqueInterval) (Ξ : Measure (HistoryCharts X × PlaqueInterval))) :
    ∃ q : (ℕ→X)→ProbabilityMeasure (ℕ→X),
      ∃ label : HistoryCharts X→ProbabilityMeasure (ℕ→X),
      Measurable[_,borel (ProbabilityMeasure (ℕ→X))] q ∧
      Measurable[_,borel (ProbabilityMeasure (ℕ→X))] label ∧
      (∀ p, q (dropPresent p)=q p) ∧
      (∀ᵐ u ∂(Ξ : Measure (HistoryCharts X × PlaqueInterval)),
        q (chartEvaluation u)=label u.1) ∧
      (∀ᵐ p ∂(Ξ : Measure (HistoryCharts X × PlaqueInterval)).map chartEvaluation,
        Tendsto (orbitEmpirical dropPresent p) atTop (𝓝 (q p))) ∧
      (∀ᵐ p ∂(Ξ : Measure (HistoryCharts X × PlaqueInterval)).map chartEvaluation,
        MeasurePreserving (appendPresent F) (q p : Measure _) (q p : Measure _)) ∧
      (∀ᵐ p ∂(Ξ : Measure (HistoryCharts X × PlaqueInterval)).map chartEvaluation,
        ∀ᵐ y ∂(q p : Measure (ℕ→X)), y∈consistentHistorySet F) ∧
      ∀ B : Set (ProbabilityMeasure (ℕ→X)), @MeasurableSet _ (borel _) B →
        let ρ := (Ξ : Measure (HistoryCharts X × PlaqueInterval)).restrict (Prod.fst ⁻¹' (label ⁻¹' B))
        let ν := ρ.map chartEvaluation
        c • plaqueProduct (unitPlaqueLength : Measure PlaqueInterval) ρ≤ρ ∧
        ρ≤C • plaqueProduct (unitPlaqueLength : Measure PlaqueInterval) ρ ∧
        MeasurePreserving (appendPresent F) ν ν := by
  let Tape := ℕ→X
  letI : MetricSpace Tape := TopologicalSpace.metrizableSpaceMetric _
  letI : CompactSpace Tape := inferInstanceAs (CompactSpace (ℕ→X))
  letI : MeasurableSpace (ProbabilityMeasure Tape) := borel _
  let e : HistoryCharts X × PlaqueInterval→Tape := chartEvaluation
  have hE : Continuous e := chartEvaluation_continuous
  let μ : ProbabilityMeasure Tape := Ξ.map hE.measurable.aemeasurable
  have hTail : MeasurePreserving (dropPresent : Tape→Tape) (μ:Measure Tape) (μ:Measure Tape) :=
    dropPresent_preserves hInv
  obtain ⟨q,hq,hqInv,hqLimit,hqTail,hqAll⟩ :=
    exists_invariant_empirical_selector (dropPresent : Tape→Tape) dropPresent_continuous μ hTail
  let label (H : HistoryCharts X) := q (e (H,unitize 0))
  have hLabel : Measurable label := hq.comp (hE.comp (continuous_id.prodMk continuous_const)).measurable
  have hLoc (i : ℕ) :
      ∀ᵐ u ∂(Ξ : Measure (HistoryCharts X × PlaqueInterval)), u.1∈chartGoodAt F Λ i :=
    ae_iff.mpr (hGood i)
  have hFact : ∀ᵐ u ∂(Ξ : Measure (HistoryCharts X × PlaqueInterval)), q (e u)=label u.1 := by
    filter_upwards [ae_all_iff.mpr hLoc] with u hu
    apply hqAll
    intro f
    exact plaque_backward_upperAverage_eq hΛ u.1 (fun i => (hu i).2) f u.2 (unitize 0)
  have hqSupport :
      ∀ᵐ p ∂(μ : Measure Tape), ∀ᵐ y ∂(q p : Measure Tape), y∈consistentHistorySet F := by
    have h := joint_law_ae_consistent F hF Λ Ξ hGood
    filter_upwards [h,hqLimit] with p hp hpLim
    have hSet := consistentHistorySet_closed hF
    have hStay (n : ℕ) : (dropPresent^[n]) p∈consistentHistorySet F := by
      induction n with
      | zero => exact hp
      | succ n ih =>
        rw [iterate_succ_apply']
        exact fun i => ih (i+1)
    have hZero (n : ℕ) : (orbitEmpirical dropPresent p n : Measure Tape) (consistentHistorySet F)ᶜ=0 := by
      rw [orbitEmpirical,plaqueAverage_apply]
      have hn (j : ℕ) : Measure.dirac ((dropPresent^[j]) p) (consistentHistorySet F)ᶜ=0 := by
        rw [Measure.dirac_apply' _ hSet.measurableSet.compl]
        exact indicator_of_notMem (show (dropPresent^[j]) p∉(consistentHistorySet F)ᶜ from
          fun hn => hn (hStay j)) _
      simp only [ProbabilityMeasure.toMeasure,hn,Finset.sum_const_zero,mul_zero]
    have hl := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hpLim hSet.isOpen_compl
    simp only [hZero,liminf_const] at hl
    exact ae_iff.mpr (le_antisymm hl bot_le)
  have hqApp :
      ∀ᵐ p ∂(μ : Measure Tape), MeasurePreserving (appendPresent F) (q p : Measure Tape) (q p : Measure Tape) := by
    filter_upwards [hqTail,hqSupport] with p hp hCons
    refine ⟨(appendPresent_continuous hF).measurable,?_⟩
    calc
      _ = ((q p : Measure Tape).map dropPresent).map (appendPresent F) := by rw [hp.map_eq]
      _ = (q p : Measure Tape).map ((appendPresent F) ∘ dropPresent) :=
        Measure.map_map (appendPresent_continuous hF).measurable dropPresent_measurable
      _ = (q p : Measure Tape).map id := by
        apply Measure.map_congr
        filter_upwards [hCons] with y hy
        funext i
        cases i with
        | zero => exact hy 0
        | succ i => rfl
      _ = _ := Measure.map_id
  refine ⟨q,label,hq,hLabel,hqInv,hFact,hqLimit,hqApp,hqSupport,?_⟩
  intro B hB
  let E := label ⁻¹' B
  let D := q ⁻¹' B
  have hEm : MeasurableSet E := hLabel hB
  have hDm : MeasurableSet D := hq hB
  have hDensity := density_restrict_graphs (unitPlaqueLength : Measure PlaqueInterval)
    (Ξ : Measure (HistoryCharts X × PlaqueInterval)) E hEm c C hLo hHi
  refine ⟨hDensity.1,hDensity.2,?_⟩
  have hEq : Prod.fst ⁻¹' E =ᵐ[(Ξ : Measure (HistoryCharts X × PlaqueInterval))] e ⁻¹' D :=
    hFact.mono fun {u} hu => show (label u.1∈B)=(q (e u)∈B) by rw [hu]
  have hρ : ((Ξ : Measure (HistoryCharts X × PlaqueInterval)).restrict (Prod.fst ⁻¹' E)).map e =
      (μ : Measure Tape).restrict D := by
    rw [Measure.restrict_congr_set hEq,←Measure.restrict_map hE.measurable hDm]
    rfl
  change MeasurePreserving (appendPresent F)
    (((Ξ : Measure (HistoryCharts X × PlaqueInterval)).restrict (Prod.fst ⁻¹' E)).map e)
    (((Ξ : Measure (HistoryCharts X × PlaqueInterval)).restrict (Prod.fst ⁻¹' E)).map e)
  rw [hρ]
  have hSame : appendPresent F ⁻¹' D = D := by
    ext p
    have hh := hqInv (appendPresent F p)
    change q p=q (appendPresent F p) at hh
    change q (appendPresent F p)∈B ↔ q p∈B
    rw [hh]
  have hMP := hInv.restrict_preimage hDm
  rwa [hSame] at hMP

#print axioms density_restrict_graphs
#print axioms empirical_assignment_preserves_plaque_parts

end
end BasinCrisis
