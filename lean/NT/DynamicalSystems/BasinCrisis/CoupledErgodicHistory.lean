import NT.DynamicalSystems.BasinCrisis.ErgodicPlaqueLaws
import NT.DynamicalSystems.BasinCrisis.InvariantPlaqueLaw

namespace BasinCrisis

open Filter Function Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal ProbabilityTheory BasinCrisis

noncomputable section

local instance : Nonempty PlaqueInterval := ⟨unitize 0⟩

local instance {X : Type*} [MetricSpace X] [Nonempty X] : Nonempty (HistoryCharts X) :=
  ⟨fun _ => ⟨ContinuousMap.const _ (Classical.choice inferInstance),
    LipschitzWith.of_dist_le_mul fun _ _ => by simp⟩⟩

set_option maxHeartbeats 800000 in
/-- Select a full conditional chart law on one ergodic component
of an invariant joint law. The wrap and all past graph constraints
still hold almost surely under that component. -/
theorem exists_ergodic_full_chart_law {X : Type*} [MetricSpace X] [CompactSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    (F : X→X) (hF : Continuous F) (base : X→Circle) (hBase : Continuous base)
    {Λ : ℝ} (hΛ : 1 < Λ) (Ξ : ProbabilityMeasure (HistoryCharts X × PlaqueInterval))
    (hInv : let μ := (Ξ : Measure (HistoryCharts X × PlaqueInterval)).map chartEvaluation
      MeasurePreserving (appendPresent F) μ μ)
    (hWrap : (Ξ : Measure (HistoryCharts X × PlaqueInterval)) ((Prod.fst ⁻¹' chartWrapSet base)ᶜ)=0)
    (hGood : ∀ i, (Ξ : Measure (HistoryCharts X × PlaqueInterval)) ((Prod.fst ⁻¹' chartGoodAt F Λ i)ᶜ)=0)
    (R : Set (HistoryCharts X)) (hR : (Ξ : Measure (HistoryCharts X × PlaqueInterval)) ((Prod.fst ⁻¹' R)ᶜ)=0)
    (c C : ℝ≥0∞)
    (hLo : c • plaqueProduct (unitPlaqueLength : Measure PlaqueInterval)
      (Ξ : Measure (HistoryCharts X × PlaqueInterval))≤(Ξ : Measure (HistoryCharts X × PlaqueInterval)))
    (hHi : (Ξ : Measure (HistoryCharts X × PlaqueInterval))≤C •
      plaqueProduct (unitPlaqueLength : Measure PlaqueInterval) (Ξ : Measure (HistoryCharts X × PlaqueInterval))) :
    ∃ ζ : ProbabilityMeasure (HistoryCharts X × PlaqueInterval),
      let z := (ζ : Measure (HistoryCharts X × PlaqueInterval))
      let ν := z.map chartEvaluation
      Ergodic (appendPresent F) ν ∧ Ergodic F (ν.map (fun p => p 0)) ∧
      c • plaqueProduct (unitPlaqueLength : Measure PlaqueInterval) z≤z ∧
      z≤C • plaqueProduct (unitPlaqueLength : Measure PlaqueInterval) z ∧
      z ((Prod.fst ⁻¹' chartWrapSet base)ᶜ)=0 ∧
      (∀ i, z ((Prod.fst ⁻¹' chartGoodAt F Λ i)ᶜ)=0) ∧
      z ((Prod.fst ⁻¹' R)ᶜ)=0 := by
  let Xp := HistoryCharts X × PlaqueInterval
  let Tape := ℕ→X
  let P := ProbabilityMeasure Tape
  letI : MetricSpace Tape := TopologicalSpace.metrizableSpaceMetric _
  letI : CompactSpace Tape := inferInstanceAs (CompactSpace (ℕ→X))
  letI : MeasurableSpace P := borel _
  letI : BorelSpace P := ⟨rfl⟩
  letI : MetricSpace P := TopologicalSpace.metrizableSpaceMetric _
  letI : MetricSpace (HistoryCharts X) := TopologicalSpace.metrizableSpaceMetric _
  let e : Xp→Tape := chartEvaluation
  have he : Continuous e := chartEvaluation_continuous
  let μ : ProbabilityMeasure Tape := Ξ.map he.measurable.aemeasurable
  let ξ : Measure Xp := Ξ
  obtain ⟨q,label,hq,hLabel,hFactor,hComponents⟩ :=
    invariant_plaque_law_ergodic_components F hF hΛ Ξ hInv hGood c C hLo hHi
  let l : Xp→P := label ∘ Prod.fst
  have hl : Measurable l := hLabel.comp measurable_fst
  have hMarg : (μ : Measure Tape).map q=ξ.map l := by
    change (ξ.map e).map q=ξ.map l
    rw [Measure.map_map hq he.measurable]
    exact Measure.map_congr (show q ∘ e =ᵐ[ξ] l from hFactor)
  let K := condDistrib id l ξ
  have hK : K ∘ₘ (ξ.map l)=ξ := by
    simpa only [K,Measure.map_id] using
      (condDistrib_comp_map (mβ:=borel P) (μ:=ξ) (X:=l) (Y:=id) hl.aemeasurable measurable_id.aemeasurable)
  have hPreserved {s : Set Xp} (hs : ξ sᶜ=0) : ∀ᵐ p ∂(μ : Measure Tape), K (q p) sᶜ=0 := by
    have hA : ∀ᵐ x ∂(K ∘ₘ ξ.map l), x∈s := by rw [hK]; exact ae_iff.mpr hs
    have hB := Measure.ae_ae_of_ae_comp hA
    rw [←hMarg] at hB
    exact ((Measure.tendsto_ae_map (μ:=(μ : Measure Tape)) hq.aemeasurable).eventually hB).mono
      (fun {p} h => ae_iff.mp h)
  letI : IsProbabilityMeasure (ξ.map (chartEvaluation : Xp→Tape)) :=
    Measure.isProbabilityMeasure_map he.measurable.aemeasurable
  obtain ⟨p,⟨⟨hp,hw⟩,hg⟩,hR'⟩ := (((hComponents.and (hPreserved hWrap)).and (ae_all_iff.mpr
    (fun i => hPreserved (hGood i)))).and (hPreserved hR)).exists
  rcases hp with ⟨hEval,hL,hU,hErg,hState⟩
  let ζ : ProbabilityMeasure Xp := ⟨K (q p),inferInstance⟩
  exact ⟨ζ,hEval.symm ▸ hErg,hEval.symm ▸ hState,hL,hU,hw,hg,hR'⟩

/-- The concrete coupled lift has a full-chart probability whose
consistent histories and physical present marginal are ergodic. -/
theorem coupled_ergodic_full_plaque_law_with_tail
    (L : LiftState→LiftState) (hL : ContDiff ℝ 2 L)
    (F : State→State) (hF : Continuous F) (hLift : Semiconj liftProjection L F)
    (lo hi : ℝ) (hIn : MapsTo F (physicalWindow lo hi) (physicalWindow lo hi))
    {Λ A B H : ℝ} (D : HorizontalConeJetBounds L (liftProjection ⁻¹' physicalWindow lo hi) Λ A B H)
    {Hₓ : ℝ} (hHₓ : 0≤Hₓ)
    (hHorizontal : ∀ y∈liftProjection ⁻¹' physicalWindow lo hi, ∀ v : ℝ×ℝ, ‖v‖≤1 →
      |(fderiv ℝ (fderiv ℝ L) y (1,v) (1,v)).1|≤Hₓ)
    (z : ℝ×ℝ) (hz : z.2∈Icc lo hi)
    (W : SeedInterval) (R : Set (HistoryCharts (BandState lo hi))) (hR : IsClosed R)
    (hKeep : PresentChartProperty L z lo hi R W) :
    let δ := ((Hₓ+A*(2*H/(Λ^2-A-B)))/Λ)/(Λ-1)
    let X := BandState lo hi
    let G := bandDynamics F lo hi hIn
    ∃ ζ : ProbabilityMeasure (HistoryCharts X × PlaqueInterval),
      let law := (ζ : Measure (HistoryCharts X × PlaqueInterval))
      let ν := law.map (chartEvaluation : HistoryCharts X × PlaqueInterval→ℕ→X)
      Ergodic (appendPresent G) ν ∧ Ergodic G (ν.map (fun p => p 0)) ∧
      ENNReal.ofReal (Real.exp (-δ)) • plaqueProduct (unitPlaqueLength : Measure PlaqueInterval) law≤law ∧
      law≤ENNReal.ofReal (Real.exp δ) • plaqueProduct (unitPlaqueLength : Measure PlaqueInterval) law ∧
      law ((Prod.fst ⁻¹' chartWrapSet (bandHorizontal lo hi))ᶜ)=0 ∧
      (∀ i, law ((Prod.fst ⁻¹' chartGoodAt G Λ i)ᶜ)=0) ∧
      law ((Prod.fst ⁻¹' R)ᶜ)=0 ∧
      ∀ i, law ((Prod.fst ⁻¹' seedTailCharts L z lo hi i W)ᶜ)=0 := by
  let X := BandState lo hi
  letI : CompactSpace X := isCompact_iff_compactSpace.mp (show IsCompact (physicalWindow lo hi) from slab_compact lo hi)
  letI : Nonempty X := ⟨bandLine lo hi z hz 0⟩
  obtain ⟨Ξ,hInv,hLo,hHi,hWrap,hGood,hR',hTail⟩ :=
    coupled_invariant_full_plaque_law_with_tail L hL F hF hLift lo hi hIn D hHₓ hHorizontal z hz W R hR hKeep
  let U := R∩⋂ i : ℕ, seedTailCharts L z lo hi i W
  have hUa : ∀ᵐ u ∂(Ξ : Measure (HistoryCharts X × PlaqueInterval)), u.1∈U := by
    have hr : ∀ᵐ u ∂(Ξ : Measure (HistoryCharts X × PlaqueInterval)), u.1∈R :=
      ae_iff.mpr hR'
    have ht : ∀ᵐ u ∂(Ξ : Measure (HistoryCharts X × PlaqueInterval)),
        ∀ i : ℕ, u.1∈seedTailCharts L z lo hi i W :=
      ae_all_iff.mpr (fun i => ae_iff.mpr (hTail i))
    exact (hr.and ht).mono fun _ h => ⟨h.1,mem_iInter.mpr h.2⟩
  obtain ⟨ζ,hHist,hPresent,hLower,hUpper,hWrap',hGood',hU⟩ := exists_ergodic_full_chart_law
    (bandDynamics F lo hi hIn) (bandDynamics_cont F hF lo hi hIn)
    (bandHorizontal lo hi) (bandHorizontal_cont lo hi) D.expander Ξ hInv hWrap hGood U
    (ae_iff.mp hUa) _ _ hLo hHi
  exact ⟨ζ,hHist,hPresent,hLower,hUpper,hWrap',hGood',
    measure_mono_null (compl_subset_compl.mpr (Set.preimage_mono inter_subset_left)) hU,
    fun i => measure_mono_null (compl_subset_compl.mpr (Set.preimage_mono
      (inter_subset_right.trans (iInter_subset _ i)))) hU⟩

theorem coupled_ergodic_full_plaque_law_with
    (L : LiftState→LiftState) (hL : ContDiff ℝ 2 L)
    (F : State→State) (hF : Continuous F) (hLift : Semiconj liftProjection L F)
    (lo hi : ℝ) (hIn : MapsTo F (physicalWindow lo hi) (physicalWindow lo hi))
    {Λ A B H : ℝ} (D : HorizontalConeJetBounds L (liftProjection ⁻¹' physicalWindow lo hi) Λ A B H)
    {Hₓ : ℝ} (hHₓ : 0≤Hₓ)
    (hHorizontal : ∀ y∈liftProjection ⁻¹' physicalWindow lo hi, ∀ v : ℝ×ℝ, ‖v‖≤1 →
      |(fderiv ℝ (fderiv ℝ L) y (1,v) (1,v)).1|≤Hₓ)
    (z : ℝ×ℝ) (hz : z.2∈Icc lo hi)
    (R : Set (HistoryCharts (BandState lo hi))) (hR : IsClosed R) (hKeep : PresentChartProperty L z lo hi R) :
    let δ := ((Hₓ+A*(2*H/(Λ^2-A-B)))/Λ)/(Λ-1)
    let X := BandState lo hi
    let G := bandDynamics F lo hi hIn
    ∃ ζ : ProbabilityMeasure (HistoryCharts X × PlaqueInterval),
      let law := (ζ : Measure (HistoryCharts X × PlaqueInterval))
      let ν := law.map (chartEvaluation : HistoryCharts X × PlaqueInterval→ℕ→X)
      Ergodic (appendPresent G) ν ∧ Ergodic G (ν.map (fun p => p 0)) ∧
      ENNReal.ofReal (Real.exp (-δ)) • plaqueProduct (unitPlaqueLength : Measure PlaqueInterval) law≤law ∧
      law≤ENNReal.ofReal (Real.exp δ) • plaqueProduct (unitPlaqueLength : Measure PlaqueInterval) law ∧
      law ((Prod.fst ⁻¹' chartWrapSet (bandHorizontal lo hi))ᶜ)=0 ∧
      (∀ i, law ((Prod.fst ⁻¹' chartGoodAt G Λ i)ᶜ)=0) ∧
      law ((Prod.fst ⁻¹' R)ᶜ)=0 := by
  obtain ⟨ζ,hInv,hE,hLo,hHi,hW,hP,hKeep',_⟩ := coupled_ergodic_full_plaque_law_with_tail
    L hL F hF hLift lo hi hIn D hHₓ hHorizontal z hz SeedInterval.unit R hR hKeep
  exact ⟨ζ,hInv,hE,hLo,hHi,hW,hP,hKeep'⟩

theorem coupled_ergodic_full_plaque_law
    (L : LiftState→LiftState) (hL : ContDiff ℝ 2 L)
    (F : State→State) (hF : Continuous F) (hLift : Semiconj liftProjection L F)
    (lo hi : ℝ) (hIn : MapsTo F (physicalWindow lo hi) (physicalWindow lo hi))
    {Λ A B H : ℝ} (D : HorizontalConeJetBounds L (liftProjection ⁻¹' physicalWindow lo hi) Λ A B H)
    {Hₓ : ℝ} (hHₓ : 0≤Hₓ)
    (hHorizontal : ∀ y∈liftProjection ⁻¹' physicalWindow lo hi, ∀ v : ℝ×ℝ, ‖v‖≤1 →
      |(fderiv ℝ (fderiv ℝ L) y (1,v) (1,v)).1|≤Hₓ)
    (z : ℝ×ℝ) (hz : z.2∈Icc lo hi) :
    let δ := ((Hₓ+A*(2*H/(Λ^2-A-B)))/Λ)/(Λ-1)
    let X := BandState lo hi
    let G := bandDynamics F lo hi hIn
    ∃ ζ : ProbabilityMeasure (HistoryCharts X × PlaqueInterval),
      let law := (ζ : Measure (HistoryCharts X × PlaqueInterval))
      let ν := law.map (chartEvaluation : HistoryCharts X × PlaqueInterval→ℕ→X)
      Ergodic (appendPresent G) ν ∧ Ergodic G (ν.map (fun p => p 0)) ∧
      ENNReal.ofReal (Real.exp (-δ)) • plaqueProduct (unitPlaqueLength : Measure PlaqueInterval) law≤law ∧
      law≤ENNReal.ofReal (Real.exp δ) • plaqueProduct (unitPlaqueLength : Measure PlaqueInterval) law ∧
      law ((Prod.fst ⁻¹' chartWrapSet (bandHorizontal lo hi))ᶜ)=0 ∧
      ∀ i, law ((Prod.fst ⁻¹' chartGoodAt G Λ i)ᶜ)=0 := by
  obtain ⟨ζ,h₁,h₂,hL',hU,hW,hG,_⟩ :=
    coupled_ergodic_full_plaque_law_with L hL F hF hLift lo hi hIn D hHₓ hHorizontal z hz univ
      isClosed_univ (fun _ _ _ _ _ _ _ => mem_univ _)
  exact ⟨ζ,h₁,h₂,hL',hU,hW,hG⟩

#print axioms exists_ergodic_full_chart_law
#print axioms coupled_ergodic_full_plaque_law
#print axioms coupled_ergodic_full_plaque_law_with_tail
#print axioms coupled_ergodic_full_plaque_law_with

end
end BasinCrisis
