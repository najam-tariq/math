import NT.DynamicalSystems.BasinCrisis.SupportedForwardLimit

namespace BasinCrisis

open Filter Function MeasureTheory Set
open scoped Topology ENNReal BasinCrisis

noncomputable section

theorem support_mapsTo_map {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    {f : X→Y} (hf : Continuous f) (m : Measure X) :
    MapsTo f m.support (m.map f).support := by
  intro x hx
  rw [Measure.support_eq_forall_isOpen] at hx ⊢
  intro U hU hO
  rw [Measure.map_apply hf.measurable hO.measurableSet]
  exact hx (f ⁻¹' U) hU (hO.preimage hf)

theorem supportedForwardBasin_of_tracking_support {X : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {T : X→X}
    (hT : Continuous T) {m : ProbabilityMeasure X}
    (hP : MeasurePreserving T (m : Measure X) (m : Measure X))
    {x y : X} (hx : x∈(m : Measure X).support) (hy : y∈forwardBasin T m)
    (hTrack : Tendsto (fun n : ℕ => dist ((T^[n]) y) ((T^[n]) x)) atTop (𝓝 0)) :
    y∈supportedForwardBasin T m := by
  have hSup := support_mapsTo_map hT (m : Measure X)
  rw [hP.map_eq] at hSup
  refine ⟨hy,squeeze_zero (fun _ => Metric.infDist_nonneg) (fun n => ?_) hTrack⟩
  exact Metric.infDist_le_dist_of_mem (hSup.iterate n hx)

theorem HasLiftedStableGraphAt.in_supported_basin_of_mem_support
    {L : LiftState→LiftState} {F : State→State}
    (hF : Continuous F) (hLift : Semiconj liftProjection L F)
    {m : ProbabilityMeasure State} (hP : MeasurePreserving F (m : Measure State) (m : Measure State))
    {p : LiftState} (hp : liftProjection p∈(m : Measure State).support)
    {kappa r B : ℝ} (hκ : 0<kappa)
    (h : HasLiftedStableGraphAt L p kappa r B (liftProjection ⁻¹' forwardBasin F m)) :
    HasLiftedStableGraphAt L p kappa r B (liftProjection ⁻¹' supportedForwardBasin F m) := by
  obtain ⟨J,N,hCenter,hN,g,hZero,hLip,hQuad,hBasin,hTrack⟩ := h
  refine ⟨J,N,hCenter,hN,g,hZero,hLip,hQuad,fun s => ?_,hTrack⟩
  exact supportedForwardBasin_of_tracking_support hF hP hp (hBasin s)
    (projected_tracking_of_lifted_bound hLift hκ (hTrack s))

/-- A tracked compact plaque certificate for the supported basin of
the same selected physical law. The chart and source tail stay fixed. -/
def SupportedStablePlaqueFor {L : LiftState→LiftState} {F : State→State}
    {hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop)}
    (D : RealizedBandCenterLaw L F 0 highTop hIn) (δ ε η : ℝ) : Prop :=
  ∃ (Γ : HistoryCharts UpperBandState) (K : Set PlaqueInterval) (R B : ℝ),
    let G := bandDynamics F 0 highTop hIn
    let gamma := min (δ^2/16) (ε^2*η)/8
    let m := D.law.map measurable_subtype_coe.aemeasurable
    Γ∈chartWrapSet (bandHorizontal 0 highTop) ∧
    (∀ i, Γ∈chartGoodAt G D.backward_expansion i) ∧
    (∀ i, Γ∈D.source.tail i) ∧
    0 < gamma ∧ IsCompact K ∧ 0 < (unitPlaqueLength : Measure PlaqueInterval) K ∧
    0 < R ∧ 1≤B ∧
    ∀ t : PlaqueInterval, t∈K → t.val∈Ioo (0:ℝ) 1 ∧
      ∀ (p : LiftState), liftProjection p=((Γ 0).1 t).val →
        HasLiftedStableGraphAt L p (gamma/2) R B (liftProjection ⁻¹' supportedForwardBasin F m)

theorem PrecriticalStablePlaqueFor.to_supported
    {L : LiftState→LiftState} {F : State→State}
    {hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop)}
    (hF : Continuous F) (hLift : Semiconj liftProjection L F)
    {D : RealizedBandCenterLaw L F 0 highTop hIn} {δ ε η : ℝ}
    (h : PrecriticalStablePlaqueFor D δ ε η) : SupportedStablePlaqueFor D δ ε η := by
  obtain ⟨Γ,K,R,B,hWrap,hHistory,hTail,hGamma,hK,hMass,hR,hB,hGraph⟩ := h
  refine ⟨Γ,K,R,B,hWrap,hHistory,hTail,hGamma,hK,hMass,hR,hB,fun t ht => ?_⟩
  obtain ⟨hi,_,hSup,hStable⟩ := hGraph t ht
  refine ⟨hi,fun p hp => ?_⟩
  have hMap := support_mapsTo_map
    (continuous_subtype_val : Continuous (Subtype.val : UpperBandState→State))
    (D.law : Measure UpperBandState)
  have hPhys := hMap hSup
  rw [←hp] at hPhys
  exact (hStable p hp).in_supported_basin_of_mem_support hF hLift
    (m:=D.law.map measurable_subtype_coe.aemeasurable)
    (D.physical_law_ergodic hF.measurable).toMeasurePreserving hPhys (half_pos hGamma)

#print axioms PrecriticalStablePlaqueFor.to_supported
#print axioms support_mapsTo_map
#print axioms supportedForwardBasin_of_tracking_support
#print axioms HasLiftedStableGraphAt.in_supported_basin_of_mem_support

end
end BasinCrisis
