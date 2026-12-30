import NT.DynamicalSystems.BasinCrisis.BandUnstablePrefixLaw
import NT.DynamicalSystems.BasinCrisis.PrefixClippedJointSamples
import NT.DynamicalSystems.BasinCrisis.UnstableArcProvenance

namespace BasinCrisis

open Real Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal BoundedContinuousFunction BasinCrisis

noncomputable section

theorem weak_carries_moving_closed_section {P X : Type*} [TopologicalSpace P]
    [TopologicalSpace X] [CompactSpace X] [LocallyCompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {p : ℕ→P} {p₀ : P}
    {μ : ℕ→ProbabilityMeasure X} {μ₀ : ProbabilityMeasure X}
    {S : Set (P×X)} (hS : IsClosed S)
    [TopologicalSpace.MetrizableSpace (P×X)] (hp : Tendsto p atTop (𝓝 p₀))
    (hμ : Tendsto μ atTop (𝓝 μ₀))
    (hCarry : ∀ i, (μ i : Measure X) {x | (p i,x)∉S}=0) :
    (μ₀ : Measure X) {x | (p₀,x)∉S}=0 := by
  letI : MetricSpace (P×X) := TopologicalSpace.metrizableSpaceMetric _
  letI : MeasurableSpace (P×X) := borel _
  letI : BorelSpace (P×X) := ⟨rfl⟩
  let e (q : P) (x : X) : P×X := (q,x)
  have he (q : P) : Continuous (e q) := continuous_const.prodMk continuous_id
  let ν (i : ℕ) := (μ i).map (he (p i)).measurable.aemeasurable
  let ν₀ := μ₀.map (he p₀).measurable.aemeasurable
  have hν : Tendsto ν atTop (𝓝 ν₀) := weak_map_varying_parameter id continuous_id hp hμ
  have hZero (i : ℕ) : (ν i : Measure (P×X)) Sᶜ=0 := by
    rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply (he _).measurable hS.isOpen_compl.measurableSet]
    exact hCarry i
  have hh := weak_full_closed hν hS (Eventually.of_forall hZero)
  rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply (he _).measurable hS.isOpen_compl.measurableSet] at hh
  exact hh

set_option maxHeartbeats 1800000 in
/-- At a fixed observation age the weak joint law is still made of
exact complete arcs of that age from the limiting unstable graph. -/
theorem unstable_joint_sample_limit_at
    {L : LiftState→LiftState} {F : State→State} (hL : ContDiff ℝ 2 L) (hF : Continuous F)
    (hLift : Semiconj liftProjection L F) {M : ℤ}
    (hDeck : ∀ d q, L (q+deckTranslation d 0)=L q+deckTranslation (M*d) 0)
    (lo hi : ℝ) (hIn : MapsTo F (physicalWindow lo hi) (physicalWindow lo hi))
    {Λ A B H Hₓ : ℝ} (D : HorizontalConeJetBounds L (liftProjection ⁻¹' physicalWindow lo hi) Λ A B H)
    (hHₓ : 0≤Hₓ)
    (hHorizontal : ∀ y∈liftProjection ⁻¹' physicalWindow lo hi, ∀ v : CenterVector, ‖v‖≤1 →
      |(fderiv ℝ (fderiv ℝ L) y (1,v) (1,v)).1|≤Hₓ)
    {p : LiftState} (hp : p.2.2∈Icc lo hi) {r ρ : ℝ}
    (g : LocalLiftGraphSpace p r ρ) (gLocal : ℕ→LocalLiftGraphSpace p r ρ)
    (hConv : Tendsto gLocal atTop (𝓝 g))
    (W : ℕ→SeedInterval) (a : ℕ→C(LocalGraphBase r,ℝ))
    (deck : ℕ→ℤ) (hRange : ∀ m, range (a m)=Icc (W m).left (W m).right)
    (hExact : ∀ m x, (L^[m]) (a m x,p.2)=liftGraphPoint p (gLocal m) x+deckTranslation (deck m) 0)
    (hWidth : ∀ m, ((L^[m]) ((W m).right,p.2)).1-((L^[m]) ((W m).left,p.2)).1=2*r)
    (n : ℕ) (φ : ℕ→ℕ) (hφ : Tendsto φ atTop atTop)
    (σ : ProbabilityMeasure (ℕ→BandState lo hi))
    (hσ : Tendsto (fun k => clippedBandPrefixRecord F hF lo hi hIn p hp (W (φ k)) (φ k) n) atTop (𝓝 σ))
    (R : Set (HistoryCharts (BandState lo hi))) (hR : IsClosed R)
    (hRclip : MapsTo (clipHistoryCharts n) R R)
    (hKeep : ∀ m, PresentChartPropertyAt L p.2 lo hi R (m+n) (W m))
    (hAge : 2≤(Λ^n*exp (-(((Hₓ+A*(2*H/(Λ^2-A-B)))/Λ)/(Λ-1)*(2*r))))*(2*r)) :
    let δ := ((Hₓ+A*(2*H/(Λ^2-A-B)))/Λ)/(Λ-1)
    let err := 2/((Λ^n*exp (-(δ*(2*r))))*(2*r))
    let G := bandDynamics F lo hi hIn
    let P := HistoryCharts (BandState lo hi)
    ∃ ξ : ProbabilityMeasure (P×PlaqueInterval),
      ENNReal.ofReal (exp (-δ)) • plaqueProduct (unitPlaqueLength : Measure PlaqueInterval) (ξ : Measure (P×PlaqueInterval))≤(ξ : Measure _) ∧
      (ξ : Measure (P×PlaqueInterval))≤ENNReal.ofReal (exp δ) • plaqueProduct (unitPlaqueLength : Measure PlaqueInterval) (ξ : Measure _) ∧
      (ξ : Measure (P×PlaqueInterval)) ((Prod.fst ⁻¹' chartWrapSet (bandHorizontal lo hi))ᶜ)=0 ∧
      (∀ i<n, (ξ : Measure (P×PlaqueInterval)) ((Prod.fst ⁻¹' chartGoodAt G Λ i)ᶜ)=0) ∧
      (ξ : Measure (P×PlaqueInterval)) ((Prod.fst ⁻¹' R)ᶜ)=0 ∧
      (ξ : Measure (P×PlaqueInterval)) ((Prod.fst ⁻¹' unstableForwardTailCharts L p g n)ᶜ)=0 ∧
      ∀ f : (ℕ→BandState lo hi)→ᵇ ℝ,
        ‖(∫ x, f x ∂(σ : Measure _))-(∫ x, f x ∂((ξ : Measure _).map chartEvaluation))‖≤(2*‖f‖)*err := by
  let X := BandState lo hi
  let G := bandDynamics F lo hi hIn
  let P := HistoryCharts X
  let dx := unitPlaqueLength
  letI : CompactSpace (BandState lo hi) := isCompact_iff_compactSpace.mp (slab_compact lo hi)
  letI : MetricSpace (HistoryCharts (BandState lo hi)) := TopologicalSpace.metrizableSpaceMetric _
  letI : CompactSpace (UnitLipPlaque PlaqueInterval (BandState lo hi)) := unitLipPlaque_compact
  letI : CompactSpace P := inferInstance
  letI : BorelSpace P := inferInstance
  letI : CompactSpace (P×PlaqueInterval) := inferInstance
  letI : BorelSpace (P×PlaqueInterval) := inferInstance
  letI : CompactSpace (ProbabilityMeasure (P×PlaqueInterval)) := inferInstance
  let δ := ((Hₓ+A*(2*H/(Λ^2-A-B)))/Λ)/(Λ-1)
  let err := 2/((Λ^n*exp (-(δ*(2*r))))*(2*r))
  have hErr : 0≤err := div_nonneg (by norm_num) ((by norm_num : (0:ℝ)≤2).trans hAge)
  have hL' := hL.continuous
  have hG : Continuous G := bandDynamics_cont F hF lo hi hIn
  obtain ⟨J,hJ⟩ := forwardArcChart_bounded_indices (r:=r) (ρ:=ρ) hL' p n
  let S : Set (LocalLiftGraphSpace p r ρ × P) := forwardArcChartPairs L p n J
  have hClosed : IsClosed S := forwardArcChartPairs_closed hL' p n J
  let Q (m : ℕ) : Set P := {Γ | (gLocal m,Γ)∈S}
  have hQ (m : ℕ) : IsClosed (Q m) := hClosed.preimage (continuous_const.prodMk continuous_id)
  have hOrb (k : ℕ) (t : ℝ) : (L^[k]) (t,p.2)∈liftProjection ⁻¹' physicalWindow lo hi := by
    change liftProjection ((L^[k]) (t,p.2))∈physicalWindow lo hi
    rw [hLift.iterate_right]
    exact (hIn.iterate k) hp
  obtain ⟨J₀,C,hC,h₀,hg,hStep,hJ₀,hLog⟩ := lifted_horizontal_jacobian L hL D p.2 hOrb
  have hGrow := (horizontal_iterate_log_distortion _ J₀ D.expander hC h₀ hg hStep hJ₀ hLog).1
  have hMono (k : ℕ) : StrictMono (fun t : ℝ => ((L^[k]) (t,p.2)).1) :=
    strictMono_of_deriv_pos (fun t => (pow_pos (zero_lt_one.trans D.expander) k).trans_le (hGrow k t))
  have hQdata (m : ℕ) : PresentChartPropertyAt L p.2 lo hi (Q m) (m+n) (W m) :=
    prefix_complete_chart_is_forward_arc hDeck (W m) m n (gLocal m) (a m) (deck m)
      (hRange m) (hExact m) (hMono (m+n)) J (hJ (gLocal m))
  have hSample (k : ℕ) := coupled_joint_history_sample_after_prefix L hL F hF hLift lo hi hIn D hHₓ
    hHorizontal p.2 hp (W (φ k)) (R∩Q (φ k)) (hR.inter (hQ (φ k))).measurableSet
    (φ k) n (fun j v Γ hj hv hΓ => ⟨hKeep _ j v Γ hj hv hΓ,hQdata _ j v Γ hj hv hΓ⟩) (hWidth (φ k)) hAge
  choose ζ hLo hHi hW hPast hKeep' hPair using hSample
  let γ (k : ℕ) : ProbabilityMeasure (P×PlaqueInterval) := (ζ k).map (clipJointHistory_continuous n).measurable.aemeasurable
  obtain ⟨ξ,ψ,hψ,hξ⟩ := CompactSpace.tendsto_subseq γ
  have hLims (k : ℕ) := clip_joint_history_density n (ζ (ψ k)) (hLo _) (hHi _)
  have hDensity := joint_plaque_density_limits dx (Real.toNNReal (exp (-δ)))
      (Real.toNNReal (exp δ)) hξ (Eventually.of_forall fun k => by
        simpa only [ENNReal.ofReal_eq_coe_nnreal] using hLims k)
  have clipKeep {U V : Set P} (hV : IsClosed V)
      (hU : ∀ k, (ζ k : Measure (P×PlaqueInterval)) ((Prod.fst ⁻¹' U)ᶜ)=0)
      (hMaps : MapsTo (clipHistoryCharts n) U V) :
      (ξ : Measure (P×PlaqueInterval)) ((Prod.fst ⁻¹' V)ᶜ)=0 := by
    exact weak_full_closed hξ (hV.preimage continuous_fst)
      (Eventually.of_forall fun k => clip_joint_history_carries n (ζ (ψ k)) hV.measurableSet (hU _) hMaps)
  have hRdata (k : ℕ) : (ζ k : Measure (P×PlaqueInterval)) ((Prod.fst ⁻¹' R)ᶜ)=0 :=
    measure_mono_null (compl_subset_compl.mpr (preimage_mono inter_subset_left)) (hKeep' k)
  have hQkeep (k : ℕ) : (ζ k : Measure (P×PlaqueInterval)) ((Prod.fst ⁻¹' Q (φ k))ᶜ)=0 :=
    measure_mono_null (compl_subset_compl.mpr (preimage_mono inter_subset_right)) (hKeep' k)
  have hMoving (k : ℕ) : (γ (ψ k) : Measure (P×PlaqueInterval))
      {y | (gLocal (φ (ψ k)),y.1)∉S}=0 := by
    apply clip_joint_history_carries n (ζ (ψ k)) (hQ _).measurableSet (hQkeep _)
    intro Γ hΓ
    change ∃ j∈J, ForwardArcChartAtIndex L p (gLocal (φ (ψ k))) n j Γ at hΓ
    change ∃ j∈J, ForwardArcChartAtIndex L p (gLocal (φ (ψ k))) n j (clipHistoryCharts n Γ)
    simpa only [ForwardArcChartAtIndex,clipHistoryCharts,Nat.min_zero] using hΓ
  have hSec := weak_carries_moving_closed_section (S:=((fun u : LocalLiftGraphSpace p r ρ × (P×PlaqueInterval) =>
    (u.1,u.2.1)) ⁻¹' S)) (hClosed.preimage (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
      ((hConv.comp hφ).comp hψ.tendsto_atTop) hξ hMoving
  have hTail : (ξ : Measure (P×PlaqueInterval)) ((Prod.fst ⁻¹' unstableForwardTailCharts L p g n)ᶜ)=0 := by
    apply measure_mono_null _ hSec
    intro y hy ha
    obtain ⟨j,_,hj⟩ := ha
    exact hy (subset_closure ⟨n,le_rfl,j,hj⟩)
  refine ⟨ξ,?_,?_,clipKeep (chartWrapSet_closed (bandHorizontal_cont lo hi)) hW
    (clipHistoryCharts_carries_wrap _ _),fun i hi => ?_,clipKeep hR hRdata hRclip,hTail,?_⟩
  · simpa only [ENNReal.ofReal_eq_coe_nnreal] using hDensity.1
  · simpa only [ENNReal.ofReal_eq_coe_nnreal] using hDensity.2
  · exact clipKeep (chartGoodAt_closed hG Λ i) (fun k => hPast k i (by omega))
      (clipHistoryCharts_carries_good G Λ n i hi)
  · exact weak_clipped_joint_observable_gap n (fun k => ζ (ψ k))
      (fun k => bandRecordLaw F hF lo hi hIn p.2 hp (φ (ψ k)+n) (W (φ (ψ k))))
      hξ (hσ.comp hψ.tendsto_atTop) hErr (fun k => hPair (ψ k))

#print axioms weak_carries_moving_closed_section
#print axioms unstable_joint_sample_limit_at

end
end BasinCrisis
