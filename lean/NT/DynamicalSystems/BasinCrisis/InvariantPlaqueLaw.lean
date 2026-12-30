import NT.DynamicalSystems.BasinCrisis.CoupledPlaqueSamples

namespace BasinCrisis

open Filter Function Set MeasureTheory
open scoped Topology ENNReal NNReal BoundedContinuousFunction BasinCrisis

noncomputable section

private theorem plaqueAverage_null_limit {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [HasOuterApproxClosed Y] (p : ℕ→ProbabilityMeasure Y) (K : Set Y)
    (hK : IsClosed K) (h : ∀ᶠ n in atTop, (p n : Measure Y) Kᶜ=0)
    {φ : ℕ→ℕ} (hφ : Tendsto φ atTop atTop) {q : ProbabilityMeasure Y}
    (hq : Tendsto (fun n => plaqueAverage p (φ n)) atTop (𝓝 q)) : (q : Measure Y) Kᶜ=0 := by
  let u (n : ℕ) := ((p n : Measure Y) Kᶜ).toReal
  have hu : Tendsto u atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (h.mono fun {n} hn => by simp only [u,hn,ENNReal.toReal_zero])
  have he (n : ℕ) : ((plaqueAverage p n : Measure Y) Kᶜ).toReal =
    ((n:ℝ)+1)⁻¹ * ∑ k ∈ Finset.range (n+1), u k := by
    rw [plaqueAverage_apply,ENNReal.toReal_mul,ENNReal.toReal_inv,
      ENNReal.toReal_sum (fun k _ => measure_ne_top (p k : Measure Y) _)]
    simp [ENNReal.toReal_add,ENNReal.natCast_ne_top,u]
  have hn : Tendsto (fun n => ((plaqueAverage p (φ n) : Measure Y) Kᶜ).toReal) atTop (𝓝 0) := by
    simp_rw [he]
    have h0 := hu.cesaro.comp (tendsto_add_atTop_nat 1)
    rw [show (fun x : ℕ => (↑x : ℝ)⁻¹ * ∑ i ∈ Finset.range x, u i) ∘ (fun n : ℕ => n+1) =
      fun n : ℕ => ((n:ℝ)+1)⁻¹ * ∑ i ∈ Finset.range (n+1), u i by funext n; simp [Function.comp_def]] at h0
    exact h0.comp hφ
  have hμ : Tendsto (fun n => (plaqueAverage p (φ n) : Measure Y) Kᶜ) atTop (𝓝 0) := by
    have H := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hn
    simpa only [Function.comp_def,ENNReal.ofReal_zero,ENNReal.ofReal_toReal (measure_ne_top _ _)] using H
  have hb := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hq hK.isOpen_compl
  rw [hμ.liminf_eq] at hb
  exact le_antisymm hb bot_le

set_option maxHeartbeats 900000 in
/-- Average the joint laws while retaining the chart marginal and
the horizontal parameter. The projected distribution of complete
histories is invariant, and the density bounds are inherited by
the limit joint law itself. -/
theorem invariant_history_from_joint_observables {X : Type*}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (F : X→X) (hF : Continuous F) (base : X→Circle) (hBase : Continuous base) (Λ : ℝ)
    (ζ : ℕ→ProbabilityMeasure (HistoryCharts X × PlaqueInterval))
    (σ : ℕ→ProbabilityMeasure (ℕ→X))
    (hShift : ∀ n, (σ n).map (appendPresent_continuous hF).measurable.aemeasurable=σ (n+1))
    (c C : ℝ≥0)
    (hDens : ∀ n,
      (c:ℝ≥0∞) • plaqueProduct (unitPlaqueLength : Measure PlaqueInterval) (ζ n : Measure (HistoryCharts X × PlaqueInterval))≤(ζ n : Measure (HistoryCharts X × PlaqueInterval)) ∧
      (ζ n : Measure (HistoryCharts X × PlaqueInterval))≤(C:ℝ≥0∞) • plaqueProduct (unitPlaqueLength : Measure PlaqueInterval) (ζ n : Measure (HistoryCharts X × PlaqueInterval)))
    (hWrap : ∀ n, (ζ n : Measure (HistoryCharts X × PlaqueInterval)) ((Prod.fst ⁻¹' chartWrapSet base)ᶜ)=0)
    (hPast : ∀ i, ∀ᶠ n in atTop, (ζ n : Measure (HistoryCharts X × PlaqueInterval)) ((Prod.fst ⁻¹' chartGoodAt F Λ i)ᶜ)=0)
    (R : Set (HistoryCharts X)) (hR : IsClosed R)
    (hRdata : ∀ n, (ζ n : Measure (HistoryCharts X × PlaqueInterval)) ((Prod.fst ⁻¹' R)ᶜ)=0)
    (Q : ℕ→Set (HistoryCharts X)) (hQ : ∀ i, IsClosed (Q i))
    (hQdata : ∀ i, ∀ᶠ n in atTop, (ζ n : Measure (HistoryCharts X × PlaqueInterval)) ((Prod.fst ⁻¹' Q i)ᶜ)=0)
    (hε : ∀ f : (ℕ→X)→ᵇ ℝ,
      Tendsto (fun n => (∫ x, f x ∂((ζ n : Measure _).map chartEvaluation))-
        (∫ x, f x ∂(σ n : Measure _))) atTop (𝓝 0)) :
    ∃ (Ξ : ProbabilityMeasure (HistoryCharts X × PlaqueInterval)) (φ : ℕ→ℕ),
      let ν := (Ξ : Measure (HistoryCharts X × PlaqueInterval)).map chartEvaluation
      StrictMono φ ∧
      Tendsto (fun n => plaqueAverage σ (φ n)) atTop
        (𝓝 (Ξ.map chartEvaluation_continuous.measurable.aemeasurable)) ∧
      MeasurePreserving (appendPresent F) ν ν ∧
      (c:ℝ≥0∞) • plaqueProduct (unitPlaqueLength : Measure PlaqueInterval) (Ξ : Measure (HistoryCharts X × PlaqueInterval))≤(Ξ : Measure (HistoryCharts X × PlaqueInterval)) ∧
      (Ξ : Measure (HistoryCharts X × PlaqueInterval))≤(C:ℝ≥0∞) • plaqueProduct (unitPlaqueLength : Measure PlaqueInterval) (Ξ : Measure (HistoryCharts X × PlaqueInterval)) ∧
      (Ξ : Measure (HistoryCharts X × PlaqueInterval)) ((Prod.fst ⁻¹' chartWrapSet base)ᶜ)=0 ∧
      (∀ i, (Ξ : Measure (HistoryCharts X × PlaqueInterval)) ((Prod.fst ⁻¹' chartGoodAt F Λ i)ᶜ)=0) ∧
      (Ξ : Measure (HistoryCharts X × PlaqueInterval)) ((Prod.fst ⁻¹' R)ᶜ)=0 ∧
      ∀ i, (Ξ : Measure (HistoryCharts X × PlaqueInterval)) ((Prod.fst ⁻¹' Q i)ᶜ)=0 := by
  letI : MetricSpace (HistoryCharts X) := TopologicalSpace.metrizableSpaceMetric _
  let e : HistoryCharts X × PlaqueInterval→ℕ→X := chartEvaluation
  have hE : Continuous e := chartEvaluation_continuous
  let μ (n : ℕ) : ProbabilityMeasure (ℕ→X) := (ζ n).map hE.measurable.aemeasurable
  obtain ⟨Ξ,φ,hφ,hΞ⟩ := CompactSpace.tendsto_subseq (plaqueAverage ζ)
  have hLim : Tendsto (fun n => plaqueAverage ζ (φ n)) atTop (𝓝 Ξ) := hΞ
  have hφ' : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hProj : Tendsto (fun n => plaqueAverage μ (φ n)) atTop (𝓝 (Ξ.map hE.measurable.aemeasurable)) := by
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hLim hE
    simpa only [plaqueAverage_map ζ hE.measurable,μ] using h
  have hCmp : Tendsto (fun n => plaqueAverage σ (φ n)) atTop
      (𝓝 (Ξ.map hE.measurable.aemeasurable)) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    have h1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hProj f
    have h2 := (plaqueAverage_integral_difference_tendsTo_zero μ σ f (hε f)).comp hφ'
    simpa only [Function.comp_def,sub_sub_cancel,mul_zero,sub_zero] using h1.sub h2
  have hInv := plaqueAverage_limit_invariant _ (appendPresent_continuous hF) σ μ hShift hε hφ' hProj
  have hBd : ∀ᶠ k in atTop,
      (c:ℝ≥0∞) • plaqueProduct (unitPlaqueLength : Measure PlaqueInterval) (plaqueAverage ζ (φ k) : Measure (HistoryCharts X × PlaqueInterval)) ≤
        (plaqueAverage ζ (φ k) : Measure (HistoryCharts X × PlaqueInterval)) ∧
      (plaqueAverage ζ (φ k) : Measure (HistoryCharts X × PlaqueInterval))≤
        (C:ℝ≥0∞) • plaqueProduct (unitPlaqueLength : Measure PlaqueInterval) (plaqueAverage ζ (φ k) : Measure (HistoryCharts X × PlaqueInterval)) :=
    Eventually.of_forall fun k => plaqueAverage_density_comparison (unitPlaqueLength : Measure PlaqueInterval)
      c C ζ hDens (φ k)
  have hB := joint_plaque_density_limits unitPlaqueLength c C hLim hBd
  exact ⟨Ξ,φ,hφ,hCmp,⟨(appendPresent_continuous hF).measurable,hInv⟩,hB.1,hB.2,
    plaqueAverage_null_limit ζ _ ((chartWrapSet_closed hBase).preimage continuous_fst)
      (Eventually.of_forall hWrap) hφ' hLim,
    fun i => plaqueAverage_null_limit ζ _ ((chartGoodAt_closed hF Λ i).preimage continuous_fst)
      (hPast i) hφ' hLim,
    plaqueAverage_null_limit ζ _ (hR.preimage continuous_fst)
      (Eventually.of_forall hRdata) hφ' hLim,
    fun i => plaqueAverage_null_limit ζ _ ((hQ i).preimage continuous_fst)
      (hQdata i) hφ' hLim⟩

theorem invariant_history_from_joint_samples_with_tail {X : Type*}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (F : X→X) (hF : Continuous F) (base : X→Circle) (hBase : Continuous base) (Λ : ℝ)
    (ζ : ℕ→ProbabilityMeasure (HistoryCharts X × PlaqueInterval))
    (σ : ℕ→ProbabilityMeasure (ℕ→X))
    (hShift : ∀ n, (σ n).map (appendPresent_continuous hF).measurable.aemeasurable=σ (n+1))
    (c C : ℝ≥0)
    (hDens : ∀ n,
      (c:ℝ≥0∞) • plaqueProduct (unitPlaqueLength : Measure PlaqueInterval) (ζ n : Measure (HistoryCharts X × PlaqueInterval))≤(ζ n : Measure (HistoryCharts X × PlaqueInterval)) ∧
      (ζ n : Measure (HistoryCharts X × PlaqueInterval))≤(C:ℝ≥0∞) • plaqueProduct (unitPlaqueLength : Measure PlaqueInterval) (ζ n : Measure (HistoryCharts X × PlaqueInterval)))
    (hWrap : ∀ n, (ζ n : Measure (HistoryCharts X × PlaqueInterval)) ((Prod.fst ⁻¹' chartWrapSet base)ᶜ)=0)
    (hPast : ∀ i, ∀ᶠ n in atTop, (ζ n : Measure (HistoryCharts X × PlaqueInterval)) ((Prod.fst ⁻¹' chartGoodAt F Λ i)ᶜ)=0)
    (R : Set (HistoryCharts X)) (hR : IsClosed R)
    (hRdata : ∀ n, (ζ n : Measure (HistoryCharts X × PlaqueInterval)) ((Prod.fst ⁻¹' R)ᶜ)=0)
    (Q : ℕ→Set (HistoryCharts X)) (hQ : ∀ i, IsClosed (Q i))
    (hQdata : ∀ i, ∀ᶠ n in atTop, (ζ n : Measure (HistoryCharts X × PlaqueInterval)) ((Prod.fst ⁻¹' Q i)ᶜ)=0)
    (err : ℕ→ℝ) (hErr : Tendsto err atTop (𝓝 0)) (hNonneg : ∀ n, 0≤err n)
    (hAgree : ∀ n, ∃ common r s : Measure (ℕ→X),
      (σ n : Measure _)=common+r ∧ (ζ n : Measure (HistoryCharts X × PlaqueInterval)).map chartEvaluation=common+s ∧
      r univ≤ENNReal.ofReal (err n) ∧ s univ≤ENNReal.ofReal (err n)) :
    ∃ Ξ : ProbabilityMeasure (HistoryCharts X × PlaqueInterval),
      let ν := (Ξ : Measure (HistoryCharts X × PlaqueInterval)).map chartEvaluation
      MeasurePreserving (appendPresent F) ν ν ∧
      (c:ℝ≥0∞) • plaqueProduct (unitPlaqueLength : Measure PlaqueInterval) (Ξ : Measure (HistoryCharts X × PlaqueInterval))≤(Ξ : Measure (HistoryCharts X × PlaqueInterval)) ∧
      (Ξ : Measure (HistoryCharts X × PlaqueInterval))≤(C:ℝ≥0∞) • plaqueProduct (unitPlaqueLength : Measure PlaqueInterval) (Ξ : Measure (HistoryCharts X × PlaqueInterval)) ∧
      (Ξ : Measure (HistoryCharts X × PlaqueInterval)) ((Prod.fst ⁻¹' chartWrapSet base)ᶜ)=0 ∧
      (∀ i, (Ξ : Measure (HistoryCharts X × PlaqueInterval)) ((Prod.fst ⁻¹' chartGoodAt F Λ i)ᶜ)=0) ∧
      (Ξ : Measure (HistoryCharts X × PlaqueInterval)) ((Prod.fst ⁻¹' R)ᶜ)=0 ∧
      ∀ i, (Ξ : Measure (HistoryCharts X × PlaqueInterval)) ((Prod.fst ⁻¹' Q i)ᶜ)=0 := by
  let μ (n : ℕ) := (ζ n).map chartEvaluation_continuous.measurable.aemeasurable
  choose p r s hσ hμ hr hs using hAgree
  have hε (f : (ℕ→X)→ᵇ ℝ) :
      Tendsto (fun n => (∫ x, f x ∂(μ n : Measure _))-(∫ x, f x ∂(σ n : Measure _))) atTop (𝓝 0) :=
    common_part_integral_difference μ σ p s r err hμ hσ hs hr hErr hNonneg f
  obtain ⟨Ξ,_,_,_,hInv,hLo,hHi,hW,hP,hR',hQ'⟩ :=
    invariant_history_from_joint_observables F hF base hBase Λ ζ σ hShift c C hDens hWrap hPast
      R hR hRdata Q hQ hQdata hε
  exact ⟨Ξ,hInv,hLo,hHi,hW,hP,hR',hQ'⟩

theorem invariant_history_from_joint_samples {X : Type*}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (F : X→X) (hF : Continuous F) (base : X→Circle) (hBase : Continuous base) (Λ : ℝ)
    (ζ : ℕ→ProbabilityMeasure (HistoryCharts X × PlaqueInterval))
    (σ : ℕ→ProbabilityMeasure (ℕ→X))
    (hShift : ∀ n, (σ n).map (appendPresent_continuous hF).measurable.aemeasurable=σ (n+1))
    (c C : ℝ≥0)
    (hDens : ∀ n,
      (c:ℝ≥0∞) • plaqueProduct (unitPlaqueLength : Measure PlaqueInterval) (ζ n : Measure (HistoryCharts X × PlaqueInterval))≤(ζ n : Measure (HistoryCharts X × PlaqueInterval)) ∧
      (ζ n : Measure (HistoryCharts X × PlaqueInterval))≤(C:ℝ≥0∞) • plaqueProduct (unitPlaqueLength : Measure PlaqueInterval) (ζ n : Measure (HistoryCharts X × PlaqueInterval)))
    (hWrap : ∀ n, (ζ n : Measure (HistoryCharts X × PlaqueInterval)) ((Prod.fst ⁻¹' chartWrapSet base)ᶜ)=0)
    (hPast : ∀ i, ∀ᶠ n in atTop, (ζ n : Measure (HistoryCharts X × PlaqueInterval)) ((Prod.fst ⁻¹' chartGoodAt F Λ i)ᶜ)=0)
    (R : Set (HistoryCharts X)) (hR : IsClosed R)
    (hRdata : ∀ n, (ζ n : Measure (HistoryCharts X × PlaqueInterval)) ((Prod.fst ⁻¹' R)ᶜ)=0)
    (err : ℕ→ℝ) (hErr : Tendsto err atTop (𝓝 0)) (hNonneg : ∀ n, 0≤err n)
    (hAgree : ∀ n, ∃ common r s : Measure (ℕ→X),
      (σ n : Measure _)=common+r ∧ (ζ n : Measure (HistoryCharts X × PlaqueInterval)).map chartEvaluation=common+s ∧
      r univ≤ENNReal.ofReal (err n) ∧ s univ≤ENNReal.ofReal (err n)) :
    ∃ Ξ : ProbabilityMeasure (HistoryCharts X × PlaqueInterval),
      let ν := (Ξ : Measure (HistoryCharts X × PlaqueInterval)).map chartEvaluation
      MeasurePreserving (appendPresent F) ν ν ∧
      (c:ℝ≥0∞) • plaqueProduct (unitPlaqueLength : Measure PlaqueInterval) (Ξ : Measure (HistoryCharts X × PlaqueInterval))≤(Ξ : Measure (HistoryCharts X × PlaqueInterval)) ∧
      (Ξ : Measure (HistoryCharts X × PlaqueInterval))≤(C:ℝ≥0∞) • plaqueProduct (unitPlaqueLength : Measure PlaqueInterval) (Ξ : Measure (HistoryCharts X × PlaqueInterval)) ∧
      (Ξ : Measure (HistoryCharts X × PlaqueInterval)) ((Prod.fst ⁻¹' chartWrapSet base)ᶜ)=0 ∧
      (∀ i, (Ξ : Measure (HistoryCharts X × PlaqueInterval)) ((Prod.fst ⁻¹' chartGoodAt F Λ i)ᶜ)=0) ∧
      (Ξ : Measure (HistoryCharts X × PlaqueInterval)) ((Prod.fst ⁻¹' R)ᶜ)=0 := by
  obtain ⟨Ξ,hInv,hL,hU,hW,hP,hKeep,_⟩ := invariant_history_from_joint_samples_with_tail
    F hF base hBase Λ ζ σ hShift c C hDens hWrap hPast R hR hRdata
    (fun _ => univ) (fun _ => isClosed_univ) (fun _ => Eventually.of_forall (fun _ => by simp))
    err hErr hNonneg hAgree
  exact ⟨Ξ,hInv,hL,hU,hW,hP,hKeep⟩

set_option maxHeartbeats 1000000 in
/-- The actual coupled precritical construction produces an
invariant law of consistent histories carried by full unit
plaques with the quantitative density bounds. -/
theorem coupled_invariant_full_plaque_law_with_tail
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
    ∃ Ξ : ProbabilityMeasure (HistoryCharts X × PlaqueInterval),
      let ν := (Ξ : Measure (HistoryCharts X × PlaqueInterval)).map (chartEvaluation : HistoryCharts X × PlaqueInterval→ℕ→X)
      MeasurePreserving (appendPresent G) ν ν ∧
      ENNReal.ofReal (Real.exp (-δ)) • plaqueProduct (unitPlaqueLength : Measure PlaqueInterval) (Ξ : Measure (HistoryCharts X × PlaqueInterval))≤(Ξ : Measure (HistoryCharts X × PlaqueInterval)) ∧
      (Ξ : Measure (HistoryCharts X × PlaqueInterval))≤ENNReal.ofReal (Real.exp δ) • plaqueProduct (unitPlaqueLength : Measure PlaqueInterval) (Ξ : Measure (HistoryCharts X × PlaqueInterval)) ∧
      (Ξ : Measure (HistoryCharts X × PlaqueInterval)) ((Prod.fst ⁻¹' chartWrapSet (bandHorizontal lo hi))ᶜ)=0 ∧
      (∀ i, (Ξ : Measure (HistoryCharts X × PlaqueInterval)) ((Prod.fst ⁻¹' chartGoodAt G Λ i)ᶜ)=0) ∧
      (Ξ : Measure (HistoryCharts X × PlaqueInterval)) ((Prod.fst ⁻¹' R)ᶜ)=0 ∧
      ∀ i, (Ξ : Measure (HistoryCharts X × PlaqueInterval))
        ((Prod.fst ⁻¹' seedTailCharts L z lo hi i W)ᶜ)=0 := by
  let X := BandState lo hi
  letI : CompactSpace X := isCompact_iff_compactSpace.mp (show IsCompact (physicalWindow lo hi) from slab_compact lo hi)
  let G := bandDynamics F lo hi hIn
  have hG : Continuous G := bandDynamics_cont F hF lo hi hIn
  let base := bandHorizontal lo hi
  have hBase : Continuous base := bandHorizontal_cont lo hi
  let δ := ((Hₓ+A*(2*H/(Λ^2-A-B)))/Λ)/(Λ-1)
  have hEv : ∀ᶠ n : ℕ in atTop, (2:ℝ)≤Λ^n*W.width := by
    filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt D.expander).eventually_ge_atTop (2/W.width)]
      with n hn
    exact (div_le_iff₀ W.width_pos).mp hn
  obtain ⟨N,hN⟩ := eventually_atTop.mp hEv
  let σ (n : ℕ) := bandRecordLaw F hF lo hi hIn z hz (N+n) W
  let c : ℝ≥0 := Real.toNNReal (Real.exp (-δ))
  let C : ℝ≥0 := Real.toNNReal (Real.exp δ)
  let err (n : ℕ) := W.width⁻¹*(2/Λ^(N+n))
  let U (i : ℕ) := seedTailCharts L z lo hi i W
  have hU (i : ℕ) : IsClosed (U i) := seedTailCharts_closed L z lo hi i W
  have hTailAt (n : ℕ) : PresentChartPropertyAt L z lo hi (U n) (N+n) W :=
    seedTailCharts_at L z lo hi (N:=n) (n:=N+n) (by omega) W
  have hSample (n : ℕ) := coupled_joint_history_sample L hL F hF hLift lo hi hIn D hHₓ hHorizontal z hz W
    (R∩U n) (hR.inter (hU n)).measurableSet (N+n)
    (fun j inv H hj hi hH =>
      ⟨hKeep (N+n) j inv H hj hi hH,hTailAt n j inv H hj hi hH⟩) (hN _ (by omega))
  choose ζ hLo hHi hW hP hKeep' hCompare using hSample
  have hR' (n : ℕ) : (ζ n : Measure (HistoryCharts X × PlaqueInterval))
      ((Prod.fst ⁻¹' R)ᶜ)=0 :=
    measure_mono_null (compl_subset_compl.mpr (Set.preimage_mono inter_subset_left)) (hKeep' n)
  have hTail (i : ℕ) : ∀ᶠ n in atTop, (ζ n : Measure (HistoryCharts X × PlaqueInterval))
      ((Prod.fst ⁻¹' U i)ᶜ)=0 := by
    filter_upwards [eventually_ge_atTop i] with n hn
    exact measure_mono_null (compl_subset_compl.mpr (Set.preimage_mono
      (inter_subset_right.trans (seedTailCharts_anti L z lo hi hn W)))) (hKeep' n)
  have hSM : Measurable (appendPresent G) := by
    apply measurable_pi_lambda
    intro i
    cases i with
    | zero => exact hG.measurable.comp (measurable_pi_apply 0)
    | succ i => exact measurable_pi_apply i
  have hShift (n : ℕ) :
      (σ n).map hSM.aemeasurable=σ (n+1) := by
    simpa only [σ,Nat.add_assoc] using exactLineRecord_shift G hG _ (bandLine_cont lo hi z hz) (N+n) W
  have hEventually (i : ℕ) : ∀ᶠ n in atTop, (ζ n : Measure (HistoryCharts X × PlaqueInterval)) ((Prod.fst ⁻¹' chartGoodAt G Λ i)ᶜ)=0 := by
    filter_upwards [eventually_ge_atTop (i+1)] with n hn
    exact hP n i (by omega)
  have hp : 0 < Λ := zero_lt_one.trans D.expander
  have hErr : Tendsto err atTop (𝓝 0) := by
    have hN' : Tendsto (fun n : ℕ => N+n) atTop atTop :=
      tendsto_atTop_mono (fun n => by change n≤N+n; omega) tendsto_id
    have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hp.le)
      ((inv_lt_one₀ hp).mpr D.expander)).comp hN'
    simpa only [err,div_eq_mul_inv,←inv_pow,Function.comp_def,mul_zero,mul_assoc] using h0.const_mul (W.width⁻¹*(2:ℝ))
  exact invariant_history_from_joint_samples_with_tail G hG base hBase Λ ζ σ hShift c C
    (fun n => ⟨hLo n,hHi n⟩) hW hEventually R hR hR' U hU hTail err hErr
    (fun _ => mul_nonneg (inv_nonneg.mpr W.width_pos.le) (by positivity)) hCompare

theorem coupled_invariant_full_plaque_law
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
    ∃ Ξ : ProbabilityMeasure (HistoryCharts X × PlaqueInterval),
      let ν := (Ξ : Measure (HistoryCharts X × PlaqueInterval)).map (chartEvaluation : HistoryCharts X × PlaqueInterval→ℕ→X)
      MeasurePreserving (appendPresent G) ν ν ∧
      ENNReal.ofReal (Real.exp (-δ)) • plaqueProduct (unitPlaqueLength : Measure PlaqueInterval) (Ξ : Measure (HistoryCharts X × PlaqueInterval))≤(Ξ : Measure (HistoryCharts X × PlaqueInterval)) ∧
      (Ξ : Measure (HistoryCharts X × PlaqueInterval))≤ENNReal.ofReal (Real.exp δ) • plaqueProduct (unitPlaqueLength : Measure PlaqueInterval) (Ξ : Measure (HistoryCharts X × PlaqueInterval)) ∧
      (Ξ : Measure (HistoryCharts X × PlaqueInterval)) ((Prod.fst ⁻¹' chartWrapSet (bandHorizontal lo hi))ᶜ)=0 ∧
      (∀ i, (Ξ : Measure (HistoryCharts X × PlaqueInterval)) ((Prod.fst ⁻¹' chartGoodAt G Λ i)ᶜ)=0) ∧
      (Ξ : Measure (HistoryCharts X × PlaqueInterval)) ((Prod.fst ⁻¹' R)ᶜ)=0 := by
  obtain ⟨Ξ,hInv,hL,hU,hW,hP,hKeep,_⟩ := coupled_invariant_full_plaque_law_with_tail
    L hL F hF hLift lo hi hIn D hHₓ hHorizontal z hz SeedInterval.unit R hR hKeep
  exact ⟨Ξ,hInv,hL,hU,hW,hP,hKeep⟩

#print axioms invariant_history_from_joint_samples
#print axioms invariant_history_from_joint_observables
#print axioms invariant_history_from_joint_samples_with_tail
#print axioms coupled_invariant_full_plaque_law_with_tail
#print axioms coupled_invariant_full_plaque_law

end
end BasinCrisis
