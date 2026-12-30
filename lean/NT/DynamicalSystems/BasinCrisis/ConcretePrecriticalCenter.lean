import NT.DynamicalSystems.BasinCrisis.RealizedCenterGraph
import NT.DynamicalSystems.BasinCrisis.ReferenceHeightParameter

namespace BasinCrisis

open Real Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal BoundedContinuousFunction BasinCrisis

noncomputable section

/-- The closed families of charts attached to the source of a joint law.
The derivative and rate arguments do not choose or change this source. -/
structure CenterChartSource (L : LiftState→LiftState) (lo hi : ℝ) where
  tail : ℕ→Set (HistoryCharts (BandState lo hi))
  closed_tail : ∀ i, IsClosed (tail i)

def CenterChartSource.horizontal (L : LiftState→LiftState) (lo hi : ℝ)
    (z : CenterVector) (W : SeedInterval) : CenterChartSource L lo hi :=
  ⟨fun i => seedTailCharts L z lo hi i W, fun i => seedTailCharts_closed L z lo hi i W⟩

/-- The data for one realization of an ergodic center law on
the physical band, including the derivative identity for the
original lifted iterates. -/
structure RealizedBandCenterLaw (L : LiftState→LiftState) (F : State→State) (lo hi : ℝ)
    (hIn : MapsTo F (physicalWindow lo hi) (physicalWindow lo hi)) where
  slope : BandState lo hi →ᵇ (CenterVector→L[ℝ] ℝ)
  field : C(BandState lo hi,CenterVector→L[ℝ] CenterVector)
  law : ProbabilityMeasure (BandState lo hi)
  ergodic : Ergodic (bandDynamics F lo hi hIn) (law : Measure (BandState lo hi))
  charts : ProbabilityMeasure (HistoryCharts (BandState lo hi) × PlaqueInterval)
  source : CenterChartSource L lo hi
  chart_source_tail : ∀ j, (charts : Measure (HistoryCharts (BandState lo hi) × PlaqueInterval))
    ((Prod.fst ⁻¹' source.tail j)ᶜ)=0
  present_eq : (law : Measure (BandState lo hi)) =
    (charts : Measure (HistoryCharts (BandState lo hi) × PlaqueInterval)).map
      (fun u => (u.1 0).1 u.2)
  chart_weight : ℝ≥0∞
  chart_weight_ne_zero : chart_weight ≠ 0
  chart_lower : chart_weight • plaqueProduct (unitPlaqueLength : Measure PlaqueInterval)
    (charts : Measure (HistoryCharts (BandState lo hi) × PlaqueInterval)) ≤
      (charts : Measure (HistoryCharts (BandState lo hi) × PlaqueInterval))
  chart_wrap : (charts : Measure (HistoryCharts (BandState lo hi) × PlaqueInterval))
    ((Prod.fst ⁻¹' chartWrapSet (bandHorizontal lo hi))ᶜ) = 0
  backward_expansion : ℝ
  backward_expansion_gt_one : 1 < backward_expansion
  chart_history : ∀ j, (charts : Measure (HistoryCharts (BandState lo hi) × PlaqueInterval))
    ((Prod.fst ⁻¹' chartGoodAt (bandDynamics F lo hi hIn) backward_expansion j)ᶜ) = 0
  slope_norm : ‖slope‖≤1
  realizes : ∀ (p : LiftState) (hp : p.2.2∈Icc lo hi) (n : ℕ) (v : CenterVector),
    let x : BandState lo hi := ⟨liftProjection p,hp⟩
    let G := bandDynamics F lo hi hIn
    let u := centerBlockProduct G field n x v
    fderiv ℝ (L^[n]) p (slope x v,v)=(slope ((G^[n]) x) u,u)

theorem reference_precritical_band_forward
    {k : ℕ} {δ ν ε η μ ρ : ℝ} (P : GoodParameters ε η ρ) (hμ : μ≤0) (hμρ : |μ|≤ρ) :
    MapsTo (reference k δ ν ε η μ) (physicalWindow 0 highTop) (physicalWindow 0 highTop) := by
  rcases hμ.eq_or_lt with hz|hn
  · subst μ
    exact P.critical_upper
  · exact fun _ hp => openSlab_subset 0 highTop (P.precritical_strict hμρ hn hp)

private theorem centerDiagonal_lower (a b r : ℝ) (hr : 0≤r) (ha : r≤a) (hb : r≤b) (v : CenterVector) :
    r*‖v‖≤‖centerDiagonal a b v‖ := by
  change r*‖v‖≤‖(a*v.1,b*v.2)‖
  rw [Prod.norm_mk,Prod.norm_mk,norm_mul,norm_mul,
    Real.norm_of_nonneg (hr.trans ha),Real.norm_of_nonneg (hr.trans hb)]
  rcases le_total ‖v.1‖ ‖v.2‖ with h|h
  · rw [max_eq_right h]
    exact (mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans (le_max_right _ _)
  · rw [max_eq_left h]
    exact (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans (le_max_left _ _)

/-- Source-specific production of joint laws under the same block
bounds used in the rate comparison. The source condition is retained
on the exact joint law passed to the comparison. -/
def UpperBandSourceSupply (L : LiftState→LiftState) (F : State→State)
    (hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop))
    (Λ S : ℝ) (Q : CenterChartSource L 0 highTop→Prop) : Prop :=
  ∀ {A B H : ℝ}, HorizontalConeJetBounds L (liftProjection ⁻¹' physicalWindow 0 highTop) Λ A B H →
    0≤A → (∀ p∈liftProjection ⁻¹' physicalWindow 0 highTop, ∀ v : CenterVector, ‖v‖≤1 →
      |(fderiv ℝ (fderiv ℝ L) p (1,v) (1,v)).1|≤A) →
    let γ := ((A+A*(2*H/(Λ^2-A-B)))/Λ)/(Λ-1)
    let G := bandDynamics F 0 highTop hIn
    ∃ (ζ : ProbabilityMeasure UpperBandCharts) (src : CenterChartSource L 0 highTop),
      let law := (ζ : Measure UpperBandCharts)
      let ν := law.map chartEvaluation
      Q src ∧ Ergodic (appendPresent G) ν ∧ Ergodic G (ν.map (fun p => p 0)) ∧
      ENNReal.ofReal (exp (-γ)) • plaqueProduct (unitPlaqueLength : Measure PlaqueInterval) law≤law ∧
      law≤ENNReal.ofReal (exp γ) • plaqueProduct (unitPlaqueLength : Measure PlaqueInterval) law ∧
      law ((Prod.fst ⁻¹' chartWrapSet (bandHorizontal 0 highTop))ᶜ)=0 ∧
      (∀ j, law ((Prod.fst ⁻¹' chartGoodAt G Λ j)ᶜ)=0) ∧
      law ((Prod.fst ⁻¹' chartAngleBound 0 highTop S)ᶜ)=0 ∧
      ∀ j, law ((Prod.fst ⁻¹' src.tail j)ᶜ)=0

theorem horizontal_upperBand_source_supply
    {k : ℕ} (hk : 2≤k) {δ : ℝ} (hδ : 0≤δ) (hδ' : δ≤1/8)
    (ν ε η μ : ℝ) {L : LiftState→LiftState} {F : State→State}
    (hL : ContDiff ℝ 2 L) (hF : Continuous F) (hLift : Semiconj liftProjection L F)
    (hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop))
    (hNear : ∀ p : LiftState, p.2.2∈Icc 0 highTop →
      ‖fderiv ℝ L p-fderiv ℝ (referenceRealLift k δ ν ε η μ) p‖≤δ)
    (z : CenterVector) (hz : z.2∈Icc 0 highTop) (W : SeedInterval) :
    UpperBandSourceSupply L F hIn (4*(k:ℝ)) (4*δ/(4*(k:ℝ)-1))
      (fun Q => Q=CenterChartSource.horizontal L 0 highTop z W) := by
  intro A B H D hA hHorizontal
  let S := 4*δ/(4*(k:ℝ)-1)
  have hChart := coupled_chart_angle_property k hk hδ hδ' ν ε η μ L hL F hLift 0 highTop hIn D hNear z hz W
  obtain ⟨ζ,hInv,hE,hLo,hHi,hW,hP,hR,hTail⟩ := coupled_ergodic_full_plaque_law_with_tail
    L hL F hF hLift 0 highTop hIn D hA hHorizontal z hz W (chartAngleBound 0 highTop S)
    (chartAngleBound_closed 0 highTop S) hChart
  exact ⟨ζ,CenterChartSource.horizontal L 0 highTop z W,rfl,hInv,hE,hLo,hHi,hW,hP,hR,hTail⟩

set_option maxHeartbeats 1600000 in
/-- For the concrete C² lifts with a precritical invariant upper
band, the ergodic plaque laws and center fields satisfy the
rate-transfer hypotheses. The fields in the conclusion are
realized by the derivatives of the actual lifted maps. -/
theorem concrete_precritical_negative_center_sequence_of_joint_sources
    {δ ν ε η ρ B₀ : ℝ} (hδ : 0 < δ) (hδ' : δ≤1/8)
    (P : GoodParameters ε η ρ)
    (hεB : ε*B₀ < 1) (hB₀ : ∀ z∈Icc (-2:ℝ) 2, |deriv radial z|≤B₀) :
    ∃ k₀ : ℕ, 321≤k₀ ∧ ∀ k≥k₀, ∀ μ : ℝ, μ≤0 → |μ|≤ρ →
      ∀ (Ls : ℕ→LiftState→LiftState) (Fs : ℕ→State→State)
        (hLs : ∀ i, ContDiff ℝ 2 (Ls i)) (hFs : ∀ i, Continuous (Fs i))
        (hDeck : ∀ i, LiftDeckEquivariant (Ls i))
        (hLift : ∀ i, Semiconj liftProjection (Ls i) (Fs i))
        (hIns : ∀ i, MapsTo (Fs i) (physicalWindow 0 highTop) (physicalWindow 0 highTop))
        (Qs : ∀ i, CenterChartSource (Ls i) 0 highTop → Prop)
        (hSupply : ∀ i, UpperBandSourceSupply (Ls i) (Fs i) (hIns i) (4*(k:ℝ)) (4*δ/(4*(k:ℝ)-1)) (Qs i))
        (ρs : ℕ→ℝ), (∀ i, 0≤ρs i) → (∀ i, ρs i≤δ) →
        Tendsto ρs atTop (𝓝 0) →
        (∀ i, UniformLiftJetNear (Ls i) (referenceRealLift k δ ν ε η μ) 0 highTop (ρs i)) →
        ∃ D : ∀ i, RealizedBandCenterLaw (Ls i) (Fs i) 0 highTop (hIns i),
          (∀ i, Qs i (D i).source) ∧
          ∀ᶠ i in atTop, ∃ rate : ℝ, rate < -(min (δ^2/16) (ε^2*η))/2 ∧
            ∀ᵐ x ∂((D i).law : MeasureTheory.Measure (BandState 0 highTop)),
              Tendsto (fun n => log ‖centerBlockProduct (bandDynamics (Fs i) 0 highTop (hIns i))
                (D i).field n x‖/(n:ℝ)) atTop (𝓝 rate) := by
  obtain ⟨k₀,B,hB,hBlocks⟩ := uniform_reference_coupled_blocks δ ν ε η 0 0 highTop
  refine ⟨max k₀ 321,le_max_right _ _,?_⟩
  intro k hk μ hμ hμρ Ls Fs hLs hFs hDeck hLift hIns Qs hSupply ρs hρ₀ hρδ hρ hNear
  have hk₀ : k₀≤k := (le_max_left _ _).trans hk
  have hk₁ : 321≤k := (le_max_right _ _).trans hk
  have hk₂ : 2≤k := (by norm_num : 2≤321).trans hk₁
  let Λ := 4*(k:ℝ)
  obtain ⟨hRoom,H,hUniform⟩ := hBlocks k hk₀
  have hΛ : 1 < Λ := by dsimp [Λ]; linarith only [hRoom,hB]
  let R := referenceRealLift k δ ν ε η μ
  let F₀ := reference k δ ν ε η μ
  have hR : ContDiff ℝ 2 R := referenceRealLift_contDiff k δ ν ε η μ
  have hRDeck : LiftDeckEquivariant R := fun j l => ⟨_,referenceRealLift_deck k δ ν ε η μ j l⟩
  have hF₀ : Continuous F₀ := reference_continuous k δ ν ε η μ
  have hLift₀ : Semiconj liftProjection R F₀ := referenceRealLift_semiconj k δ ν ε η μ
  have hIn₀ : MapsTo F₀ (physicalWindow 0 highTop) (physicalWindow 0 highTop) :=
    reference_precritical_band_forward P hμ hμρ
  have hρ₁ (i : ℕ) : ρs i≤1 := by linarith only [hρδ i,hδ']
  have hAll (i : ℕ) := hUniform (Ls i) (hρ₀ i) (hρ₁ i)
    (fun p hp => by rw [←reference_lift_height_first_eq k δ ν ε η μ 0]; exact (hNear i).first_error p hp)
    (fun p hp => by rw [←reference_lift_height_second_eq k δ ν ε η μ 0]; exact (hNear i).second_error p hp)
  let X := BandState 0 highTop
  letI : CompactSpace X := isCompact_iff_compactSpace.mp (show IsCompact (physicalWindow 0 highTop) from slab_compact 0 highTop)
  let Gs (i : ℕ) : C(X,X) := ⟨bandDynamics (Fs i) 0 highTop (hIns i),
    bandDynamics_cont (Fs i) (hFs i) 0 highTop (hIns i)⟩
  let G₀ : C(X,X) := ⟨bandDynamics F₀ 0 highTop hIn₀,bandDynamics_cont F₀ hF₀ 0 highTop hIn₀⟩
  have hGs : Tendsto Gs atTop (𝓝 G₀) :=
    continuousMap_tendsto_of_uniform_bound hρ hρ₀ (fun i =>
      physicalLiftMap_band_bound (Ls i) R (Fs i) F₀ (hLift i) hLift₀ 0 highTop (ρs i)
        (hNear i).map_error (hIns i) hIn₀)
  let Ms (i : ℕ) (x : X) := physicalLiftDerivative (Ls i) (hLs i) (hDeck i) x.val
  have hMs (i : ℕ) : Continuous (Ms i) :=
    (physicalLiftDerivative (Ls i) (hLs i) (hDeck i)).continuous.comp continuous_subtype_val
  let a (i : ℕ) (x : X) := derivativeBlockA (Ms i x)
  let b (i : ℕ) (x : X) := derivativeBlockB (Ms i x)
  let c (i : ℕ) (x : X) := derivativeBlockC (Ms i x)
  let d (i : ℕ) : CenterField := physicalCenterBlock (Ls i) (hLs i) (hDeck i) 0 highTop
  let d₀ : CenterField := physicalCenterBlock R hR hRDeck 0 highTop
  have hBounds (i : ℕ) (x : X) :
      8*(B+1)≤a i x ∧ ‖b i x‖≤ρs i ∧ ‖c i x‖≤B ∧ ‖d i x‖≤B := by
    obtain ⟨p,hp⟩ := liftProjection_openQuotient.surjective x.val
    have hp' : p.2.2∈Icc 0 highTop := by
      have ht := x.property
      rw [←hp] at ht
      exact ht
    simpa only [a,b,c,d,physicalCenterBlock,ContinuousMap.coe_mk,Ms,←hp,physicalLiftDerivative_on_lift] using
      (hAll i).2.2 p hp'
  have hd : Tendsto d atTop (𝓝 d₀) :=
    physicalCenterBlock_converges Ls R hLs hR hDeck hRDeck 0 highTop ρs hρ₀ hρ hNear
  obtain ⟨s,A,hs,hGraph,hA,hConv⟩ := dominated_center_fields_converge
    (fun i => (Gs i : X→X)) a b c d d₀ (fun i => (Gs i).continuous)
    (fun i => derivativeBlockA_continuous.comp (hMs i)) (fun i => derivativeBlockB_continuous.comp (hMs i))
    (fun i => derivativeBlockC_continuous.comp (hMs i)) (by linarith only [hB]) ρs hρ₀
    (fun i => by linarith only [hρδ i,hδ',hB]) (fun i x => (hBounds i x).1)
    (fun i x => (hBounds i x).2.1) (fun i x => (hBounds i x).2.2.1) (fun i x => (hBounds i x).2.2.2) hρ hd
  let S := 4*δ/(4*(k:ℝ)-1)
  have hk' : (2:ℝ)≤(k:ℝ) := by exact_mod_cast hk₂
  have hS : 0≤S := div_nonneg (by positivity) (by linarith only [hk'])
  have hSmall : S≤δ/320 := angular_cone_small hk₁ hδ.le
  let Q := chartAngleBound 0 highTop S
  let ζDefect (i : ℕ) := ((ρs i+ρs i*(2*H/(Λ^2-ρs i-B)))/Λ)/(Λ-1)
  have hJoint (i : ℕ) := hSupply i (hAll i).1 (hρ₀ i) (hAll i).2.1
  choose ζ src hSrc hHist hPresent hLowerDens hUpperDens hWrap hPast hAngle hTail using hJoint
  let Cs (i : ℕ) : ℝ≥0 := Real.toNNReal (Real.exp (ζDefect i))
  have hRoom₀ : Λ^2-B≠0 := by
    have hb := (hAll 0).1.curvature_room
    have hρ0 := hρ₀ 0
    linarith only [hb,hρ0]
  have hζDefect : Tendsto ζDefect atTop (𝓝 0) := by
    have hDen : Tendsto (fun i => Λ^2-ρs i-B) atTop (𝓝 (Λ^2-B)) := by
      simpa only [sub_zero] using ((tendsto_const_nhds (x:=Λ^2)).sub hρ).sub_const B
    have hFrac := (tendsto_const_nhds (x:=2*H)).div hDen hRoom₀
    have hh := ((hρ.add (hρ.mul hFrac)).div_const Λ).div_const (Λ-1)
    simpa only [ζDefect,zero_mul,add_zero,zero_div] using hh
  have hCs : Tendsto Cs atTop (𝓝 1) := by
    simpa only [Cs,Function.comp_def,Real.exp_zero,Real.toNNReal_one] using
      (continuous_real_toNNReal.continuousAt.tendsto.comp (Real.continuous_exp.continuousAt.tendsto.comp hζDefect))
  let p (u : UpperBandCharts) : UpperBandState := (u.1 0).1 u.2
  have hp : Continuous p := (continuous_apply 0).comp chartEvaluation_continuous
  let m (i : ℕ) : ProbabilityMeasure UpperBandState := (ζ i).map hp.measurable.aemeasurable
  have hErg (i : ℕ) : Ergodic (Gs i) ((ζ i : Measure UpperBandCharts).map p) := by
    have hE : Measurable (chartEvaluation : UpperBandCharts→ℕ→UpperBandState) := by
      apply measurable_pi_lambda
      intro n
      have hC : Continuous (fun u : UpperBandCharts => (u.1 n).1) :=
        continuous_subtype_val.comp ((continuous_apply n).comp continuous_fst)
      exact (hC.eval continuous_snd).measurable
    have he : ((ζ i : Measure UpperBandCharts).map chartEvaluation).map (fun t=>t 0)=
        (ζ i : Measure UpperBandCharts).map p := by
      rw [Measure.map_map (measurable_pi_apply 0) hE]
      rfl
    exact he ▸ hPresent i
  have hA₀ (x : UpperBandState) :
      d₀ x=centerDiagonal (physicalAngularMultiplier δ x.val) (referenceHeightMultiplier ε x.val) :=
    reference_physicalCenterBlock_diagonal k δ ν ε η μ 0 highTop x
  let r₀ := min (3/4:ℝ) (1-ε*B₀)
  have hr₀ : 0 < r₀ := lt_min (by norm_num) (sub_pos.mpr hεB)
  let r := r₀/2
  have hr : 0 < r := half_pos hr₀
  have hrθ : r≤3/4 := (half_le_self hr₀.le).trans (min_le_left _ _)
  have hrz : r≤1-ε*B₀ := (half_le_self hr₀.le).trans (min_le_right _ _)
  have hLow₀ (x : X) (v : CenterVector) : r₀*‖v‖≤‖d₀ x v‖ := by
    have hθ := (min_le_left (3/4:ℝ) (1-ε*B₀)).trans
      (reference_angular_multiplier_bounds hδ.le hδ' x.val).1
    have hz : x.val.2.2∈Icc (0:ℝ) highTop := x.property
    have hz' : x.val.2.2∈Icc (-2:ℝ) 2 := ⟨by linarith only [hz.1],hz.2.trans (by norm_num)⟩
    have hBz := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hB₀ _ hz')) P.positive_step.le
    have hz₀ : r₀≤referenceHeightMultiplier ε x.val :=
      (min_le_right _ _).trans (by unfold referenceHeightMultiplier; linarith only [hBz])
    have he := centerDiagonal_lower _ _ _ hr₀.le hθ hz₀ v
    exact (hA₀ x).symm ▸ he
  obtain ⟨M,hM,hLower,hUpper⟩ := center_field_bounds_eventually hConv (half_lt_self hr₀) hLow₀
  have hRate := coupled_center_rate_eventually_negative hδ hδ' P hμ hεB hB₀ hS hSmall hΛ
    hr hrθ hrz hIn₀ Gs hGs A d₀ hConv hA₀ ζ (fun i => (hHist i).toMeasurePreserving)
    hWrap hAngle (fun i j => hPast j i) Cs hCs hUpperDens hM hErg hLower hUpper
  let D (i : ℕ) : RealizedBandCenterLaw (Ls i) (Fs i) 0 highTop (hIns i) :=
    ⟨s i,A i,m i,hErg i,ζ i,src i,hTail i,rfl,ENNReal.ofReal (exp (-ζDefect i)),
      (ENNReal.ofReal_pos.mpr (exp_pos _)).ne',hLowerDens i,hWrap i,Λ,hΛ,hPast i,
      (hs i).1,fun p hp n v =>
      realized_center_iterates (Ls i) (hLs i) (hDeck i) (Fs i) (hLift i) 0 highTop (hIns i)
        (s i) (A i) (hA i) (hGraph i) p hp n v⟩
  exact ⟨D,hSrc,hRate⟩

set_option maxHeartbeats 1000000 in
theorem concrete_precritical_negative_center_sequence_from_seeds
    {δ ν ε η ρ B₀ : ℝ} (hδ : 0 < δ) (hδ' : δ≤1/8)
    (P : GoodParameters ε η ρ)
    (hεB : ε*B₀ < 1) (hB₀ : ∀ z∈Icc (-2:ℝ) 2, |deriv radial z|≤B₀) :
    ∃ k₀ : ℕ, ∀ k≥k₀, ∀ μ : ℝ, μ≤0 → |μ|≤ρ →
      ∀ (Ls : ℕ→LiftState→LiftState) (Fs : ℕ→State→State)
        (hLs : ∀ i, ContDiff ℝ 2 (Ls i)) (hFs : ∀ i, Continuous (Fs i))
        (hDeck : ∀ i, LiftDeckEquivariant (Ls i))
        (hLift : ∀ i, Semiconj liftProjection (Ls i) (Fs i))
        (hIns : ∀ i, MapsTo (Fs i) (physicalWindow 0 highTop) (physicalWindow 0 highTop))
        (zs : ℕ→CenterVector) (hzs : ∀ i, (zs i).2∈Icc 0 highTop) (Ws : ℕ→SeedInterval)
        (ρs : ℕ→ℝ), (∀ i, 0≤ρs i) → (∀ i, ρs i≤δ) →
        Tendsto ρs atTop (𝓝 0) →
        (∀ i, UniformLiftJetNear (Ls i) (referenceRealLift k δ ν ε η μ) 0 highTop (ρs i)) →
        ∃ D : ∀ i, RealizedBandCenterLaw (Ls i) (Fs i) 0 highTop (hIns i),
          (∀ i, (D i).source=CenterChartSource.horizontal (Ls i) 0 highTop (zs i) (Ws i)) ∧
          ∀ᶠ i in atTop, ∃ rate : ℝ, rate < -(min (δ^2/16) (ε^2*η))/2 ∧
            ∀ᵐ x ∂((D i).law : MeasureTheory.Measure (BandState 0 highTop)),
              Tendsto (fun n => log ‖centerBlockProduct (bandDynamics (Fs i) 0 highTop (hIns i))
                (D i).field n x‖/(n:ℝ)) atTop (𝓝 rate) := by
  obtain ⟨k₀,h321,h⟩ := concrete_precritical_negative_center_sequence_of_joint_sources (ν:=ν) hδ hδ' P hεB hB₀
  refine ⟨k₀,fun k hk μ hμ hμρ Ls Fs hLs hFs hDeck hLift hIns zs hzs Ws ρs hρ₀ hρδ hρ hNear => ?_⟩
  exact h k hk μ hμ hμρ Ls Fs hLs hFs hDeck hLift hIns
    (fun i Q => Q=CenterChartSource.horizontal (Ls i) 0 highTop (zs i) (Ws i))
    (fun i => horizontal_upperBand_source_supply (by omega : 2≤k) hδ.le hδ' ν ε η μ (hLs i) (hFs i)
      (hLift i) (hIns i) (fun p hp => ((hNear i).first_error p hp).trans (hρδ i)) (zs i) (hzs i) (Ws i))
    ρs hρ₀ hρδ hρ hNear

theorem concrete_precritical_negative_center_sequence
    {δ ν ε η ρ B₀ : ℝ} (hδ : 0 < δ) (hδ' : δ≤1/8)
    (P : GoodParameters ε η ρ)
    (hεB : ε*B₀ < 1) (hB₀ : ∀ z∈Icc (-2:ℝ) 2, |deriv radial z|≤B₀) :
    ∃ k₀ : ℕ, ∀ k≥k₀, ∀ μ : ℝ, μ≤0 → |μ|≤ρ →
      ∀ (Ls : ℕ→LiftState→LiftState) (Fs : ℕ→State→State)
        (hLs : ∀ i, ContDiff ℝ 2 (Ls i)) (hFs : ∀ i, Continuous (Fs i))
        (hDeck : ∀ i, LiftDeckEquivariant (Ls i))
        (hLift : ∀ i, Semiconj liftProjection (Ls i) (Fs i))
        (hIns : ∀ i, MapsTo (Fs i) (physicalWindow 0 highTop) (physicalWindow 0 highTop))
        (ρs : ℕ→ℝ), (∀ i, 0≤ρs i) → (∀ i, ρs i≤δ) →
        Tendsto ρs atTop (𝓝 0) →
        (∀ i, UniformLiftJetNear (Ls i) (referenceRealLift k δ ν ε η μ) 0 highTop (ρs i)) →
        ∃ D : ∀ i, RealizedBandCenterLaw (Ls i) (Fs i) 0 highTop (hIns i),
          ∀ᶠ i in atTop, ∃ rate : ℝ, rate < -(min (δ^2/16) (ε^2*η))/2 ∧
            ∀ᵐ x ∂((D i).law : MeasureTheory.Measure (BandState 0 highTop)),
              Tendsto (fun n => log ‖centerBlockProduct (bandDynamics (Fs i) 0 highTop (hIns i))
                (D i).field n x‖/(n:ℝ)) atTop (𝓝 rate) := by
  obtain ⟨k₀,h⟩ := concrete_precritical_negative_center_sequence_from_seeds (ν:=ν) hδ hδ' P hεB hB₀
  refine ⟨k₀,fun k hk μ hμ hμρ Ls Fs hLs hFs hDeck hLift hIns ρs hρ₀ hρδ hρ hNear => ?_⟩
  obtain ⟨D,_,hRate⟩ := h k hk μ hμ hμρ Ls Fs hLs hFs hDeck hLift hIns
    (fun _ => (0,0)) (fun _ => by norm_num) (fun _ => .unit) ρs hρ₀ hρδ hρ hNear
  exact ⟨D,hRate⟩

#print axioms horizontal_upperBand_source_supply
#print axioms concrete_precritical_negative_center_sequence_of_joint_sources
#print axioms concrete_precritical_negative_center_sequence_from_seeds
#print axioms concrete_precritical_negative_center_sequence

end
end BasinCrisis
