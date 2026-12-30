import NT.DynamicalSystems.BasinCrisis.ReferenceCenterNorm
import NT.DynamicalSystems.BasinCrisis.PlaqueComponentPrinciple

namespace BasinCrisis

open Real Set Function Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal BoundedContinuousFunction ProbabilityTheory BasinCrisis

noncomputable section

/-- The finite reference center cost on the physical state. The
height observable is clipped outside the trapping band, where
this extension only serves to keep the test bounded. -/
def referenceBlockCost (F : State→State) (δ ε : ℝ) (n : ℕ) (p : State) : ℝ :=
  max (birkhoffAverage ℝ F (referenceAngularLog δ) n p)
    (birkhoffAverage ℝ F (clippedHeightLog ε) n p)

theorem referenceBlockCost_continuous {F : State→State} (hF : Continuous F)
    {δ ε B : ℝ} (hδ : 0≤δ) (hδ' : δ≤1/8) (hε : 0≤ε) (hεB : ε*B<1)
    (hB : ∀ z∈Icc (-2:ℝ) 2, |deriv radial z|≤B) (n : ℕ) :
    Continuous (referenceBlockCost F δ ε n) := by
  have hc {f : State→ℝ} (hf : Continuous f) : Continuous (birkhoffAverage ℝ F f n) := by
    unfold birkhoffAverage birkhoffSum
    exact continuous_const.smul (continuous_finset_sum _ (fun i _ => hf.comp (hF.iterate i)))
  exact (hc (physical_angular_log_continuous hδ hδ')).max (hc (clippedHeightLog_continuous_bounded hε hεB hB).1)

theorem referenceBlockCost_uniformly_bounded (F : State→State)
    {δ ε B : ℝ} (hδ : 0≤δ) (hδ' : δ≤1/8) (hε : 0≤ε) (hεB : ε*B<1)
    (hB : ∀ z∈Icc (-2:ℝ) 2, |deriv radial z|≤B) :
    ∃ M : ℝ, 0≤M ∧ ∀ n p, |referenceBlockCost F δ ε n p|≤M := by
  obtain ⟨A,hA⟩ := referenceAngularLog_bounded hδ hδ'
  obtain ⟨_,B,hB'⟩ := clippedHeightLog_continuous_bounded hε hεB hB
  let M := max A B
  have hM : 0≤M := (abs_nonneg _).trans ((hA (0,0,0)).trans (le_max_left _ _))
  refine ⟨M,hM,fun n p => ?_⟩
  have h1 := abs_le.mp ((abs_birkhoffAverage_le F hA p n).trans (le_max_left A B))
  have h2 := abs_le.mp ((abs_birkhoffAverage_le F hB' p n).trans (le_max_right A B))
  exact abs_le.mpr ⟨h1.1.trans (le_max_left _ _),max_le h1.2 h2.2⟩

/-- On any ergodic reference law with uniform horizontal length
on the tilted plaques, the finite reference center costs
converge to a rate bounded above by the same negative constant. -/
theorem reference_cost_ae_converges_of_means {k : ℕ} {δ ν ε η μ B : ℝ}
    (hδ : 0 < δ) (hδ' : δ≤1/8) (hε : 0≤ε) (hεB : ε*B<1)
    (hB : ∀ z∈Icc (-2:ℝ) 2, |deriv radial z|≤B)
    (m : ProbabilityMeasure State) (hErg : Ergodic (reference k δ ν ε η μ) (m : Measure State))
    (hUpper : ∀ᵐ p ∂(m : Measure State), p∈upperBand)
    (hAng : (∫ p, referenceAngularLog δ p ∂(m : Measure State))≤-δ^2/16)
    (hHei : (∫ p, log (referenceHeightMultiplier ε p) ∂(m : Measure State))≤-(ε^2*η)) :
    ∀ᵐ p ∂(m : Measure State),
      let g := fun n => referenceBlockCost (reference k δ ν ε η μ) δ ε n p
      Tendsto g atTop (𝓝 (limsup g atTop)) ∧ limsup g atTop≤-(min (δ^2/16) (ε^2*η)) := by
  obtain ⟨A,hA⟩ := referenceAngularLog_bounded hδ.le hδ'
  obtain ⟨hC,Mz,hMz⟩ := clippedHeightLog_continuous_bounded hε hεB hB
  have h1 := ergodic_bounded_plaque_average hErg (physical_angular_log_continuous hδ.le hδ').measurable hA
  have h2 := ergodic_bounded_plaque_average hErg hC.measurable hMz
  have he : (∫ p, clippedHeightLog ε p ∂(m : Measure State)) =
      ∫ p, log (referenceHeightMultiplier ε p) ∂(m : Measure State) :=
    integral_congr_ae (hUpper.mono fun {p} hp => by rw [clippedHeightLog,upperClamp_eq_self hp]; rfl)
  have hAng' : (∫ p, referenceAngularLog δ p ∂(m : Measure State)) ≤ -(min (δ^2/16) (ε^2*η)) :=
    hAng.trans (by simpa only [neg_div] using (neg_le_neg (min_le_left (δ^2/16) (ε^2*η))))
  have hHei' : (∫ p, clippedHeightLog ε p ∂(m : Measure State)) ≤ -(min (δ^2/16) (ε^2*η)) :=
    he ▸ hHei.trans (neg_le_neg (min_le_right _ _))
  filter_upwards [h1,h2] with p hp hq
  have H := hp.max hq
  change Tendsto (fun n => referenceBlockCost (reference k δ ν ε η μ) δ ε n p) atTop _ at H
  exact ⟨H.limsup_eq.symm ▸ H,H.limsup_eq.symm ▸ max_le hAng' hHei'⟩

private theorem reference_cost_good_measurable {F : State→State} (hF : Continuous F)
    {δ ε B c : ℝ} (hδ : 0≤δ) (hδ' : δ≤1/8) (hε : 0≤ε) (hεB : ε*B<1)
    (hB : ∀ z∈Icc (-2:ℝ) 2, |deriv radial z|≤B) :
    MeasurableSet {p : State | let g := fun n : ℕ => referenceBlockCost F δ ε n p
      Tendsto g atTop (𝓝 (limsup g atTop)) ∧ limsup g atTop≤c} := by
  let u (n : ℕ) := referenceBlockCost F δ ε n
  let v (p : State) := limsup (fun n => u n p) atTop
  have hU (n : ℕ) : Measurable (u n) := (referenceBlockCost_continuous hF hδ hδ' hε hεB hB n).measurable
  have hV : Measurable v := Measurable.limsup hU
  change MeasurableSet ({p | Tendsto (fun n => u n p) atTop (𝓝 (v p))} ∩ {p | v p≤c})
  have he : {p | Tendsto (fun n => u n p) atTop (𝓝 (v p))} =
      {p | Tendsto (fun n => dist (u n p) (v p)) atTop (𝓝 (0:ℝ))} := by
    ext p
    exact tendsto_iff_dist_tendsto_zero
  rw [he]
  exact (measurableSet_tendsto (𝓝 (0:ℝ)) (fun n => (hU n).dist hV)).inter
    (measurableSet_le hV measurable_const)

private theorem stateAtChart_ergodic {F : State→State} (hF : Continuous F) (lo hi : ℝ)
    (hIn : MapsTo F (physicalWindow lo hi) (physicalWindow lo hi))
    (ζ : ProbabilityMeasure (HistoryCharts (BandState lo hi)×PlaqueInterval))
    (h : Ergodic (bandDynamics F lo hi hIn)
      (((ζ : Measure (HistoryCharts (BandState lo hi)×PlaqueInterval)).map chartEvaluation).map (fun p => p 0))) :
    Ergodic F ((ζ : Measure (HistoryCharts (BandState lo hi)×PlaqueInterval)).map (stateAtChart lo hi)) := by
  let J := HistoryCharts (BandState lo hi)×PlaqueInterval
  let e : J→ℕ→BandState lo hi := chartEvaluation
  let q : (ℕ→BandState lo hi)→BandState lo hi := fun p => p 0
  have hM : MeasurePreserving (Subtype.val : BandState lo hi→State)
      (((ζ : Measure J).map e).map q) ((ζ : Measure J).map (stateAtChart lo hi)) := by
    refine ⟨measurable_subtype_coe,?_⟩
    have hq : Measurable q := measurable_pi_apply 0
    have he : Measurable e := by
      apply measurable_pi_lambda
      intro i
      have hc : Continuous (fun p : J => (p.1 i).1) :=
        continuous_subtype_val.comp ((continuous_apply i).comp continuous_fst)
      exact (hc.eval continuous_snd).measurable
    rw [Measure.map_map measurable_subtype_coe hq,Measure.map_map (measurable_subtype_coe.comp hq) he]
    rfl
  exact hM.ergodic_of_ergodic_semiconj h hF.measurable (fun _ => rfl)

local instance : Nonempty PlaqueInterval := ⟨unitize 0⟩

local instance {X : Type*} [MetricSpace X] [Nonempty X] : Nonempty (HistoryCharts X) :=
  ⟨fun _ => ⟨ContinuousMap.const _ (Classical.choice inferInstance),
    LipschitzWith.of_dist_le_mul fun _ _ => by simp⟩⟩

set_option maxHeartbeats 1000000 in
/-- Any invariant joint limiting reference law, even if it is
not ergodic, has eventual negative finite-time center expectation.
The rate is uniform over its ergodic components. -/
theorem reference_limit_law_negative_block
    {k : ℕ} {δ ν ε η μ ρ B S Λ : ℝ} (hδ : 0 < δ) (hδ' : δ≤1/8)
    (P : GoodParameters ε η ρ) (hμ : μ≤0)
    (hεB : ε*B<1) (hB : ∀ z∈Icc (-2:ℝ) 2, |deriv radial z|≤B)
    (hS : 0≤S) (hSmall : S≤δ/320) (hΛ : 1 < Λ)
    (hIn : MapsTo (reference k δ ν ε η μ) (physicalWindow 0 highTop) (physicalWindow 0 highTop))
    (Ξ : ProbabilityMeasure (HistoryCharts (BandState 0 highTop)×PlaqueInterval))
    (hInv : let m := (Ξ : Measure (HistoryCharts (BandState 0 highTop)×PlaqueInterval)).map chartEvaluation
      MeasurePreserving (appendPresent (bandDynamics (reference k δ ν ε η μ) 0 highTop hIn)) m m)
    (hWrap : (Ξ : Measure (HistoryCharts (BandState 0 highTop)×PlaqueInterval))
      ((Prod.fst ⁻¹' chartWrapSet (bandHorizontal 0 highTop))ᶜ)=0)
    (hAng : (Ξ : Measure (HistoryCharts (BandState 0 highTop)×PlaqueInterval))
      ((Prod.fst ⁻¹' chartAngleBound 0 highTop S)ᶜ)=0)
    (hGood : ∀ i, (Ξ : Measure (HistoryCharts (BandState 0 highTop)×PlaqueInterval))
      ((Prod.fst ⁻¹' chartGoodAt (bandDynamics (reference k δ ν ε η μ) 0 highTop hIn) Λ i)ᶜ)=0)
    (hProd : (Ξ : Measure (HistoryCharts (BandState 0 highTop)×PlaqueInterval)) =
      plaqueProduct (unitPlaqueLength : Measure PlaqueInterval) (Ξ : Measure (HistoryCharts (BandState 0 highTop)×PlaqueInterval))) :
    let F := reference k δ ν ε η μ
    let m := (Ξ : Measure (HistoryCharts (BandState 0 highTop)×PlaqueInterval)).map (stateAtChart 0 highTop)
    ∀ᶠ N in atTop, (∫ p, referenceBlockCost F δ ε N p ∂m) < -(min (δ^2/16) (ε^2*η))/2 := by
  let F := reference k δ ν ε η μ
  have hF : Continuous F := reference_continuous k δ ν ε η μ
  letI : CompactSpace (BandState 0 highTop) :=
    isCompact_iff_compactSpace.mp (show IsCompact (physicalWindow 0 highTop) from slab_compact 0 highTop)
  letI : Nonempty (BandState 0 highTop) := ⟨⟨(0,0,0),by norm_num [physicalWindow]⟩⟩
  let G := bandDynamics F 0 highTop hIn
  have hG := bandDynamics_cont F hF 0 highTop hIn
  let J := HistoryCharts (BandState 0 highTop)×PlaqueInterval
  let ξ : Measure J := Ξ
  let x := stateAtChart 0 highTop
  have hx := stateAtChart_continuous 0 highTop
  let a (n : ℕ) := referenceBlockCost F δ ε n
  let Good : Set State := {p | Tendsto (fun n => a n p) atTop (𝓝 (limsup (fun n => a n p) atTop)) ∧
      limsup (fun n => a n p) atTop≤-(min (δ^2/16) (ε^2*η))}
  have hGoodM : MeasurableSet Good :=
    reference_cost_good_measurable hF hδ.le hδ' P.positive_step.le hεB hB
  have hGoodZero : ξ (x ⁻¹' Good)ᶜ=0 := by
    have hL : (1:ℝ≥0∞) • plaqueProduct (unitPlaqueLength : Measure PlaqueInterval) ξ≤ξ := by
      simpa only [one_smul] using hProd.ge
    have hU : ξ≤(1:ℝ≥0∞) • plaqueProduct (unitPlaqueLength : Measure PlaqueInterval) ξ := by
      simpa only [one_smul] using hProd.le
    refine ae_of_full_chart_components G hG (bandHorizontal 0 highTop) hΛ Ξ hInv hWrap hGood
      (chartAngleBound 0 highTop S) hAng 1 1 hL hU (x ⁻¹' Good) (hGoodM.preimage hx.measurable) ?_
    intro ζ z hErg hL hU hW hA
    let m : ProbabilityMeasure State := ζ.map (f:=x) hx.measurable.aemeasurable
    have hUnif : (ζ : Measure J)=plaqueProduct (unitPlaqueLength : Measure PlaqueInterval) (ζ : Measure J) :=
      le_antisymm (by simpa only [one_smul] using hU) (by simpa only [one_smul] using hL)
    obtain ⟨hHor,hTheta⟩ := uniform_chart_law_angular_stats 0 highTop hδ hδ' hS hSmall ζ hUnif hW hA
    have hErgM : Ergodic F (m : Measure State) := stateAtChart_ergodic hF 0 highTop hIn ζ hErg
    have hUpper : ∀ᵐ p ∂(m : Measure State), p∈upperBand := by
      apply (ae_map_iff hx.measurable.aemeasurable (slab_compact 0 highTop).isClosed.measurableSet).2
      exact ae_of_all _ fun t => ((t.1 0).1 t.2).property
    have hd := (reference_height_log_mean P hμ hεB hB (m : Measure State) hUpper hErgM.toMeasurePreserving hHor).2
    have hP : ∀ᵐ p ∂(m : Measure State), p∈Good :=
      reference_cost_ae_converges_of_means hδ hδ' P.positive_step.le hεB hB m hErgM hUpper hTheta hd
    exact ae_iff.mp ((ae_map_iff hx.measurable.aemeasurable hGoodM).1 hP)
  have hAll : ∀ᵐ u ∂ξ, x u∈Good := ae_iff.mpr hGoodZero
  let m : ProbabilityMeasure State := Ξ.map (f:=x) hx.measurable.aemeasurable
  have hAllM : ∀ᵐ p ∂(m : Measure State), p∈Good := (ae_map_iff hx.measurable.aemeasurable hGoodM).2 hAll
  obtain ⟨M,hM,hMA⟩ := referenceBlockCost_uniformly_bounded F hδ.le hδ' P.positive_step.le hεB hB
  let ell (p : State) := limsup (fun n => a n p) atTop
  have hEll : Measurable ell := Measurable.limsup (fun n =>
    (referenceBlockCost_continuous hF hδ.le hδ' P.positive_step.le hεB hB n).measurable)
  have hEllB : ∀ᵐ p ∂(m : Measure State), ‖ell p‖≤M := hAllM.mono (fun {p} hp => by
    change Tendsto (fun n => a n p) atTop (𝓝 (ell p)) ∧ ell p≤_ at hp
    exact le_of_tendsto hp.1.norm (Eventually.of_forall fun n => by simpa only [Real.norm_eq_abs] using hMA n p))
  have hEllI : Integrable ell (m : Measure State) := Integrable.of_bound hEll.aestronglyMeasurable M hEllB
  have hConv := tendsto_integral_of_dominated_convergence (μ:=(m : Measure State)) (fun _ => M)
    (fun n => (referenceBlockCost_continuous hF hδ.le hδ' P.positive_step.le hεB hB n).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall fun p => by simpa only [Real.norm_eq_abs] using hMA n p)
    (hAllM.mono fun {p} hp => hp.1)
  have hAvg := integral_mono_ae hEllI (integrable_const (-(min (δ^2/16) (ε^2*η))))
    (hAllM.mono fun {p} hp => hp.2)
  rw [integral_const,probReal_univ,one_smul] at hAvg
  have hNeg : 0 < min (δ^2/16) (ε^2*η) :=
    lt_min (by positivity) (by have := P.positive_step; have := P.positive_forcing; positivity)
  exact hConv.eventually (gt_mem_nhds (hAvg.trans_lt (by linarith only [hNeg])))

#print axioms referenceBlockCost_continuous
#print axioms reference_cost_ae_converges_of_means
#print axioms reference_limit_law_negative_block

end

end BasinCrisis
