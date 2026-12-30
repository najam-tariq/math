import NT.DynamicalSystems.BasinCrisis.CoupledBlockTransfer
import NT.DynamicalSystems.BasinCrisis.CenterSubadditiveRate

namespace BasinCrisis

open Real Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal BasinCrisis

noncomputable section

set_option maxHeartbeats 1600000 in
/-- For any admissible sequence of ergodic plaque laws and
continuous center fields converging to reference, the actual
center product has a strictly negative rate eventually. -/
theorem coupled_center_rate_eventually_negative
    {k : ℕ} {δ ν ε η μ ρ B S Λ r : ℝ}
    (hδ : 0 < δ) (hδ' : δ≤1/8) (P : GoodParameters ε η ρ) (hμ : μ≤0)
    (hεB : ε*B<1) (hB : ∀ z∈Icc (-2:ℝ) 2, |deriv radial z|≤B)
    (hS : 0≤S) (hSmall : S≤δ/320) (hΛ : 1 < Λ)
    (hr : 0 < r) (hrθ : r≤3/4) (hrz : r≤1-ε*B)
    (hIn : MapsTo (reference k δ ν ε η μ) (physicalWindow 0 highTop) (physicalWindow 0 highTop))
    (Fs : ℕ→C(UpperBandState,UpperBandState))
    (hF : Tendsto Fs atTop (𝓝 ⟨bandDynamics (reference k δ ν ε η μ) 0 highTop hIn,
      bandDynamics_cont _ (reference_continuous k δ ν ε η μ) 0 highTop hIn⟩))
    (As : ℕ→CenterField) (A₀ : CenterField) (hA : Tendsto As atTop (𝓝 A₀))
    (hA₀ : ∀ x, A₀ x=centerDiagonal (physicalAngularMultiplier δ x.val) (referenceHeightMultiplier ε x.val))
    (ζs : ℕ→ProbabilityMeasure UpperBandCharts)
    (hInv : ∀ j, let m := (ζs j : Measure UpperBandCharts).map chartEvaluation
      MeasurePreserving (appendPresent (Fs j)) m m)
    (hWrap : ∀ j, (ζs j : Measure UpperBandCharts) ((Prod.fst ⁻¹' chartWrapSet (bandHorizontal 0 highTop))ᶜ)=0)
    (hAng : ∀ j, (ζs j : Measure UpperBandCharts) ((Prod.fst ⁻¹' chartAngleBound 0 highTop S)ᶜ)=0)
    (hGood : ∀ i j, (ζs j : Measure UpperBandCharts) ((Prod.fst ⁻¹' chartGoodAt (Fs j) Λ i)ᶜ)=0)
    (Cs : ℕ→ℝ≥0) (hCs : Tendsto Cs atTop (𝓝 1))
    (hDens : ∀ j, (ζs j : Measure UpperBandCharts) ≤ (Cs j : ℝ≥0∞) •
      plaqueProduct (unitPlaqueLength : Measure PlaqueInterval) (ζs j : Measure UpperBandCharts))
    {M : ℝ} (hM : 1≤M)
    (hErg : ∀ j, Ergodic (Fs j) ((ζs j : Measure UpperBandCharts).map
      (fun u : UpperBandCharts => (u.1 0).1 u.2)))
    (hLower : ∀ᶠ j in atTop, ∀ x v, r*‖v‖≤‖As j x v‖)
    (hUpper : ∀ᶠ j in atTop, ∀ x, ‖As j x‖≤M) :
    ∀ᶠ j in atTop, ∃ rate : ℝ, rate < -(min (δ^2/16) (ε^2*η))/2 ∧
      ∀ᵐ x ∂(ζs j : Measure UpperBandCharts).map (fun u : UpperBandCharts => (u.1 0).1 u.2),
        Tendsto (fun n => log ‖centerBlockProduct (Fs j) (As j) n x‖/(n:ℝ)) atTop (𝓝 rate) := by
  letI : CompactSpace (BandState 0 highTop) :=
    isCompact_iff_compactSpace.mp (show IsCompact (physicalWindow 0 highTop) from slab_compact 0 highTop)
  let x (u : UpperBandCharts) := (u.1 0).1 u.2
  have hx : Continuous x := (continuous_apply 0).comp chartEvaluation_continuous
  let cost (j n : ℕ) :=
    ∫ u, centerBlockLog r (Fs j) (As j) n (x u) ∂(ζs j : Measure UpperBandCharts)
  let target := -(min (δ^2/16) (ε^2*η))/2
  have hBlock : ∀ᶠ j in atTop, ∃ n : ℕ, 0 < n ∧ cost j n < target := by
    by_contra hb
    have bad : ∃ᶠ j in atTop, ∀ n : ℕ, 0 < n → ¬cost j n < target :=
      (not_eventually.mp hb).mono (fun _ h n hn hlt => h ⟨n,hn,hlt⟩)
    obtain ⟨ψ,hψ,hBad⟩ := extraction_of_frequently_atTop bad
    have hψ' := hψ.tendsto_atTop
    obtain ⟨n,hn,φ,hφ,hNeg⟩ := coupled_center_negative_block_subsequence
      hδ hδ' P hμ hεB hB hS hSmall hΛ hr hrθ hrz hIn (Fs ∘ ψ) (hF.comp hψ')
      (As ∘ ψ) A₀ (hA.comp hψ') hA₀ (ζs ∘ ψ) (fun j => hInv (ψ j)) (fun j => hWrap (ψ j))
      (fun j => hAng (ψ j)) (fun i j => hGood i (ψ j)) (Cs ∘ ψ) (hCs.comp hψ')
      (fun j => hDens (ψ j))
    obtain ⟨j,hj⟩ := hNeg.exists
    exact hBad (φ j) n hn hj
  filter_upwards [hBlock,hLower,hUpper] with j hj hl hu
  obtain ⟨n,hn,hn'⟩ := hj
  let m : ProbabilityMeasure UpperBandState := (ζs j).map hx.measurable.aemeasurable
  have hr₁ : r≤1 := hrθ.trans (by norm_num)
  obtain ⟨rate,hRate,hT⟩ := center_rate_le_block_integral (Fs j) (As j) m (hErg j)
    hr hr₁ hM hl hu n hn
  have hc := centerBlockLog_continuous_in_point (Fs j) (As j) hr n
  change rate≤(∫ p, centerBlockLog r (Fs j) (As j) n p ∂((ζs j : Measure UpperBandCharts).map x)) at hRate
  rw [integral_map hx.measurable.aemeasurable hc.aestronglyMeasurable] at hRate
  exact ⟨rate,hRate.trans_lt hn',hT⟩

#print axioms coupled_center_rate_eventually_negative

end
end BasinCrisis
