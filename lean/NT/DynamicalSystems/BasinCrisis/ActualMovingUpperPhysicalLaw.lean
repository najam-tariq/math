import NT.DynamicalSystems.BasinCrisis.MovingUpperPhysicalLaw
import NT.DynamicalSystems.BasinCrisis.ActualMovingBasinBoundary

namespace BasinCrisis
namespace CoupledNewtonData
namespace NewtonLimitState.AnalyticRead

open Set Function Filter MeasureTheory Real
open scoped Topology
noncomputable section

variable {s α D : ℝ} {x : NewtonLimitState s}

/-- Under one fixed tolerance, each admissible precritical
member has an ergodic law and full relative upper basin in the
original physical coordinates and volume. -/
theorem actual_moving_upper_physical_law_uniform
    {δ ν ε η ρ B₀ : ℝ} (P₀ : GoodParameters ε η ρ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/8) (hν : δ/(8*π) ≤ ν) (hν' : ν < δ/(4*π))
    (hεB : ε*B₀ < 1) (hB₀ : ∀ z∈Icc (-2:ℝ) 2, |deriv radial z|≤B₀) :
    ∃ k₀ : ℕ, ∀ k≥k₀, ∃ r>0,
      ∀ {s α D : ℝ} {x : NewtonLimitState s},
      ∀ (Y : x.AnalyticRead) (hs : 0 < s) (hd : D < 1) (hReal : x.Real)
        (hRoom : dist x (newtonActiveSeed s α) ≤ D) (hSmall : newtonAxisJetFactor 3 s*D ≤ 1/2)
        (L : PhysicalSheetInput→LiftState) (_hLC : ContDiff ℝ 3 L) (g : PhysicalSheetCenter→ℝ)
        (hg : ContDiff ℝ 3 g) (hgDeck : ∀ z, g (z+physicalSheetPhaseDeck)=g z),
        (∀ p, L (p+(0,1))=L p+((((4*(k:ℤ)+1):ℤ):ℝ),0,0)) →
        (∀ p, L (p+(physicalSheetPhaseDeck,0))=L p+(0,1,0)) →
      ∀ (l : ℝ→ℝ), Periodic l 1 → ContDiff ℝ 2 l →
      ∀ e : ℝ, 0≤e → 8*π*e≤r →
        (∀ t, ‖l t‖≤e) → (∀ t, ‖deriv l t‖≤e) → (∀ t, ‖deriv (deriv l) t‖≤e) →
      ∀ μ : ℝ,
        let f := Y.frozenNormalizedLift hs hd hRoom L g μ
        let G := quotientPhysicalLift (barrierFixedMap (μ,Y.criticalAngleParameter) (physicalSheetMap L))
        let P := Y.physicalQuotientNormalization hs hd hReal hRoom hSmall hg hgDeck μ
        (∀ p : LiftState, p.2.2∈Icc (-1) (highTop+1) →
          ∀ j : ℕ, j≤2 → ‖iteratedFDeriv ℝ j (f-referenceRealLift k δ ν ε η 0) p‖≤r) →
        (∀ x θ w, w∈Icc 0 highTop →
          shiftedFeedbackHeight f (movingBarrierGraph l) x θ w∈Ioo 0 highTop) →
        ∃ m : ProbabilityMeasure State, Ergodic G (m : Measure State) ∧
          IsCompact (m : Measure State).support ∧ (m : Measure State).support⊆P '' movingUpperOpen l ∧
          (∃ p : State, p.1=0 ∧ P p∈(m : Measure State).support) ∧
          ∀ᵐ p ∂((volume : Measure State).restrict (P '' movingUpperBand l)),
            p∈forwardBasin G m ∧ forwardClusterSet G p=(m : Measure State).support := by
  obtain ⟨k₀,hk₀⟩ := fixed_reference_moving_upper_physical_law P₀ hδ hδ' hν hν' hεB hB₀
  refine ⟨k₀,fun k hk => ?_⟩
  obtain ⟨r,hr,hLaw⟩ := hk₀ k hk
  refine ⟨r,hr,fun {s α D x} Y hs hd hReal hRoom hSmall L hLC g hg hgDeck hX hΘ l hl hls
    e he heR h0 h1 h2 μ => ?_⟩
  dsimp only
  intro hNear hTrap
  let f := Y.frozenNormalizedLift hs hd hRoom L g μ
  let G := quotientPhysicalLift (barrierFixedMap (μ,Y.criticalAngleParameter) (physicalSheetMap L))
  let P := Y.physicalQuotientNormalization hs hd hReal hRoom hSmall hg hgDeck μ
  have hfc : ContDiff ℝ 2 f :=
    (Y.frozenNormalizedLift_contDiff hs hd hReal hRoom hSmall hLC hg μ).of_le (by norm_num)
  have hD := Y.frozenNormalizedLift_exact_deck hs hd hRoom L g (4*(k:ℤ)+1) μ hgDeck hX
    (physicalSheetMap_phase_unit_of_lift hΘ)
  obtain ⟨m,hE,hComp,hSupp,⟨q,hq,hq0⟩,hAE⟩ := hLaw f hfc hD l hl hls e he heR h0 h1 h2 hNear hTrap
  have hP := Y.physicalQuotientNormalization_semiconj hs hd hReal hRoom hSmall hg hgDeck μ
    L (4*(k:ℤ)+1) hX hΘ
  have hGC : Continuous G := by
    have hh : G = P ∘ quotientPhysicalLift f ∘ P.symm := by
      funext p
      change G p=P (quotientPhysicalLift f (P.symm p))
      exact (congrArg G (P.apply_symm_apply p).symm).trans (hP (P.symm p)).symm
    rw [hh]
    exact P.continuous.comp ((quotientPhysicalLift_continuous hfc.continuous hD).comp P.symm.continuous)
  obtain ⟨hAc,hBc,hDA,hDB,hInv,hInv'⟩ := Y.actual_physical_coordinate_maps hs hd hReal hRoom hSmall hg hgDeck μ
  have hQ : Measure.QuasiMeasurePreserving P.symm (volume : Measure State) volume :=
    quotientPhysicalLift_inverse_quasiMeasurePreserving hDA hDB
      (hAc.differentiable (by norm_num)) hBc.continuous hInv hInv'
  obtain ⟨hE',hSupp',hAE'⟩ := physical_supported_basin_change_coordinates P hP hGC hQ hE
    (movingUpperBand_compact hl hls).isClosed.measurableSet hAE
  exact ⟨m.map P.continuous.measurable.aemeasurable,hE',hSupp' ▸ hComp.image P.continuous,
    hSupp' ▸ image_mono hSupp,⟨q,hq0,hSupp' ▸ mem_image_of_mem P hq⟩,hAE'⟩

/-- Under one fixed tolerance, each admissible precritical
member has an ergodic law and full relative upper basin in the
original physical coordinates and volume. -/
theorem actual_moving_upper_physical_law
    {δ ν ε η ρ B₀ : ℝ} (P₀ : GoodParameters ε η ρ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/8) (hν : δ/(8*π) ≤ ν) (hν' : ν < δ/(4*π))
    (hεB : ε*B₀ < 1) (hB₀ : ∀ z∈Icc (-2:ℝ) 2, |deriv radial z|≤B₀) :
    ∃ k₀ : ℕ, ∀ k≥k₀, ∃ r>0,
      ∀ (Y : x.AnalyticRead) (hs : 0 < s) (hd : D < 1) (hReal : x.Real)
        (hRoom : dist x (newtonActiveSeed s α) ≤ D) (hSmall : newtonAxisJetFactor 3 s*D ≤ 1/2)
        (L : PhysicalSheetInput→LiftState) (_hLC : ContDiff ℝ 3 L) (g : PhysicalSheetCenter→ℝ)
        (hg : ContDiff ℝ 3 g) (hgDeck : ∀ z, g (z+physicalSheetPhaseDeck)=g z),
        (∀ p, L (p+(0,1))=L p+((((4*(k:ℤ)+1):ℤ):ℝ),0,0)) →
        (∀ p, L (p+(physicalSheetPhaseDeck,0))=L p+(0,1,0)) →
      ∀ (l : ℝ→ℝ), Periodic l 1 → ContDiff ℝ 2 l →
      ∀ e : ℝ, 0≤e → 8*π*e≤r →
        (∀ t, ‖l t‖≤e) → (∀ t, ‖deriv l t‖≤e) → (∀ t, ‖deriv (deriv l) t‖≤e) →
      ∀ μ : ℝ,
        let f := Y.frozenNormalizedLift hs hd hRoom L g μ
        let G := quotientPhysicalLift (barrierFixedMap (μ,Y.criticalAngleParameter) (physicalSheetMap L))
        let P := Y.physicalQuotientNormalization hs hd hReal hRoom hSmall hg hgDeck μ
        (∀ p : LiftState, p.2.2∈Icc (-1) (highTop+1) →
          ∀ j : ℕ, j≤2 → ‖iteratedFDeriv ℝ j (f-referenceRealLift k δ ν ε η 0) p‖≤r) →
        (∀ x θ w, w∈Icc 0 highTop →
          shiftedFeedbackHeight f (movingBarrierGraph l) x θ w∈Ioo 0 highTop) →
        ∃ m : ProbabilityMeasure State, Ergodic G (m : Measure State) ∧
          IsCompact (m : Measure State).support ∧ (m : Measure State).support⊆P '' movingUpperOpen l ∧
          (∃ p : State, p.1=0 ∧ P p∈(m : Measure State).support) ∧
          ∀ᵐ p ∂((volume : Measure State).restrict (P '' movingUpperBand l)),
            p∈forwardBasin G m ∧ forwardClusterSet G p=(m : Measure State).support := by
  obtain ⟨k₀,hLaw⟩ := actual_moving_upper_physical_law_uniform P₀ hδ hδ' hν hν' hεB hB₀
  refine ⟨k₀,fun k hk => ?_⟩
  obtain ⟨r,hr,h⟩ := hLaw k hk
  exact ⟨r,hr,h⟩

#print axioms actual_moving_upper_physical_law
#print axioms actual_moving_upper_physical_law_uniform

end
end NewtonLimitState.AnalyticRead
end CoupledNewtonData
end BasinCrisis
