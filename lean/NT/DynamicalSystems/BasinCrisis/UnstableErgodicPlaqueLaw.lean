import NT.DynamicalSystems.BasinCrisis.UnstableInvariantPlaqueLaw
import NT.DynamicalSystems.BasinCrisis.AngularChartCarry

namespace BasinCrisis

open Set Filter Function MeasureTheory
open scoped Topology ENNReal NNReal BoundedContinuousFunction BasinCrisis

noncomputable section

theorem clipHistoryCharts_carries_angle (lo hi s : ℝ) (n : ℕ) :
    MapsTo (clipHistoryCharts n) (chartAngleBound lo hi s) (chartAngleBound lo hi s) := by
  intro Γ hΓ
  simpa only [chartAngleBound,mem_setOf_eq,clipHistoryCharts,Nat.min_zero] using hΓ

/-- Ergodic conditioning retains every forward-arc tail of the original
unstable graph, on the same complete joint chart law. -/
theorem unstable_ergodic_component_with_arc_tails
    {L : LiftState→LiftState} {F : State→State} (hF : Continuous F)
    (lo hi : ℝ) (hIn : MapsTo F (physicalWindow lo hi) (physicalWindow lo hi))
    {p : LiftState} (hp : p.2.2∈Icc lo hi) {r ρ : ℝ} (g : LocalLiftGraphSpace p r ρ)
    {Λ : ℝ} (hΛ : 1<Λ) (Ξ : ProbabilityMeasure (HistoryCharts (BandState lo hi)×PlaqueInterval))
    (hInv : let ν := (Ξ : Measure (HistoryCharts (BandState lo hi)×PlaqueInterval)).map chartEvaluation
      MeasurePreserving (appendPresent (bandDynamics F lo hi hIn)) ν ν)
    (hW : (Ξ : Measure (HistoryCharts (BandState lo hi)×PlaqueInterval))
      ((Prod.fst ⁻¹' chartWrapSet (bandHorizontal lo hi))ᶜ)=0)
    (hPast : ∀ i, (Ξ : Measure (HistoryCharts (BandState lo hi)×PlaqueInterval))
      ((Prod.fst ⁻¹' chartGoodAt (bandDynamics F lo hi hIn) Λ i)ᶜ)=0)
    (R : Set (HistoryCharts (BandState lo hi)))
    (hR : (Ξ : Measure (HistoryCharts (BandState lo hi)×PlaqueInterval)) ((Prod.fst ⁻¹' R)ᶜ)=0)
    (hTail : ∀ i, (Ξ : Measure (HistoryCharts (BandState lo hi)×PlaqueInterval))
      ((Prod.fst ⁻¹' unstableForwardTailCharts L p g i)ᶜ)=0)
    {c C : ℝ≥0∞}
    (hLo : c • plaqueProduct (unitPlaqueLength : Measure PlaqueInterval)
      (Ξ : Measure (HistoryCharts (BandState lo hi)×PlaqueInterval))≤(Ξ : Measure _))
    (hHi : (Ξ : Measure (HistoryCharts (BandState lo hi)×PlaqueInterval))≤
      C • plaqueProduct (unitPlaqueLength : Measure PlaqueInterval) (Ξ : Measure _)) :
    let X := BandState lo hi
    let G := bandDynamics F lo hi hIn
    let P := HistoryCharts X
    ∃ ζ : ProbabilityMeasure (P×PlaqueInterval),
      let law := (ζ : Measure (P×PlaqueInterval))
      let ν := law.map chartEvaluation
      Ergodic (appendPresent G) ν ∧ Ergodic G (ν.map (fun q => q 0)) ∧
      c • plaqueProduct (unitPlaqueLength : Measure PlaqueInterval) law≤law ∧
      law≤C • plaqueProduct (unitPlaqueLength : Measure PlaqueInterval) law ∧
      law ((Prod.fst ⁻¹' chartWrapSet (bandHorizontal lo hi))ᶜ)=0 ∧
      (∀ i, law ((Prod.fst ⁻¹' chartGoodAt G Λ i)ᶜ)=0) ∧
      law ((Prod.fst ⁻¹' R)ᶜ)=0 ∧
      ∀ i, law ((Prod.fst ⁻¹' unstableForwardTailCharts L p g i)ᶜ)=0 := by
  let X := BandState lo hi
  letI : CompactSpace X := isCompact_iff_compactSpace.mp (slab_compact lo hi)
  letI : Nonempty X := ⟨bandLine lo hi p.2 hp p.1⟩
  let U := R∩⋂ i : ℕ, unstableForwardTailCharts L p g i
  have hUa : ∀ᵐ u ∂(Ξ : Measure (HistoryCharts X×PlaqueInterval)), u.1∈U := by
    have h₁ : ∀ᵐ u ∂(Ξ : Measure (HistoryCharts X×PlaqueInterval)), u.1∈R := ae_iff.mpr hR
    have h₂ : ∀ᵐ u ∂(Ξ : Measure (HistoryCharts X×PlaqueInterval)),
        ∀ i, u.1∈unstableForwardTailCharts L p g i :=
      ae_all_iff.mpr fun i => ae_iff.mpr (hTail i)
    exact (h₁.and h₂).mono fun _ h => ⟨h.1,mem_iInter.mpr h.2⟩
  obtain ⟨ζ,h₁,h₂,h₃,h₄,h₅,h₆,hU⟩ := exists_ergodic_full_chart_law
    (bandDynamics F lo hi hIn) (bandDynamics_cont F hF lo hi hIn)
    (bandHorizontal lo hi) (bandHorizontal_cont lo hi) hΛ Ξ hInv hW hPast U (ae_iff.mp hUa) c C hLo hHi
  exact ⟨ζ,h₁,h₂,h₃,h₄,h₅,h₆,
    measure_mono_null (compl_subset_compl.mpr (preimage_mono inter_subset_left)) hU,
    fun i => measure_mono_null (compl_subset_compl.mpr (preimage_mono
      (inter_subset_right.trans (iInter_subset _ i)))) hU⟩

#print axioms clipHistoryCharts_carries_angle
#print axioms unstable_ergodic_component_with_arc_tails

end
end BasinCrisis
