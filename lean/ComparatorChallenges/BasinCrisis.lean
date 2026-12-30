/- Frozen reference for family 043. Keep separate from the candidate import graph. -/
import NT.DynamicalSystems.BasinCrisis.NewtonFourierBasinConsequences
import NT.DynamicalSystems.BasinCrisis.ReferenceHeightStatistics

namespace BasinCrisis
namespace CoupledNewtonData

open Set Filter Function MeasureTheory Real NewtonLimitState.AnalyticRead
open scoped Topology
noncomputable section

def basinLossWidth : ℝ := 1/32
theorem basinLossWidth_pos : 0 < basinLossWidth := by norm_num [basinLossWidth]

def basinLossBump : ContDiffBump (0:PhysicalSheetSlabCoordinates) :=
  ⟨3,4,by norm_num,by norm_num⟩

/-- The archived counterexample on an open set of actual fully
coupled coefficient families. The independent sine-mode coefficients
produce a directed cycle on the physical quotient. For each coefficient
vector, a compact positive-measure set of angular offsets admits a
common positive height interval around its continued critical height.
The result does not assert prevalence or classify symmetry groups. -/
theorem grebogi_ott_yorke_symmetry_necessity_counterexample :
    ∃ δ ν₀ ε η ρ : ℝ, GoodParameters ε η ρ ∧
      ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀,
        ∃ (D w : ℝ) (hd : D < 1) (hCost : newtonAxisJetFactor 3 basinLossWidth*D ≤ 1/2),
        ∃ angular radius r cap e band γ : ℝ, 0 < radius ∧ 0 < cap ∧ radius ≤ cap ∧ 0 < γ ∧
          ∃ U : Set (Fin 3 → ℝ), IsOpen U ∧ U.Nonempty ∧
          ∀ c ∈ U,
            let A := FourierCoefficientAmbient k δ ε η physicalFeedbackModes c
            let L := FourierCoefficientLift k δ ε η physicalFeedbackModes c
            ContDiff ℝ (⊤ : WithTop ℕ∞) L ∧
            (∀ p, L (p+(physicalSheetPhaseDeck,0))=L p+(0,1,0)) ∧
            (∀ p, L (p+(0,1))=L p+(4*(k:ℝ)+1,0,0)) ∧
            (∀ μ ν, QuotientFeedbackCycle (quotientPhysicalLift (frozenFeedbackLift L μ ν)) ∧
              ∀ I : Set (Fin 3), I.Nonempty → I≠univ →
                ¬autonomousPhysicalCoordinates (quotientPhysicalLift (frozenFeedbackLift L μ ν)) I) ∧
            ∃ V : Set ℝ, IsCompact V ∧ 0 < volume V ∧
              ∀ ν ∈ V, ∃ α ∈ Ioo (ν₀-angular) (ν₀+angular) ∩ diophantineAngles γ 2,
                Irrational α ∧
                ∃ H : FourierCriticalSheetRead A L k δ ε η α basinLossWidth D w (1/2) band
                  basinLossWidth_pos hd basinLossBump ν,
                  ∃ P : FourierMovingBarrierRead H r e band,
                    FourierCriticalTrap P ∧ FourierCriticalSupportRead P hCost cap ∧
                    PhysicalBasinLossConsequences P hCost radius := by
  obtain ⟨ε,η,ρ,B,param,hεB,hB⟩ := exists_good_parameters_with_derivative_margin
  let δ : ℝ := 1/8
  let ν₀ := δ/(6*π)
  have hδ : 0 < δ := by norm_num [δ]
  have hδ' : δ≤1/8 := le_rfl
  have hν : δ/(8*π)≤ν₀ := by
    dsimp only [ν₀]
    exact div_le_div_of_nonneg_left hδ.le (by positivity) (by nlinarith only [Real.pi_pos])
  have hν' : ν₀<δ/(4*π) := by
    dsimp only [ν₀]
    exact div_lt_div_of_pos_left hδ (by positivity) (by nlinarith only [Real.pi_pos])
  obtain ⟨k₀,hk₀,hFamily⟩ :=
    open_fourier_family_with_critical_physical_support
      (a:=1/4) (W:=1) (s:=1/16) (t:=basinLossWidth) (w:=1/16) (τ:=2) (n:=2) (K:=64) (R:=5)
      (hw:=by norm_num) physicalFeedbackModes basinLossBump (by norm_num [basinLossBump]) param
      hδ hδ' hν hν' hεB hB (by norm_num) basinLossWidth_pos (by norm_num [basinLossWidth])
      (by norm_num) (by norm_num [newtonFiveOuter,newtonMeshWidth])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [basinLossWidth]) (by norm_num [basinLossBump])
  refine ⟨δ,ν₀,ε,η,ρ,param,k₀,hk₀,fun k hk => ?_⟩
  obtain ⟨D,w,hd,hCost,_,_,_,_,angular,_,r₀,hr₀,rBand,_,cap,hcap,e,band,he,he₁,hb,hb₁,γ,hγ,
    U,hU,hU0,hRead⟩ :=
    hFamily k hk 1 1 (1/2) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨O,hO,hNe,hSub,hFeedback⟩ := open_small_feedback_coefficient_subset hU hU0
  let radius := min r₀ cap
  have hRadius : 0 < radius := lt_min hr₀ hcap
  refine ⟨D,w,hd,hCost,angular,radius,rBand,cap,e,band,γ,hRadius,hcap,min_le_right _ _,hγ,
    O,hO,hNe,fun c hc => ?_⟩
  obtain ⟨hL,_,hPhase,hFast,V,hVC,hVpos,hData⟩ := hRead c (hSub hc)
  have hL' : ContDiff ℝ (⊤ : WithTop ℕ∞) (FourierCoefficientLift k δ ε η physicalFeedbackModes c) := by
    rw [FourierCoefficientLift_eq]
    exact (physicalReferenceFamily_contDiff k δ ε η ⊤).add
      (physicalFourierPerturbation_contDiff physicalFeedbackModes c ⊤)
  refine ⟨hL',hPhase,hFast,?_,V,hVC,hVpos,fun ν hνs => ?_⟩
  · intro μ ν
    have hh := FourierCoefficientLift_quotient_feedback k δ ε η (hFeedback c hc) μ ν
    exact ⟨hh,fun I hI hProper => hh.no_proper_autonomous_coordinates hI hProper⟩
  obtain ⟨α,hα,H,P,hTrap,hAfter,hBefore,hCrit⟩ := hData ν hνs
  refine ⟨α,hα,irrational_of_mem_diophantineAngles hγ hα.2,H,P,hTrap,hCrit,?_⟩
  have hBefore' : FourierPrecriticalPhysicalRead P hCost radius :=
    ⟨fun μ hμ hΔ => hBefore.strict_trapping μ hμ (hΔ.trans (min_le_left _ _)),
      fun μ hμ hΔ => hBefore.physical_law μ hμ (hΔ.trans (min_le_left _ _))⟩
  have hAfter' : FourierPhysicalBasinRead P hCost radius :=
    ⟨hAfter.critical_frontier,fun μ hμ hΔ => hAfter.postcritical_capture μ hμ (hΔ.trans (min_le_left _ _))⟩
  have hXi (p : PhysicalSheetInput) :
      FourierCoefficientLift k δ ε η physicalFeedbackModes c (p+(0,1))=
      FourierCoefficientLift k δ ε η physicalFeedbackModes c p+((((4*(k:ℤ)+1):ℤ):ℝ),0,0) := by
    simpa only [Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,Int.cast_one] using hFast p
  exact physical_basin_loss_consequences_of_selected_laws P hCost (min_le_right _ _)
    hL.continuous (4*(k:ℤ)+1) hXi hPhase he₁ hBefore' hAfter' hCrit hCrit.precritical_support_approach

#print axioms grebogi_ott_yorke_symmetry_necessity_counterexample

end
end CoupledNewtonData
end BasinCrisis
