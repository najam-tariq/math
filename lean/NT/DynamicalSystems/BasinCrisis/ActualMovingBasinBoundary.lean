import NT.DynamicalSystems.BasinCrisis.PhysicalBasinContactTransport

namespace BasinCrisis
namespace CoupledNewtonData
namespace NewtonLimitState.AnalyticRead

open Set Filter Function
open scoped Topology BoundedContinuousFunction
noncomputable section

variable {s α D : ℝ} {x : NewtonLimitState s}

theorem frozenNormalizedLift_continuous_of_lift
    (Y : x.AnalyticRead) (hs : 0<s) (hd : D<1)
    (hRoom : dist x (newtonActiveSeed s α)≤D) (L : PhysicalSheetInput→LiftState)
    (hL : Continuous L) (g : PhysicalSheetCenter→ℝ) (hg : Continuous g) (μ : ℝ) :
    Continuous (Y.frozenNormalizedLift hs hd hRoom L g μ) := by
  let a := (μ,Y.criticalAngleParameter)
  have hIn : Continuous (barrierFixedInput a) := by unfold barrierFixedInput; fun_prop
  have hOut : Continuous barrierFixedOutput := by unfold barrierFixedOutput; fun_prop
  have hM : Continuous (physicalSheetMap L) := by unfold physicalSheetMap physicalSheetForwardCenter; fun_prop
  obtain ⟨_,⟨hH,_⟩,⟨hu,_⟩⟩ := Y.real_axis_displacement_bounds hs hRoom 0
  let φ := Y.phaseHomeomorph hs hd hRoom
  let N := phaseHeightHomeomorph φ Y.criticalHeight Y.criticalLogScale hH.continuous hu.continuous
  let Z := sheetZeroHomeomorph g hg
  change Continuous (barrierFixedOutput ∘ N.symm ∘ (Z ∘ physicalSheetMap L ∘ Z.symm) ∘ N ∘ barrierFixedInput a)
  exact hOut.comp (N.continuous_invFun.comp
    ((Z.continuous.comp (hM.comp Z.continuous_invFun)).comp (N.continuous.comp hIn)))

/-- All forward centre inputs in the physical band use the actual
normalized lift, even with a moving height parameter. -/
theorem frozenNormalizedLift_original_axis_invariant {k : ℕ} {δ ε η w τ : ℝ}
    (b : ContDiffBump ((0,(0,α)):PhysicalSheetSlabCoordinates)) (Y : x.AnalyticRead)
    (hs : 0<s) (hd : D<1) (hReal : x.Real) (hRoom : dist x (newtonActiveSeed s α)≤D)
    (L : PhysicalSheetInput→LiftState)
    (S : PhysicalSmoothZeroSheet (physicalSlabLocalLift k δ ε η b L) w τ)
    (μ : ℝ) (hWidth : D+max (Real.exp D*2) |μ-Y.criticalHeightParameter|<b.rIn)
    (θ z : ℝ) (hz : z∈Icc (-2:ℝ) 2) :
    (Y.frozenNormalizedLift hs hd hRoom L S.graph μ (0,θ,z)).1=0 := by
  have he := (Y.frozenNormalizedLift_physicalBand_germ
    (k:=k) (δ:=δ) (ε:=ε) (η:=η) b hs hd hReal hRoom L S.graph S.smooth.continuous
    μ hWidth (0,θ,z) hz).eq_of_nhds
  rw [←he]
  exact Y.frozenNormalizedLift_sheet hs hd hRoom S μ θ z

/-- The actual original precritical maps have upper basin
frontier points bracketed at every phase. The final membership
also holds in the unnormalized physical basin frontier. -/
theorem actual_precritical_bracket_basin_frontier
    {k : ℕ} {δ ε η w τ : ℝ} (b : ContDiffBump ((0,(0,α)):PhysicalSheetSlabCoordinates))
    (Y : x.AnalyticRead) (hs : 0<s) (hd : D<1) (hReal : x.Real)
    (hRoom : dist x (newtonActiveSeed s α)≤D) (hSmall : newtonAxisJetFactor 3 s*D≤1/2)
    (L : PhysicalSheetInput→LiftState) (hLC : Continuous L)
    (S : PhysicalSmoothZeroSheet (physicalSlabLocalLift k δ ε η b L) w τ)
    (hgDeck : ∀ z, S.graph (z+physicalSheetPhaseDeck)=S.graph z)
    (hX : ∀ p, L (p+(0,1))=L p+((((4*(k:ℤ)+1):ℤ):ℝ),0,0))
    (hΘ : ∀ p, L (p+(physicalSheetPhaseDeck,0))=L p+(0,1,0))
    (μ : ℝ) (hWidth : D+max (Real.exp D*2) |μ-Y.criticalHeightParameter|<b.rIn)
    {r d c C m M dOut : ℝ} (hr : 0<r) (hr₁ : r≤1) (hdOut : 0<dOut)
    {l : ℝ→ℝ} (hl : Periodic l 1) (hls : ContDiff ℝ 2 l) (hℓ : ∀ θ, |l θ|≤1/2) :
    let f := Y.frozenNormalizedLift hs hd hRoom L S.graph μ
    let F := quotientPhysicalLift f
    let G := quotientPhysicalLift (barrierFixedMap (μ,Y.criticalAngleParameter) (physicalSheetMap L))
    let P := Y.physicalQuotientNormalization hs hd hReal hRoom hSmall S.smooth hgDeck μ
    let A := Real.sqrt (m/C)*Real.sqrt d
    let B := Real.sqrt (4*M/c)*Real.sqrt d
    PostcriticalOuterMargins f r dOut → PrecriticalCenterBrackets (centreLiftStep f) r d c C m M →
    B≤highTop →
    (∀ x θ z, z∈Icc 0 highTop → shiftedFeedbackHeight f (movingBarrierGraph l) x θ z∈Ioo 0 highTop) →
    ∀ θ : Circle, ∃ z∈Icc (-B) (-A),
      (0,θ,z)∈frontier (Enters F (movingUpperBand l)) ∧
      dist ((0,θ,z):State) (contact θ)≤B ∧
      P (0,θ,z)∈frontier (Enters G (P '' movingUpperBand l)) := by
  dsimp only
  intro hOut hBracket hB hUpper θ
  have hD := Y.frozenNormalizedLift_exact_deck hs hd hRoom L S.graph (4*(k:ℤ)+1) μ hgDeck hX
    (physicalSheetMap_phase_unit_of_lift hΘ)
  have hC := Y.frozenNormalizedLift_continuous_of_lift hs hd hRoom L hLC S.graph S.smooth.continuous μ
  have hAxis := Y.frozenNormalizedLift_original_axis_invariant b hs hd hReal hRoom L S μ hWidth
  obtain ⟨z,hz,hzF,hDist⟩ := precritical_quotient_basin_boundary hD hC hr hr₁ hOut hdOut hAxis
    hl hls hℓ hBracket hB hUpper θ
  refine ⟨z,hz,hzF,hDist,?_⟩
  let P := Y.physicalQuotientNormalization hs hd hReal hRoom hSmall S.smooth hgDeck μ
  have hP := Y.physicalQuotientNormalization_semiconj hs hd hReal hRoom hSmall S.smooth hgDeck μ L
    (4*(k:ℤ)+1) hX hΘ
  change P (0,θ,z)∈frontier _
  rw [← Homeomorph.image_enters_semiconj P hP,←P.image_frontier]
  exact ⟨(0,θ,z),hzF,rfl⟩

/-- The same critical moving-band core meets the original physical
upper basin frontier exactly on the physical image of the
aperiodically rotating contact circle. -/
theorem actual_critical_core_frontier_in_physical_coordinates
    {k : ℕ} {δ ε η w τ : ℝ} (b : ContDiffBump ((0,(0,α)):PhysicalSheetSlabCoordinates))
    (Y : x.AnalyticRead) (hs : 0<s) (hd : D<1) (hReal : x.Real)
    (hRoom : dist x (newtonActiveSeed s α)≤D) (hSmall : newtonAxisJetFactor 3 s*D≤1/2)
    (L : PhysicalSheetInput→LiftState) (hLC : Continuous L)
    (S : PhysicalSmoothZeroSheet (physicalSlabLocalLift k δ ε η b L) w τ)
    (hgDeck : ∀ z, S.graph (z+physicalSheetPhaseDeck)=S.graph z)
    (hX : ∀ p, L (p+(0,1))=L p+((((4*(k:ℤ)+1):ℤ):ℝ),0,0))
    (hΘ : ∀ p, L (p+(physicalSheetPhaseDeck,0))=L p+(0,1,0))
    (hWidth : D+Real.exp D*2<b.rIn)
    (hS : ∀ θ, (Y.physicalCircleInput θ).2=S.graph (Y.physicalCircleInput θ).1)
    (hK : ∀ θ, physicalSheetMap L (Y.physicalCircleInput θ)=Y.physicalCircleInput (θ+α))
    {r d κ : ℝ} (hr : 0<r) (hdOut : 0<d) (hκ : 0<κ)
    {l : ℝ→ℝ} (hl : Periodic l 1) (hls : ContDiff ℝ 2 l) (hℓ : ∀ θ, |l θ|≤1/2) :
    let μc := Y.criticalHeightParameter
    let f := Y.frozenNormalizedLift hs hd hRoom L S.graph μc
    let G := quotientPhysicalLift (barrierFixedMap (μc,Y.criticalAngleParameter) (physicalSheetMap L))
    let P := Y.physicalQuotientNormalization hs hd hReal hRoom hSmall S.smooth hgDeck μc
    PostcriticalOuterMargins f r d →
    (∀ θ z, z∈Icc lowTop 2 → |z|≤r → (f (0,θ,z)).2.2≤z-κ*z^2) →
    (∀ x θ w, w∈Icc 0 highTop →
      shiftedFeedbackHeight f (movingBarrierGraph l) x θ w∈Ico 0 highTop ∧
      (shiftedFeedbackHeight f (movingBarrierGraph l) x θ w=0 ↔
        (∃ j : ℤ, x=(j:ℝ)) ∧ w=0)) →
    trapCore G (P '' movingUpperBand l)∩frontier (Enters G (P '' movingUpperBand l)) =
      P '' range contact := by
  dsimp only
  intro hOut hInner hTrap
  let μc := Y.criticalHeightParameter
  let P := Y.physicalQuotientNormalization hs hd hReal hRoom hSmall S.smooth hgDeck μc
  let f := Y.frozenNormalizedLift hs hd hRoom L S.graph μc
  have hD := Y.frozenNormalizedLift_exact_deck hs hd hRoom L S.graph (4*(k:ℤ)+1) μc hgDeck hX
    (physicalSheetMap_phase_unit_of_lift hΘ)
  have hC := Y.frozenNormalizedLift_continuous_of_lift hs hd hRoom L hLC S.graph S.smooth.continuous μc
  have hWidth' : D+max (Real.exp D*2) |μc-Y.criticalHeightParameter|<b.rIn := by
    change D+max (Real.exp D*2) |μc-μc|<b.rIn
    rw [sub_self,abs_zero,max_eq_left (by positivity)]
    exact hWidth
  have hAxis := Y.frozenNormalizedLift_original_axis_invariant b hs hd hReal hRoom L S μc hWidth'
  have hRot : ∀ θ : ℝ, f (0,θ,0)=(0,θ+α,0) :=
    Y.normalizedBarrierMap_axis_rotation hs hd hRoom S.smooth.continuous hS hK
  have hContact := (critical_moving_quotient_contact_and_frontier hD hC α hRot hr hOut hdOut hκ
    hAxis hInner hl hls hℓ hTrap).2
  have hP := Y.physicalQuotientNormalization_semiconj hs hd hReal hRoom hSmall S.smooth hgDeck μc L
    (4*(k:ℤ)+1) hX hΘ
  exact Homeomorph.trapCore_frontier_contact_semiconj P hP _ _ hContact

#print axioms frozenNormalizedLift_continuous_of_lift
#print axioms actual_precritical_bracket_basin_frontier
#print axioms actual_critical_core_frontier_in_physical_coordinates

end
end NewtonLimitState.AnalyticRead
end CoupledNewtonData
end BasinCrisis
