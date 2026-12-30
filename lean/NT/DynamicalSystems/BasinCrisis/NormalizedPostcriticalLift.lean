import NT.DynamicalSystems.BasinCrisis.PostcriticalLowBandCapture

namespace BasinCrisis

open Set Function Metric Filter
open scoped Topology BoundedContinuousFunction
noncomputable section

private theorem physicalReferenceFamily_horizontal_unit (k : ℕ) (δ ε η : ℝ) (p : PhysicalSheetInput) :
    physicalReferenceFamily k δ ε η (p+(0,1)) =
      physicalReferenceFamily k δ ε η p+(4*(k:ℝ)+1,0,0) := by
  have he := physicalReferenceCenter_shift δ ε η 1 0 0 0 0 p
  simp only [Int.cast_zero,Int.cast_one,zero_mul,sub_zero,mul_zero,add_zero] at he
  change (((4*(k:ℝ)+1)*(p.2+1)),(physicalReferenceCenter δ ε η (p+(0,1))).1) =
    (((4*(k:ℝ)+1)*p.2+(4*(k:ℝ)+1)),(physicalReferenceCenter δ ε η p).1+(0,0))
  rw [show physicalReferenceCenter δ ε η (p+(0,1))=physicalReferenceCenter δ ε η p+0 by
    exact he]
  simp only [show ((0,0):ℝ×ℝ)=0 by rfl,add_zero,mul_add,mul_one]

/-- The physical cutoff leaves the expanding deck law intact:
both the cutoff and both passive coordinates ignore horizontal
integer displacements. -/
theorem physicalSlabLocalLift_horizontal_deck (k : ℕ) (δ ε η : ℝ)
    {c : PhysicalSheetSlabCoordinates} (b : ContDiffBump c) {R : ℝ} (hR : b.rOut< R)
    (L : PhysicalSheetInput→LiftState)
    (hDeck : ∀ p∈physicalLocalCylinder c R, L (p+(0,1))=L p+(4*(k:ℝ)+1,0,0))
    (p : PhysicalSheetInput) :
    physicalSlabLocalLift k δ ε η b L (p+(0,1))=
      physicalSlabLocalLift k δ ε η b L p+(4*(k:ℝ)+1,0,0) := by
  have hQ : physicalSheetSlabProjection (p+(0,1))=physicalSheetSlabProjection p := by
    rw [map_add,show physicalSheetSlabProjection (0,1)=0 by rfl,add_zero]
  have hχ : physicalSheetSlabCutoff b (p+(0,1))=physicalSheetSlabCutoff b p := congrArg b hQ
  unfold physicalSlabLocalLift
  rw [hχ,physicalReferenceFamily_horizontal_unit]
  by_cases hp : p ∈ physicalLocalCylinder c R
  · rw [hDeck p hp,add_sub_add_right_eq_sub]
    abel
  · have hzero : physicalSheetSlabCutoff b p=0 := by
      apply b.zero_of_le_dist
      exact hR.le.trans (le_of_not_gt hp)
    simp only [hzero,zero_smul,add_zero]

theorem physicalSheetMap_phase_unit_of_lift {L : PhysicalSheetInput→LiftState}
    (hL : ∀ p, L (p+(physicalSheetPhaseDeck,0))=L p+(0,1,0)) :
    ∀ p, physicalSheetMap L (p+(physicalSheetPhaseDeck,0))=
      physicalSheetMap L p+(physicalSheetPhaseDeck,0) := by
  intro p
  unfold physicalSheetMap physicalSheetForwardCenter
  rw [hL]
  rcases p with ⟨⟨⟨θ,h⟩,μ,ν⟩,x⟩
  simp [physicalSheetPhaseDeck,Prod.mk_add_mk]

namespace CoupledNewtonData
namespace NewtonLimitState.AnalyticRead

variable {s α D : ℝ} {x : NewtonLimitState s}

def frozenNormalizedLift (Y : x.AnalyticRead)
    (hs : 0< s) (hd : D< 1) (hRoom : dist x (newtonActiveSeed s α)≤ D)
    (L : PhysicalSheetInput→LiftState) (g : PhysicalSheetCenter→ℝ) (μ : ℝ) :
    LiftState→LiftState :=
  barrierFixedMap (μ,Y.criticalAngleParameter) (Y.normalizedPhysicalChart hs hd hRoom L g)

theorem frozenNormalizedLift_exact_deck (Y : x.AnalyticRead)
    (hs : 0< s) (hd : D< 1) (hRoom : dist x (newtonActiveSeed s α)≤ D)
    (L : PhysicalSheetInput→LiftState) (g : PhysicalSheetCenter→ℝ) (k : ℤ) (μ : ℝ)
    (hg : ∀ z, g (z+physicalSheetPhaseDeck)=g z)
    (hX : ∀ p, L (p+(0,1))=L p+((k:ℝ),0,0))
    (hΘ : ∀ p, physicalSheetMap L (p+(physicalSheetPhaseDeck,0))=
      physicalSheetMap L p+(physicalSheetPhaseDeck,0)) :
    ExactPhysicalDeck (Y.frozenNormalizedLift hs hd hRoom L g μ) k := by
  apply exactPhysicalDeck_of_unit_shifts
  · intro p
    let a := (μ,Y.criticalAngleParameter)
    let T := Y.normalizedPhysicalChart hs hd hRoom L g
    have ep : barrierFixedInput a (p+(1,0,0))=barrierFixedInput a p+(0,1) := by
      rcases p with ⟨u,v,w⟩
      simp [barrierFixedInput,Prod.mk_add_mk]
    have eq (p : PhysicalSheetInput) : T (p+(0,1))=T p+(0,(k:ℝ)) :=
      Y.normalizedPhysicalChart_horizontal_deck_at_parameters hs hd hRoom L g k hX p
    change barrierFixedOutput (T (barrierFixedInput a (p+(1,0,0)))) =
      barrierFixedOutput (T (barrierFixedInput a p))+((k:ℝ),0,0)
    rw [ep,eq]
    rcases T (barrierFixedInput a p) with ⟨⟨⟨v,w⟩,b⟩,u⟩
    simp [barrierFixedOutput,Prod.mk_add_mk]
  · apply barrierFixedMap_phase_deck
    intro p
    have hp := phaseHeightPack_deck (φ:=Y.phaseHomeomorph hs hd hRoom)
      Y.realPhase_deck Y.criticalHeight_periodic Y.criticalLogScale_periodic p
    have hq := phaseHeightUnpack_deck (φ:=Y.phaseHomeomorph hs hd hRoom)
      Y.realPhase_deck Y.criticalHeight_periodic Y.criticalLogScale_periodic
    simp only [normalizedPhysicalChart,Function.comp_apply,hp,sheetCoordinateMap_phase_deck hg hΘ,hq]

theorem frozenNormalizedLift_sheet
    (Y : x.AnalyticRead) (hs : 0< s) (hd : D< 1) (hRoom : dist x (newtonActiveSeed s α)≤ D)
    {L : PhysicalSheetInput→LiftState} {w τ : ℝ}
    (S : PhysicalSmoothZeroSheet L w τ) (μ θ z : ℝ) :
    (Y.frozenNormalizedLift hs hd hRoom L S.graph μ (0,θ,z)).1=0 := by
  unfold frozenNormalizedLift barrierFixedMap normalizedPhysicalChart
  simp only [Function.comp_apply,barrierFixedOutput,phaseHeightUnpack]
  change (sheetCoordinateMap (physicalSheetMap L) S.graph (_,0)).2=0
  exact sheetCoordinateMap_invariant_zero S.invariant _

theorem frozenNormalizedLift_contDiff
    (Y : x.AnalyticRead) (hs : 0< s) (hd : D< 1) (hReal : x.Real)
    (hRoom : dist x (newtonActiveSeed s α)≤ D) (hSmall : newtonAxisJetFactor 3 s*D≤ 1/2)
    {L : PhysicalSheetInput→LiftState} (hL : ContDiff ℝ 3 L)
    {g : PhysicalSheetCenter→ℝ} (hg : ContDiff ℝ 3 g) (μ : ℝ) :
    ContDiff ℝ 3 (Y.frozenNormalizedLift hs hd hRoom L g μ) := by
  obtain ⟨hP,hQ,_,_⟩ := Y.critical_phase_height_chart_bounds hs hd hReal hRoom hSmall
  apply barrierFixedMap_contDiff
  unfold normalizedPhysicalChart
  exact hQ.comp ((sheetCoordinateMap_contDiff (physicalSheetMap_contDiff hL) hg).comp hP)

/-- On the full normalized physical height range the extended
lift and the original lift have exactly the same germs, provided
the real excursion fits the inner slab. This includes fixed
parameters on the postcritical side. -/
theorem frozenNormalizedLift_physicalBand_germ
    {k : ℕ} {δ ε η : ℝ} (b : ContDiffBump ((0,(0,α)):PhysicalSheetSlabCoordinates))
    (Y : x.AnalyticRead) (hs : 0< s) (hd : D< 1) (hReal : x.Real)
    (hRoom : dist x (newtonActiveSeed s α)≤ D)
    (L : PhysicalSheetInput→LiftState) (g : PhysicalSheetCenter→ℝ) (hg : Continuous g)
    (μ : ℝ) (hWidth : D+max (Real.exp D*2) |μ-Y.criticalHeightParameter|< b.rIn)
    (p : LiftState) (hp : p.2.2∈Icc (-2:ℝ) 2) :
    Y.frozenNormalizedLift hs hd hRoom (physicalSlabLocalLift k δ ε η b L) g μ =ᶠ[𝓝 p]
      Y.frozenNormalizedLift hs hd hRoom L g μ := by
  let J := barrierFixedInput (μ,Y.criticalAngleParameter)
  have hJ : Continuous J := by unfold J barrierFixedInput; fun_prop
  have hW : D+max (Real.exp D*|(J p).1.1.2|) |(J p).1.2.1-Y.criticalHeightParameter|< b.rIn := by
    apply lt_of_le_of_lt _ hWidth
    change D+max (Real.exp D*|p.2.2|) |μ-Y.criticalHeightParameter| ≤ _
    exact add_le_add_right (max_le_max (mul_le_mul_of_nonneg_left (abs_le.mpr hp) (Real.exp_nonneg _)) le_rfl) _
  have hG := Y.normalizedPhysicalChart_varyHeight_germ (k:=k) (δ:=δ) (ε:=ε) (η:=η)
    b hs hd hReal hRoom L g hg (J p) rfl hW
  filter_upwards [hG.comp_tendsto hJ.continuousAt.tendsto] with q hq
  exact congrArg barrierFixedOutput hq

#print axioms physicalSlabLocalLift_horizontal_deck
#print axioms frozenNormalizedLift_exact_deck
#print axioms frozenNormalizedLift_physicalBand_germ

end NewtonLimitState.AnalyticRead
end CoupledNewtonData
end
end BasinCrisis
