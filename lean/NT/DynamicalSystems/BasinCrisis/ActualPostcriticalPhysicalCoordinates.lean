import NT.DynamicalSystems.BasinCrisis.PostcriticalCoordinateMeasure

namespace BasinCrisis

open Set Filter Function MeasureTheory
open scoped Topology ENNReal BoundedContinuousFunction
noncomputable section

local instance : Fact ((0:ℝ)<1) := ⟨zero_lt_one⟩

theorem barrierFixedMap_comp_of_passive (a : ℝ×ℝ)
    (F G : PhysicalSheetInput→PhysicalSheetInput) (hG : ∀ p, (G p).1.2=p.1.2) :
    barrierFixedMap a (F ∘ G)=barrierFixedMap a F ∘ barrierFixedMap a G := by
  funext p
  let q := G (barrierFixedInput a p)
  have hq : q.1.2=a := hG (barrierFixedInput a p)
  have he : barrierFixedInput a (barrierFixedOutput q)=q := by
    rcases q with ⟨⟨⟨θ,z⟩,μ,ν⟩,x⟩
    change (((θ,z),a),x)=(((θ,z),(μ,ν)),x)
    rw [show (μ,ν)=a from hq]
  change barrierFixedOutput (F q)=barrierFixedOutput (F (barrierFixedInput a (barrierFixedOutput q)))
  rw [he]

namespace CoupledNewtonData
namespace NewtonLimitState.AnalyticRead

variable {s α D : ℝ} {x : NewtonLimitState s}

def normalizedToPhysicalLift (Y : x.AnalyticRead) (hs : 0<s) (hd : D<1)
    (hRoom : dist x (newtonActiveSeed s α)≤D) (g : PhysicalSheetCenter→ℝ)
    (μ : ℝ) : LiftState→LiftState :=
  barrierFixedMap (μ,Y.criticalAngleParameter)
    (sheetGraphCoords g ∘ phaseHeightPack (Y.phaseHomeomorph hs hd hRoom) Y.criticalHeight Y.criticalLogScale)

def physicalToNormalizedLift (Y : x.AnalyticRead) (hs : 0<s) (hd : D<1)
    (hRoom : dist x (newtonActiveSeed s α)≤D) (g : PhysicalSheetCenter→ℝ)
    (μ : ℝ) : LiftState→LiftState :=
  barrierFixedMap (μ,Y.criticalAngleParameter)
    (phaseHeightUnpack (Y.phaseHomeomorph hs hd hRoom) Y.criticalHeight Y.criticalLogScale ∘ sheetZeroCoords g)

theorem actual_physical_coordinate_maps (Y : x.AnalyticRead) (hs : 0<s) (hd : D<1)
    (hReal : x.Real) (hRoom : dist x (newtonActiveSeed s α)≤D)
    (hSmall : newtonAxisJetFactor 3 s*D≤1/2)
    {g : PhysicalSheetCenter→ℝ} (hg : ContDiff ℝ 3 g)
    (hgDeck : ∀ z, g (z+physicalSheetPhaseDeck)=g z) (μ : ℝ) :
    let A := Y.normalizedToPhysicalLift hs hd hRoom g μ
    let B := Y.physicalToNormalizedLift hs hd hRoom g μ
    ContDiff ℝ 3 A ∧ ContDiff ℝ 3 B ∧ ExactPhysicalDeck A 1 ∧ ExactPhysicalDeck B 1 ∧
      LeftInverse B A ∧ RightInverse B A := by
  let φ := Y.phaseHomeomorph hs hd hRoom
  let P := phaseHeightPack φ Y.criticalHeight Y.criticalLogScale
  let Q := phaseHeightUnpack φ Y.criticalHeight Y.criticalLogScale
  let J := sheetGraphCoords g
  let Z := sheetZeroCoords g
  let a := (μ,Y.criticalAngleParameter)
  let A := Y.normalizedToPhysicalLift hs hd hRoom g μ
  let B := Y.physicalToNormalizedLift hs hd hRoom g μ
  obtain ⟨hP,hQ,hPΘ,_⟩ := Y.critical_phase_height_chart_bounds hs hd hReal hRoom hSmall
  have hcJ : ContDiff ℝ 3 J := by unfold J sheetGraphCoords; fun_prop
  have hcZ : ContDiff ℝ 3 Z := by unfold Z sheetZeroCoords; fun_prop
  have hAc : ContDiff ℝ 3 A := barrierFixedMap_contDiff a (hcJ.comp hP)
  have hBc : ContDiff ℝ 3 B := barrierFixedMap_contDiff a (hQ.comp hcZ)
  obtain ⟨_,⟨hH,_⟩,⟨hu,_⟩⟩ := Y.real_axis_displacement_bounds hs hRoom 0
  let N := phaseHeightHomeomorph φ Y.criticalHeight Y.criticalLogScale hH.continuous hu.continuous
  let ZH := sheetZeroHomeomorph g hg.continuous
  have hLeft : LeftInverse B A := by
    intro p
    change (B ∘ A) p=p
    change (barrierFixedMap a (Q ∘ Z) ∘ barrierFixedMap a (J ∘ P)) p=p
    rw [← barrierFixedMap_comp_of_passive a (Q ∘ Z) (J ∘ P) (fun _ => rfl)]
    change barrierFixedOutput (N.symm (ZH (ZH.symm (N (barrierFixedInput a p)))))=p
    rw [ZH.apply_symm_apply,N.symm_apply_apply]
    rfl
  have hRight : RightInverse B A := by
    intro p
    change (A ∘ B) p=p
    change (barrierFixedMap a (J ∘ P) ∘ barrierFixedMap a (Q ∘ Z)) p=p
    rw [← barrierFixedMap_comp_of_passive a (J ∘ P) (Q ∘ Z) (fun _ => rfl)]
    change barrierFixedOutput (ZH.symm (N (N.symm (ZH (barrierFixedInput a p)))))=p
    rw [N.apply_symm_apply,ZH.symm_apply_apply]
    rfl
  have hAX (z : LiftState) : A (z+(1,0,0))=A z+(1,0,0) := by
    have hp (p : PhysicalSheetInput) : P (p+(0,1))=P p+(0,1) := by
      rcases p with ⟨b,h⟩
      simp [P,phaseHeightPack,Prod.mk_add_mk]
    have hj (p : PhysicalSheetInput) : J (p+(0,1))=J p+(0,1) := by
      rcases p with ⟨b,h⟩
      simp only [J,sheetGraphCoords,Prod.mk_add_mk,add_zero]
      congr 1
      ring
    have hn : barrierFixedInput a (z+(1,0,0))=barrierFixedInput a z+(0,1) := by
      rcases z with ⟨u,v,w⟩
      simp [barrierFixedInput,Prod.mk_add_mk]
    change barrierFixedOutput (J (P (barrierFixedInput a (z+(1,0,0)))))=
      barrierFixedOutput (J (P (barrierFixedInput a z)))+(1,0,0)
    rw [hn,hp,hj]
    rcases J (P (barrierFixedInput a z)) with ⟨⟨⟨p,q⟩,r⟩,u⟩
    simp [barrierFixedOutput,Prod.mk_add_mk]
  have hAΘ (z : LiftState) : A (z+(0,1,0))=A z+(0,1,0) := by
    have hp (p : PhysicalSheetInput) :
        P (p+(physicalSheetPhaseDeck,0))=P p+(physicalSheetPhaseDeck,0) := hPΘ p
    have hj (p : PhysicalSheetInput) :
        J (p+(physicalSheetPhaseDeck,0))=J p+(physicalSheetPhaseDeck,0) := by
      rcases p with ⟨b,h⟩
      simp [J,sheetGraphCoords,Prod.mk_add_mk,hgDeck]
    have hn : barrierFixedInput a (z+(0,1,0))=barrierFixedInput a z+(physicalSheetPhaseDeck,0) := by
      rcases z with ⟨u,v,w⟩
      simp [barrierFixedInput,physicalSheetPhaseDeck,Prod.mk_add_mk]
    change barrierFixedOutput (J (P (barrierFixedInput a (z+(0,1,0)))))=
      barrierFixedOutput (J (P (barrierFixedInput a z)))+(0,1,0)
    rw [hn,hp,hj]
    rcases J (P (barrierFixedInput a z)) with ⟨⟨⟨p,q⟩,r⟩,u⟩
    simp [barrierFixedOutput,physicalSheetPhaseDeck,Prod.mk_add_mk]
  have hBX (z : LiftState) : B (z+(1,0,0))=B z+(1,0,0) := by
    apply hLeft.injective
    rw [hRight,hAX,hRight]
  have hBΘ (z : LiftState) : B (z+(0,1,0))=B z+(0,1,0) := by
    apply hLeft.injective
    rw [hRight,hAΘ,hRight]
  have hDX : ExactPhysicalDeck A 1 := exactPhysicalDeck_of_unit_shifts A 1 (by simpa using hAX) hAΘ
  have hDB : ExactPhysicalDeck B 1 := exactPhysicalDeck_of_unit_shifts B 1 (by simpa using hBX) hBΘ
  exact ⟨hAc,hBc,hDX,hDB,hLeft,hRight⟩

/-- The almost-sure conclusion holds in the original physical
coordinates on the image of the normalized band, not merely
on a chart equipped with a freshly chosen volume. -/
theorem actual_postcritical_capture_in_physical_coordinates
    (Y : x.AnalyticRead) (hs : 0<s) (hd : D<1) (hReal : x.Real)
    (hRoom : dist x (newtonActiveSeed s α)≤D) (hSmall : newtonAxisJetFactor 3 s*D≤1/2)
    {g : PhysicalSheetCenter→ℝ} (hg : ContDiff ℝ 3 g)
    (hgDeck : ∀ z, g (z+physicalSheetPhaseDeck)=g z) (μ : ℝ)
    (L : PhysicalSheetInput→LiftState) (k : ℤ)
    (hX : ∀ p, L (p+(0,1))=L p+((k:ℝ),0,0))
    (hΘ : ∀ p, L (p+(physicalSheetPhaseDeck,0))=L p+(0,1,0)) :
    let A := quotientPhysicalLift (Y.normalizedToPhysicalLift hs hd hRoom g μ)
    let F := quotientPhysicalLift (Y.frozenNormalizedLift hs hd hRoom L g μ)
    let G := quotientPhysicalLift (barrierFixedMap (μ,Y.criticalAngleParameter) (physicalSheetMap L))
    (∀ᵐ p ∂((volume : Measure State).restrict (physicalWindow (-2) 2)),
      ∃ N : ℕ, ∀ n≥N, (F^[n]) p∈lowBand) →
    ∀ᵐ p ∂((volume : Measure State).restrict (A '' physicalWindow (-2) 2)),
      ∃ N : ℕ, ∀ n≥N, (G^[n]) p∈A '' lowBand := by
  dsimp only
  intro hCap
  let φ := Y.phaseHomeomorph hs hd hRoom
  let a := (μ,Y.criticalAngleParameter)
  let A := Y.normalizedToPhysicalLift hs hd hRoom g μ
  let B := Y.physicalToNormalizedLift hs hd hRoom g μ
  let F := Y.frozenNormalizedLift hs hd hRoom L g μ
  let U := physicalSheetMap L
  let G := barrierFixedMap a U
  have hΘ' := physicalSheetMap_phase_unit_of_lift hΘ
  have hFD := Y.frozenNormalizedLift_exact_deck hs hd hRoom L g k μ hgDeck hX hΘ'
  obtain ⟨hAc,hBc,hAD,hBD,hLeft,hRight⟩ := Y.actual_physical_coordinate_maps hs hd hReal
    hRoom hSmall hg hgDeck μ
  have hGX (z : LiftState) : G (z+(1,0,0))=G z+((k:ℝ),0,0) := by
    have inX : barrierFixedInput a (z+(1,0,0))=barrierFixedInput a z+(0,1) := by
      rcases z with ⟨u,v,w⟩
      simp [barrierFixedInput,Prod.mk_add_mk]
    have hx (p : PhysicalSheetInput) : U (p+(0,1))=U p+(0,(k:ℝ)) := by
      rcases p with ⟨p,w⟩
      unfold U physicalSheetMap physicalSheetForwardCenter
      rw [hX]
      simp [Prod.mk_add_mk]
    unfold G barrierFixedMap
    simp only [Function.comp_apply,inX,hx]
    rcases U (barrierFixedInput a z) with ⟨⟨⟨u,v⟩,w⟩,q⟩
    simp [barrierFixedOutput,Prod.mk_add_mk]
  have hGD : ExactPhysicalDeck G k :=
    exactPhysicalDeck_of_unit_shifts G k hGX (barrierFixedMap_phase_deck a hΘ')
  have hConj : Semiconj A F G := by
    intro z
    let P := phaseHeightPack φ Y.criticalHeight Y.criticalLogScale
    let Q := phaseHeightUnpack φ Y.criticalHeight Y.criticalLogScale
    let Z := sheetZeroCoords g
    let J := sheetGraphCoords g
    have he : F=B ∘ G ∘ A := by
      change barrierFixedMap a (Q ∘ Z ∘ U ∘ J ∘ P)=
        barrierFixedMap a (Q ∘ Z) ∘ barrierFixedMap a U ∘ barrierFixedMap a (J ∘ P)
      rw [← barrierFixedMap_comp_of_passive a U (J ∘ P) (fun _ => rfl)]
      rw [← barrierFixedMap_comp_of_passive a (Q ∘ Z) (U ∘ J ∘ P) (fun _ => rfl)]
      rfl
    rw [he]
    exact hRight _
  exact quotientPhysicalLift_ae_capture_change_coordinates hAD hBD hFD hGD
    (hAc.differentiable (by norm_num)) hBc.continuous hLeft hRight hConj
    (measurableSet_Icc.preimage (measurable_snd.comp measurable_snd)) hCap

#print axioms actual_physical_coordinate_maps
#print axioms actual_postcritical_capture_in_physical_coordinates

end NewtonLimitState.AnalyticRead
end CoupledNewtonData
end
end BasinCrisis
