import NT.DynamicalSystems.BasinCrisis.PrecriticalCentreCore

namespace BasinCrisis

open Set Function
open scoped Topology BoundedContinuousFunction
noncomputable section

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]

theorem Homeomorph.image_enters_semiconj (A : X ≃ₜ Z) {F : X→X} {G : Z→Z}
    (h : Semiconj A F G) (B : Set X) :
    A '' Enters F B=Enters G (A '' B) := by
  ext z
  constructor
  · rintro ⟨p,⟨n,hn⟩,rfl⟩
    exact ⟨n,⟨(F^[n]) p,hn,h.iterate_right n p⟩⟩
  · rintro ⟨n,p,hp,he⟩
    refine ⟨A.symm z,⟨n,?_⟩,A.apply_symm_apply z⟩
    have e : A ((F^[n]) (A.symm z))=A p := by
      rw [h.iterate_right n,A.apply_symm_apply,he]
    rwa [A.injective e]

theorem Homeomorph.image_trapCore_semiconj (A : X ≃ₜ Z) {F : X→X} {G : Z→Z}
    (h : Semiconj A F G) (B : Set X) :
    A '' trapCore F B=trapCore G (A '' B) := by
  ext z
  constructor
  · rintro ⟨p,hp,rfl⟩
    apply mem_trapCore.mpr
    intro n
    obtain ⟨q,hq,he⟩ := mem_trapCore.mp hp n
    refine ⟨A q,⟨q,hq,rfl⟩,?_⟩
    rw [← h.iterate_right n,he]
  · intro hz
    refine ⟨A.symm z,mem_trapCore.mpr (fun n => ?_),A.apply_symm_apply z⟩
    obtain ⟨_,⟨p,hp,rfl⟩,he⟩ := mem_trapCore.mp hz n
    refine ⟨p,hp,A.injective ?_⟩
    rw [h.iterate_right n,A.apply_symm_apply,he]

/-- The compact-core contact with the upper basin frontier is
unchanged by a topological conjugacy of the two actual maps. -/
theorem Homeomorph.trapCore_frontier_contact_semiconj (A : X ≃ₜ Z)
    {F : X→X} {G : Z→Z} (h : Semiconj A F G) (B C : Set X)
    (hContact : trapCore F B∩frontier (Enters F B)=C) :
    trapCore G (A '' B)∩frontier (Enters G (A '' B))=A '' C := by
  rw [← Homeomorph.image_trapCore_semiconj A h,← Homeomorph.image_enters_semiconj A h,← A.image_frontier,
    ← image_inter A.injective,hContact]

namespace CoupledNewtonData
namespace NewtonLimitState.AnalyticRead

variable {s α D : ℝ} {x : NewtonLimitState s}

def physicalQuotientNormalization (Y : x.AnalyticRead) (hs : 0<s) (hd : D<1) (hReal : x.Real)
    (hRoom : dist x (newtonActiveSeed s α)≤D) (hSmall : newtonAxisJetFactor 3 s*D≤1/2)
    {g : PhysicalSheetCenter→ℝ} (hg : ContDiff ℝ 3 g)
    (hgDeck : ∀ z, g (z+physicalSheetPhaseDeck)=g z) (μ : ℝ) : State ≃ₜ State := by
  have h := Y.actual_physical_coordinate_maps hs hd hReal hRoom hSmall hg hgDeck μ
  exact
    { toFun := quotientPhysicalLift (Y.normalizedToPhysicalLift hs hd hRoom g μ)
      invFun := quotientPhysicalLift (Y.physicalToNormalizedLift hs hd hRoom g μ)
      left_inv := quotientPhysicalLift_leftInverse h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
      right_inv := quotientPhysicalLift_leftInverse h.2.2.2.1 h.2.2.1 h.2.2.2.2.2
      continuous_toFun := quotientPhysicalLift_continuous h.1.continuous h.2.2.1
      continuous_invFun := quotientPhysicalLift_continuous h.2.1.continuous h.2.2.2.1 }

theorem physicalQuotientNormalization_semiconj (Y : x.AnalyticRead) (hs : 0<s) (hd : D<1) (hReal : x.Real)
    (hRoom : dist x (newtonActiveSeed s α)≤D) (hSmall : newtonAxisJetFactor 3 s*D≤1/2)
    {g : PhysicalSheetCenter→ℝ} (hg : ContDiff ℝ 3 g)
    (hgDeck : ∀ z, g (z+physicalSheetPhaseDeck)=g z) (μ : ℝ)
    (L : PhysicalSheetInput→LiftState) (k : ℤ)
    (hX : ∀ p, L (p+(0,1))=L p+((k:ℝ),0,0))
    (hΘ : ∀ p, L (p+(physicalSheetPhaseDeck,0))=L p+(0,1,0)) :
    Semiconj (Y.physicalQuotientNormalization hs hd hReal hRoom hSmall hg hgDeck μ)
      (quotientPhysicalLift (Y.frozenNormalizedLift hs hd hRoom L g μ))
      (quotientPhysicalLift (barrierFixedMap (μ,Y.criticalAngleParameter) (physicalSheetMap L))) := by
  let φ := Y.phaseHomeomorph hs hd hRoom
  let a := (μ,Y.criticalAngleParameter)
  let A := Y.normalizedToPhysicalLift hs hd hRoom g μ
  let B := Y.physicalToNormalizedLift hs hd hRoom g μ
  let F := Y.frozenNormalizedLift hs hd hRoom L g μ
  let U := physicalSheetMap L
  let G := barrierFixedMap a U
  have hΘ' := physicalSheetMap_phase_unit_of_lift hΘ
  have hFD := Y.frozenNormalizedLift_exact_deck hs hd hRoom L g k μ hgDeck hX hΘ'
  obtain ⟨_,_,hAD,_,_,hRight⟩ := Y.actual_physical_coordinate_maps hs hd hReal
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
  exact quotientPhysicalLift_conjugacy hAD hFD hGD hConj

#print axioms Homeomorph.trapCore_frontier_contact_semiconj
#print axioms physicalQuotientNormalization_semiconj

end NewtonLimitState.AnalyticRead
end CoupledNewtonData
end
end BasinCrisis
