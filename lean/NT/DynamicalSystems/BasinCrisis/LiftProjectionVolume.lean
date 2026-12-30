import NT.DynamicalSystems.BasinCrisis.PhysicalBasinMeasurable

namespace BasinCrisis

open Real Set Function MeasureTheory
open scoped Topology ENNReal BasinCrisis

noncomputable section

private def unitLiftTile (j k : ℤ) : Set LiftState :=
  Ioc (j:ℝ) ((j:ℝ)+1) ×ˢ (Ioc (k:ℝ) ((k:ℝ)+1) ×ˢ univ)

private theorem liftProjection_preserves_on_tile (j k : ℤ) :
    MeasurePreserving liftProjection ((volume : Measure LiftState).restrict (unitLiftTile j k))
      (volume : Measure State) := by
  letI : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩
  have h₁ := AddCircle.measurePreserving_mk (1:ℝ) (j:ℝ)
  have h₂ := AddCircle.measurePreserving_mk (1:ℝ) (k:ℝ)
  have h₃ : MeasurePreserving (id : ℝ→ℝ) volume volume := MeasurePreserving.id _
  have h := h₁.prod (h₂.prod h₃)
  have hTile : ((volume : Measure LiftState).restrict (unitLiftTile j k))=
      ((volume : Measure ℝ).restrict (Ioc (j:ℝ) ((j:ℝ)+1))).prod
        (((volume : Measure ℝ).restrict (Ioc (k:ℝ) ((k:ℝ)+1))).prod (volume : Measure ℝ)) := by
    change ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))).restrict
      (unitLiftTile j k)=_
    rw [unitLiftTile,←Measure.prod_restrict,←Measure.prod_restrict,Measure.restrict_univ]
  rw [hTile]
  exact h

private theorem unitLiftTile_cover : (⋃ jk : ℤ×ℤ, unitLiftTile jk.1 jk.2)=univ := by
  apply eq_univ_of_forall
  intro p
  let j := ⌈p.1⌉-1
  let k := ⌈p.2.1⌉-1
  refine mem_iUnion.mpr ⟨(j,k),⟨?_,?_,mem_univ _⟩⟩
  · change ((⌈p.1⌉-1:ℤ):ℝ)<p.1 ∧ p.1≤((⌈p.1⌉-1:ℤ):ℝ)+1
    push_cast
    constructor
    · linarith only [Int.ceil_lt_add_one p.1]
    · linarith only [Int.le_ceil p.1]
  · change ((⌈p.2.1⌉-1:ℤ):ℝ)<p.2.1 ∧ p.2.1≤((⌈p.2.1⌉-1:ℤ):ℝ)+1
    push_cast
    constructor
    · linarith only [Int.ceil_lt_add_one p.2.1]
    · linarith only [Int.le_ceil p.2.1]

/-- The two circle quotients preserve null preimages, by
applying measure preservation on every product tile. -/
theorem liftProjection_preimage_null {E : Set State} (hE : MeasurableSet E)
    (h0 : (volume : Measure State) E=0) :
    (volume : Measure LiftState) (liftProjection ⁻¹' E)=0 := by
  let P := liftProjection ⁻¹' E
  have hMeas : MeasurableSet P := (liftProjection_preserves_on_tile 0 0).measurable hE
  have hCover : (⋃ jk : ℤ×ℤ, P ∩ unitLiftTile jk.1 jk.2)=P := by
    rw [←inter_iUnion,unitLiftTile_cover,inter_univ]
  change (volume : Measure LiftState) P=0
  rw [←hCover]
  apply measure_iUnion_null
  intro jk
  have h := (liftProjection_preserves_on_tile jk.1 jk.2).measure_preimage hE.nullMeasurableSet
  change ((volume : Measure LiftState).restrict (unitLiftTile jk.1 jk.2)) P=volume E at h
  rwa [Measure.restrict_apply hMeas,h0] at h

theorem physical_volume_pos_of_lift {E : Set State} (hE : MeasurableSet E)
    (hPos : 0<(volume : Measure LiftState) (liftProjection ⁻¹' E)) :
    0<(volume : Measure State) E :=
  pos_iff_ne_zero.mpr (fun he => hPos.ne' (liftProjection_preimage_null hE he))

#print axioms liftProjection_preimage_null
#print axioms physical_volume_pos_of_lift

end
end BasinCrisis
