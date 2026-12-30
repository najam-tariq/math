import NT.DynamicalSystems.BasinCrisis.ActualNormalizedCriticalTrapping
import NT.DynamicalSystems.BasinCrisis.MovingBarrierFullLiftTrapping

namespace BasinCrisis
namespace CoupledNewtonData
namespace NewtonLimitState.AnalyticRead

open Function Set
noncomputable section

variable {s α D : ℝ} {x : NewtonLimitState s}

theorem normalizedBarrierMap_horizontal_deck (Y : x.AnalyticRead)
    (hs : 0 < s) (hd : D < 1) (hRoom : dist x (newtonActiveSeed s α) ≤ D)
    (L : PhysicalSheetInput→LiftState) (g : PhysicalSheetCenter→ℝ) (k : ℤ)
    (hL : ∀ p : PhysicalSheetInput, L (p+(0,1))=L p+((k:ℝ),0,0)) (z : BarrierRealState) :
    Y.normalizedBarrierMap hs hd hRoom L g (z+(1,0,0))=
      Y.normalizedBarrierMap hs hd hRoom L g z+((k:ℝ),0,0) := by
  let φ := Y.phaseHomeomorph hs hd hRoom
  let P := phaseHeightPack φ Y.criticalHeight Y.criticalLogScale
  let Q := phaseHeightUnpack φ Y.criticalHeight Y.criticalLogScale
  let Z := sheetZeroCoords g
  let J := sheetGraphCoords g
  let a := (x.2.2.2.1.re,x.2.2.2.2.re)
  have ep (q : PhysicalSheetInput) (d : ℝ) : P (q+(0,d))=P q+(0,d) := by
    rcases q with ⟨q,x⟩
    simp only [P,phaseHeightPack,Prod.mk_add_mk,add_zero]
  have eq (q : PhysicalSheetInput) (d : ℝ) : Q (q+(0,d))=Q q+(0,d) := by
    rcases q with ⟨q,x⟩
    simp only [Q,phaseHeightUnpack,Prod.mk_add_mk,add_zero]
  have ej (q : PhysicalSheetInput) (d : ℝ) : J (q+(0,d))=J q+(0,d) := by
    rcases q with ⟨q,x⟩
    simp only [J,sheetGraphCoords,Prod.mk_add_mk,add_zero]
    congr 1
    ring
  have ez (q : PhysicalSheetInput) (d : ℝ) : Z (q+(0,d))=Z q+(0,d) := by
    rcases q with ⟨q,x⟩
    simp only [Z,sheetZeroCoords,Prod.mk_add_mk,add_zero]
    congr 1
    ring
  have eF (q : PhysicalSheetInput) :
      physicalSheetMap L (q+(0,1))=physicalSheetMap L q+(0,(k:ℝ)) := by
    rcases q with ⟨q,x⟩
    unfold physicalSheetMap physicalSheetForwardCenter
    rw [hL]
    simp [Prod.mk_add_mk]
  have ei : barrierFixedInput a (z+(1,0,0))=barrierFixedInput a z+(0,1) := by
    rcases z with ⟨u,v,w⟩
    simp [barrierFixedInput,Prod.mk_add_mk]
  change barrierFixedOutput (Q (Z (physicalSheetMap L (J (P (barrierFixedInput a (z+(1,0,0)))))))) =
    barrierFixedOutput (Q (Z (physicalSheetMap L (J (P (barrierFixedInput a z))))))+((k:ℝ),0,0)
  rw [ei,ep,ej,eF,ez,eq]
  rcases Q (Z (physicalSheetMap L (J (P (barrierFixedInput a z))))) with ⟨⟨⟨p,h⟩,c⟩,q⟩
  simp [barrierFixedOutput,Prod.mk_add_mk]

/-- The exact contact is a circle after projecting the horizontal
coordinate: on the lift it occurs at each integer representative
of the horizontal axis, and at no other point of the lower edge. -/
theorem normalizedBarrierMap_trapping_all_horizontal_lifts
    (Y : x.AnalyticRead) (hs : 0 < s) (hd : D < 1) (hRoom : dist x (newtonActiveSeed s α) ≤ D)
    (L : PhysicalSheetInput→LiftState) (g : PhysicalSheetCenter→ℝ) (k : ℤ)
    (hL : ∀ p : PhysicalSheetInput, L (p+(0,1))=L p+((k:ℝ),0,0))
    (l : ℝ→ℝ) {H : ℝ} :
    let G := shiftedFeedbackHeight (Y.normalizedBarrierMap hs hd hRoom L g) (movingBarrierGraph l)
    (∀ z θ w, |z|≤1/2 → w∈Icc 0 H → G z θ w∈Ico 0 H ∧ (G z θ w=0 ↔ z=0 ∧ w=0)) →
    ∀ z θ w, w∈Icc 0 H → G z θ w∈Ico 0 H ∧
      (G z θ w=0 ↔ (∃ j : ℤ, z=(j:ℝ)) ∧ w=0) :=
  shiftedFeedbackHeight_trapping_all_lifts (Y.normalizedBarrierMap_horizontal_deck hs hd hRoom L g k hL) l

#print axioms normalizedBarrierMap_horizontal_deck
#print axioms normalizedBarrierMap_trapping_all_horizontal_lifts

end
end NewtonLimitState.AnalyticRead
end CoupledNewtonData
end BasinCrisis
