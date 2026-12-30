import NT.DynamicalSystems.BasinCrisis.ActualNormalizedCenterFold

namespace BasinCrisis
namespace CoupledNewtonData
namespace NewtonLimitState.AnalyticRead

open Set Function
noncomputable section

variable {s α D : ℝ} {x : NewtonLimitState s}

/-- The horizontal deck law survives the normalization on every
parameter fibre, not just the frozen critical fibre. -/
theorem normalizedPhysicalChart_horizontal_deck_at_parameters (Y : x.AnalyticRead)
    (hs : 0<s) (hd : D<1) (hRoom : dist x (newtonActiveSeed s α)≤D)
    (L : PhysicalSheetInput→LiftState) (g : PhysicalSheetCenter→ℝ) (k : ℤ)
    (hL : ∀ p : PhysicalSheetInput, L (p+(0,1))=L p+((k:ℝ),0,0)) (p : PhysicalSheetInput) :
    Y.normalizedPhysicalChart hs hd hRoom L g (p+(0,1))=
      Y.normalizedPhysicalChart hs hd hRoom L g p+(0,(k:ℝ)) := by
  let φ := Y.phaseHomeomorph hs hd hRoom
  let P := phaseHeightPack φ Y.criticalHeight Y.criticalLogScale
  let Q := phaseHeightUnpack φ Y.criticalHeight Y.criticalLogScale
  let Z := sheetZeroCoords g
  let J := sheetGraphCoords g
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
  change Q (Z (physicalSheetMap L (J (P (p+(0,1)))))) =
    Q (Z (physicalSheetMap L (J (P p))))+(0,(k:ℝ))
  rw [ep,ej,eF,ez,eq]

/-- A strict height margin on one fundamental interval extends to
the whole precritical lift at the same parameter pair. -/
theorem normalized_precritical_margin_all_horizontal_lifts (Y : x.AnalyticRead)
    (hs : 0<s) (hd : D<1) (hRoom : dist x (newtonActiveSeed s α)≤D)
    (L : PhysicalSheetInput→LiftState) (g : PhysicalSheetCenter→ℝ) (k : ℤ)
    (hL : ∀ p : PhysicalSheetInput, L (p+(0,1))=L p+((k:ℝ),0,0))
    (l : ℝ→ℝ) (μ ν m H : ℝ) :
    let G := shiftedPhysicalHeight (Y.normalizedPhysicalChart hs hd hRoom L g) (movingBarrierGraph l) μ ν
    (∀ z θ w, |z|≤1/2 → w∈Icc 0 H → m≤G z θ w ∧ G z θ w∈Ioo 0 H) →
    ∀ z θ w, w∈Icc 0 H → m≤G z θ w ∧ G z θ w∈Ioo 0 H := by
  dsimp only
  intro h z θ w hw
  let T := Y.normalizedPhysicalChart hs hd hRoom L g
  let F := barrierFixedMap (μ,ν) T
  let G := fun z => shiftedPhysicalHeight T (movingBarrierGraph l) μ ν z θ w
  have hF (q : BarrierRealState) : F (q+(1,0,0))=F q+((k:ℝ),0,0) := by
    have e : barrierFixedInput (μ,ν) (q+(1,0,0))=barrierFixedInput (μ,ν) q+(0,1) := by
      rcases q with ⟨u,v,w⟩
      simp [barrierFixedInput,Prod.mk_add_mk]
    have hT (p : PhysicalSheetInput) : T (p+(0,1))=T p+(0,(k:ℝ)) :=
      Y.normalizedPhysicalChart_horizontal_deck_at_parameters hs hd hRoom L g k hL p
    unfold F barrierFixedMap
    simp only [Function.comp_apply,e,hT]
    rcases T (barrierFixedInput (μ,ν) q) with ⟨⟨⟨a,b⟩,c⟩,d⟩
    simp [barrierFixedOutput,Prod.mk_add_mk]
  have hper : Periodic G 1 := shiftedFeedbackHeight_horizontal_periodic hF l θ w
  let j := ⌊z+(1/2:ℝ)⌋
  let y := z-(j:ℝ)
  have hy : |y|≤1/2 := by
    have e : y=Int.fract (z+(1/2:ℝ))-1/2 := by unfold y j Int.fract; ring
    rw [e,abs_le]
    exact ⟨by linarith [Int.fract_nonneg (z+(1/2:ℝ))],by linarith [Int.fract_lt_one (z+(1/2:ℝ))]⟩
  have he : G z=G y := by
    have hh := hper.int_mul j y
    change G (y+(j:ℝ)*1)=G y at hh
    simpa only [mul_one,y,sub_add_cancel] using hh
  change m≤G z ∧ G z∈Ioo 0 H
  rw [he]
  exact h y θ w hy hw

#print axioms normalizedPhysicalChart_horizontal_deck_at_parameters
#print axioms normalized_precritical_margin_all_horizontal_lifts

end
end NewtonLimitState.AnalyticRead
end CoupledNewtonData
end BasinCrisis
