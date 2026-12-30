import NT.DynamicalSystems.BasinCrisis.LiftedExpansionCoordinateTransfer
import NT.DynamicalSystems.BasinCrisis.NewtonFourierMovingBarriers
import NT.DynamicalSystems.BasinCrisis.PhysicalBasinContactTransport
import NT.DynamicalSystems.BasinCrisis.MovingBarrierLawTransport
import NT.DynamicalSystems.BasinCrisis.PhysicalSupportInfinite

namespace BasinCrisis
namespace CoupledNewtonData

open Set Filter Function MeasureTheory NewtonLimitState.AnalyticRead
open scoped Topology
noncomputable section

/-- Recurrence and density refer to the actual physical quotient
orbit. Exponential expansion refers to one nonzero tangent of its
original unnormalized lift, at a lift of the same starting point. -/
def PhysicalRecurrentExpandingOrbit (L : LiftState→LiftState) (S : Set State) : Prop :=
  ∃ p∈S, closure (range fun n : ℕ => ((quotientPhysicalLift L)^[n]) p)=S ∧
    (∀ U∈𝓝 p, ∃ᶠ n in atTop, ((quotientPhysicalLift L)^[n]) p∈U) ∧
    (∀ n : ℕ, 0<n → ((quotientPhysicalLift L)^[n]) p≠p) ∧
    ∃ (q v : LiftState) (C Λ : ℝ), liftProjection q=p ∧ v≠0 ∧ 0<C ∧ 1<Λ ∧
      ∀ n : ℕ, Λ^n≤C*‖fderiv ℝ (L^[n]) q v‖

set_option maxHeartbeats 2900000 in
/-- Realize recurrence, density, and exponential growth on the same
physical law. The degree-one inverse chart has a uniform derivative
bound on the lifts of the invariant shifted band. -/
theorem FourierMovingBarrierRead.physical_recurrent_expanding_orbit
    {A : NewtonDeckAmbient} {L : PhysicalSheetInput→LiftState} {k : ℕ}
    {δ ε η α t D w τ ξ : ℝ} {ht : 0<t} {hd : D<1}
    {b0 : ContDiffBump (0:PhysicalSheetSlabCoordinates)} {ν radius e band : ℝ}
    {H : FourierCriticalSheetRead A L k δ ε η α t D w τ ξ ht hd b0 ν}
    (P : FourierMovingBarrierRead H radius e band) (hCost : newtonAxisJetFactor 3 t*D≤1/2)
    (hL : ContDiff ℝ 3 L) (m : ProbabilityMeasure State)
    (μ : ℝ) {Λ a b h : ℝ} :
    let F := H.read.frozenNormalizedLift ht hd H.near_seed L H.sheet.graph μ
    let T := barrierFixedMap (μ,H.read.criticalAngleParameter) (physicalSheetMap L)
    let J := barrierShift (movingBarrierGraph P.slope) ∘ F ∘ barrierUnshift (movingBarrierGraph P.slope)
    let Q := H.read.physicalQuotientNormalization ht hd H.is_real H.near_seed hCost H.sheet.smooth H.sheet_periodic μ
    Continuous (quotientPhysicalLift T) →
    Ergodic (quotientPhysicalLift T) (m : Measure State) →
    (m : Measure State).support.Infinite →
    (m : Measure State).support⊆Q '' movingUpperBand P.slope →
    (∀ x θ z, z∈Icc 0 highTop →
      shiftedFeedbackHeight F (movingBarrierGraph P.slope) x θ z∈Icc 0 highTop) →
    HorizontalConeJetBounds J (liftHeightBand 0 highTop) Λ a b h →
    PhysicalRecurrentExpandingOrbit T (m : Measure State).support := by
  dsimp only
  intro hTc hE hInf hSupport hTrap hCone
  let Y := H.read
  let S := H.sheet
  let l := P.slope
  let U := barrierUnshift (movingBarrierGraph l)
  let V := barrierShift (movingBarrierGraph l)
  let F := Y.frozenNormalizedLift ht hd H.near_seed L S.graph μ
  let T := barrierFixedMap (μ,Y.criticalAngleParameter) (physicalSheetMap L)
  let J := V ∘ F ∘ U
  let N := Y.normalizedToPhysicalLift ht hd H.near_seed S.graph μ
  let W := Y.physicalToNormalizedLift ht hd H.near_seed S.graph μ
  let A' := N ∘ U
  let B' := V ∘ W
  let Q := Y.physicalQuotientNormalization ht hd H.is_real H.near_seed hCost S.smooth H.sheet_periodic μ
  obtain ⟨hNc,hWc,hND,hWD,hLeft,hRight⟩ := Y.actual_physical_coordinate_maps ht hd H.is_real H.near_seed hCost
    S.smooth H.sheet_periodic μ
  have hUc := barrierUnshift_contDiff (movingBarrierGraph_contDiff P.smooth)
  have hVc := barrierShift_contDiff (movingBarrierGraph_contDiff P.smooth)
  have hAc : ContDiff ℝ 2 A' := (hNc.of_le (by norm_num)).comp hUc
  have hBc : ContDiff ℝ 2 B' := hVc.comp (hWc.of_le (by norm_num))
  have hAD : ExactPhysicalDeck A' 1 := by
    simpa only [one_mul] using physicalDeck_comp hND (movingBarrierUnshift_exactDeck P.periodic)
  have hBD : ExactPhysicalDeck B' 1 := by
    simpa only [one_mul] using physicalDeck_comp (movingBarrierShift_exactDeck P.periodic) hWD
  have hUV : LeftInverse U V := fun p => by simp [U,V,barrierShift,barrierUnshift]
  have hVU : LeftInverse V U := fun p => by simp [U,V,barrierShift,barrierUnshift]
  have hBA : LeftInverse B' A' := by
    intro p
    change V (W (N (U p)))=p
    have hh : W (N (U p))=U p := hLeft (U p)
    rw [hh]
    exact hVU p
  have hNF : Semiconj N F T := by
    intro p
    let φ := Y.phaseHomeomorph ht hd H.near_seed
    let E := phaseHeightPack φ Y.criticalHeight Y.criticalLogScale
    let C := phaseHeightUnpack φ Y.criticalHeight Y.criticalLogScale
    let B := sheetZeroCoords S.graph
    let K := sheetGraphCoords S.graph
    let u := (μ,Y.criticalAngleParameter)
    let G := physicalSheetMap L
    have hEq : F=W ∘ T ∘ N := by
      change barrierFixedMap u (C ∘ B ∘ G ∘ K ∘ E)=
        barrierFixedMap u (C ∘ B) ∘ barrierFixedMap u G ∘ barrierFixedMap u (K ∘ E)
      rw [←barrierFixedMap_comp_of_passive u G (K ∘ E) (fun _ => rfl)]
      rw [←barrierFixedMap_comp_of_passive u (C ∘ B) (G ∘ K ∘ E) (fun _ => rfl)]
      rfl
    rw [hEq]
    exact hRight _
  have hA' : Semiconj A' J T := by
    intro p
    change N (U (V (F (U p))))=T (N (U p))
    rw [hUV,hNF]
  have hFd : Differentiable ℝ F :=
    (Y.frozenNormalizedLift_contDiff ht hd H.is_real H.near_seed hCost hL S.smooth μ).differentiable (by norm_num)
  have hJd : Differentiable ℝ J := (hVc.differentiable (by norm_num)).comp
    (hFd.comp (hUc.differentiable (by norm_num)))
  have hTd : Differentiable ℝ T :=
    (barrierFixedMap_contDiff _ (physicalSheetMap_contDiff hL)).differentiable (by norm_num)
  have hIn : MapsTo J (liftHeightBand 0 highTop) (liftHeightBand 0 highTop) := by
    rintro ⟨x,θ,z⟩ hz
    exact hTrap x θ z hz
  obtain ⟨C,hC,hBound⟩ := inverse_coordinate_derivative_bound hAc.continuous hBc hAD hBD 0 highTop
  obtain ⟨p,hp,hDense,hRec⟩ := (ae_ergodic_recurrent_dense_support hTc m hE).exists
  obtain ⟨x,hx,hxp⟩ := hSupport hp
  let xs := movingBarrierShiftQuotient l x
  obtain ⟨q,hq⟩ := liftProjection_openQuotient.surjective xs
  have hqS : q∈liftHeightBand 0 highTop := by
    change q.2.2∈Icc (0:ℝ) highTop
    change xs.2.2∈Icc (0:ℝ) highTop at hx
    rw [←hq] at hx
    exact hx
  have hProj : liftProjection (A' q)=p := by
    change liftProjection (N (U q))=p
    have hN : liftProjection (N (U q))=quotientPhysicalLift N (liftProjection (U q)) :=
      quotientPhysicalLift_semiconj hND (U q)
    have hU : liftProjection (U q)=quotientPhysicalLift U (liftProjection q) :=
      quotientPhysicalLift_semiconj (movingBarrierUnshift_exactDeck P.periodic) q
    rw [hN,hU,hq]
    change Q (movingBarrierUnshiftQuotient l (movingBarrierShiftQuotient l x))=p
    rw [movingBarrierQuotient_right P.periodic]
    exact hxp
  let v := fderiv ℝ A' q ((1,0,0):LiftState)
  have hGrowth : ∀ n : ℕ, Λ^n≤C*‖fderiv ℝ (T^[n]) (A' q) v‖ :=
    iterate_tangent_expansion_through_coordinates hJd hTd (hAc.differentiable (by norm_num))
      (hBc.differentiable (by norm_num)) hBA hA' hIn hqS hBound
      (fun n => hCone.iterated_horizontal_expansion hJd hIn hqS n)
  have hv : v≠0 := by
    intro h
    have hh := hGrowth 0
    rw [h,map_zero,norm_zero,mul_zero,pow_zero] at hh
    norm_num at hh
  exact ⟨p,hp,hDense,hRec,fun n hn => not_periodic_of_dense_infinite_orbit hInf hDense hn,
    A' q,v,C,Λ,hProj,hv,zero_lt_one.trans_le hC,hCone.expander,hGrowth⟩

#print axioms FourierMovingBarrierRead.physical_recurrent_expanding_orbit

end
end CoupledNewtonData
end BasinCrisis
