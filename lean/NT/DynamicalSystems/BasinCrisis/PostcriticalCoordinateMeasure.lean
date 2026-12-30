import NT.DynamicalSystems.BasinCrisis.ActualPostcriticalLowCapture
import NT.DynamicalSystems.BasinCrisis.LiftProjectionVolume
import Mathlib.MeasureTheory.Function.Jacobian

namespace BasinCrisis

open Set Function MeasureTheory Filter
open scoped Topology ENNReal
noncomputable section

local instance : Fact ((0:ℝ)<1) := ⟨zero_lt_one⟩

theorem liftProjection_null_of_null_preimage {E : Set State} (hE : MeasurableSet E)
    (h0 : (volume : Measure LiftState) (liftProjection ⁻¹' E)=0) :
    (volume : Measure State) E=0 := by
  let boxSet : Set LiftState := Ioc (0:ℝ) 1 ×ˢ (Ioc (0:ℝ) 1 ×ˢ univ)
  have h₁ := AddCircle.measurePreserving_mk (1:ℝ) (0:ℝ)
  have h₂ : MeasurePreserving (id : ℝ→ℝ) volume volume := MeasurePreserving.id _
  have h := h₁.prod (h₁.prod h₂)
  have hTile : ((volume : Measure LiftState).restrict boxSet)=
      ((volume : Measure ℝ).restrict (Ioc (0:ℝ) 1)).prod
        (((volume : Measure ℝ).restrict (Ioc (0:ℝ) 1)).prod (volume : Measure ℝ)) := by
    change ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))).restrict boxSet=_
    unfold boxSet
    rw [←Measure.prod_restrict,←Measure.prod_restrict,Measure.restrict_univ]
  have hP : MeasurePreserving liftProjection ((volume : Measure LiftState).restrict boxSet)
      (volume : Measure State) := by
    rw [hTile]
    simpa only [zero_add] using h
  have he := hP.measure_preimage hE.nullMeasurableSet
  rw [Measure.restrict_apply (hP.measurable hE)] at he
  exact he.symm.trans (measure_mono_null inter_subset_left h0)

theorem quotientPhysicalLift_leftInverse
    {A B : LiftState→LiftState} {degreeA degreeB : ℤ}
    (hA : ExactPhysicalDeck A degreeA) (hB : ExactPhysicalDeck B degreeB)
    (hInv : LeftInverse B A) :
    LeftInverse (quotientPhysicalLift B) (quotientPhysicalLift A) := by
  intro s
  obtain ⟨p,rfl⟩ := liftProjection_openQuotient.surjective s
  rw [← quotientPhysicalLift_semiconj hA p,← quotientPhysicalLift_semiconj hB (A p),hInv]

/-- A smooth change of three real coordinates descends to a map
whose inverse transports volume-null exceptional sets. No
invariance of volume under the coordinate change is needed. -/
theorem quotientPhysicalLift_inverse_quasiMeasurePreserving
    {A B : LiftState→LiftState} {degreeA degreeB : ℤ}
    (_hA : ExactPhysicalDeck A degreeA) (hB : ExactPhysicalDeck B degreeB)
    (hAc : Differentiable ℝ A) (hBc : Continuous B)
    (hInv : LeftInverse B A) (hInv' : RightInverse B A) :
    Measure.QuasiMeasurePreserving (quotientPhysicalLift B) (volume : Measure State) volume := by
  have hBq := (quotientPhysicalLift_continuous hBc hB).measurable
  refine ⟨hBq, Measure.AbsolutelyContinuous.mk (fun E hE h0 => ?_)⟩
  rw [Measure.map_apply hBq hE]
  apply liftProjection_null_of_null_preimage (hBq hE)
  have hh : liftProjection ⁻¹' ((quotientPhysicalLift B) ⁻¹' E) = A '' (liftProjection ⁻¹' E) := by
    ext q
    change quotientPhysicalLift B (liftProjection q) ∈ E ↔ _
    rw [← quotientPhysicalLift_semiconj hB q]
    constructor
    · intro hq
      exact ⟨B q,hq,hInv' q⟩
    · rintro ⟨p,hp,rfl⟩
      rw [hInv]
      exact hp
  rw [hh]
  letI : (volume : Measure (ℝ×ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  letI : (volume : Measure LiftState).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure (ℝ×ℝ))
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero (volume : Measure LiftState)
    hAc.differentiableOn (liftProjection_preimage_null hE h0)

theorem quotientPhysicalLift_conjugacy
    {A F G : LiftState→LiftState} {a f g : ℤ}
    (hA : ExactPhysicalDeck A a) (hF : ExactPhysicalDeck F f) (hG : ExactPhysicalDeck G g)
    (h : Semiconj A F G) :
    Semiconj (quotientPhysicalLift A) (quotientPhysicalLift F) (quotientPhysicalLift G) := by
  intro s
  obtain ⟨p,rfl⟩ := liftProjection_openQuotient.surjective s
  rw [← quotientPhysicalLift_semiconj hF p,← quotientPhysicalLift_semiconj hA p,
    ← quotientPhysicalLift_semiconj hA (F p),← quotientPhysicalLift_semiconj hG (A p),h p]

theorem quotientPhysicalLift_ae_capture_change_coordinates
    {A B F G : LiftState→LiftState} {a b f g : ℤ}
    (hA : ExactPhysicalDeck A a) (hB : ExactPhysicalDeck B b)
    (hF : ExactPhysicalDeck F f) (hG : ExactPhysicalDeck G g)
    (hAc : Differentiable ℝ A) (hBc : Continuous B)
    (hInv : LeftInverse B A) (hInv' : RightInverse B A) (hConj : Semiconj A F G)
    {W K : Set State} (hW : MeasurableSet W)
    (hCap : ∀ᵐ p ∂((volume : Measure State).restrict W),
      ∃ N : ℕ, ∀ n≥N, ((quotientPhysicalLift F)^[n]) p∈K) :
    ∀ᵐ p ∂((volume : Measure State).restrict (quotientPhysicalLift A '' W)),
      ∃ N : ℕ, ∀ n≥N, ((quotientPhysicalLift G)^[n]) p∈quotientPhysicalLift A '' K := by
  let α := quotientPhysicalLift A
  let β := quotientPhysicalLift B
  have hα : LeftInverse β α := quotientPhysicalLift_leftInverse hA hB hInv
  have hβ : RightInverse β α := quotientPhysicalLift_leftInverse hB hA hInv'
  have he : α '' W=β ⁻¹' W := by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      change β (α q)∈W
      rwa [hα q]
    · intro hp
      exact ⟨β p,hp,hβ p⟩
  have hBq := quotientPhysicalLift_inverse_quasiMeasurePreserving hA hB hAc hBc hInv hInv'
  have hMeas : MeasurableSet (α '' W) := by rw [he]; exact hBq.measurable hW
  apply (ae_restrict_iff' hMeas).2
  have ht := hBq.ae ((ae_restrict_iff' hW).1 hCap)
  have hC := quotientPhysicalLift_conjugacy hA hF hG hConj
  filter_upwards [ht] with p hp hpW
  have hpW' : β p∈W := by rw [he] at hpW; exact hpW
  obtain ⟨N,hN⟩ := hp hpW'
  refine ⟨N,fun n hn => ⟨((quotientPhysicalLift F)^[n]) (β p),hN n hn,?_⟩⟩
  exact ((hC.iterate_right n) (β p)).trans (congrArg ((quotientPhysicalLift G)^[n]) (hβ p))

#print axioms quotientPhysicalLift_inverse_quasiMeasurePreserving
#print axioms quotientPhysicalLift_ae_capture_change_coordinates

end
end BasinCrisis
