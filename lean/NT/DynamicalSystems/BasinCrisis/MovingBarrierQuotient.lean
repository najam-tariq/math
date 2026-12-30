import NT.DynamicalSystems.BasinCrisis.ActualPostcriticalPhysicalCoordinates

namespace BasinCrisis

open Set Function
open scoped Topology
noncomputable section

private theorem movingBarrierGraph_axis_zero (l : ℝ→ℝ) (θ : ℝ) :
    movingBarrierGraph l (0,θ)=0 := by simp [movingBarrierGraph,movingBarrierProfile_zero]

private theorem movingBarrierGraph_horizontal_shift (l : ℝ→ℝ) (x θ : ℝ) :
    movingBarrierGraph l (x+1,θ)=movingBarrierGraph l (x,θ) := by
  simp only [movingBarrierGraph,movingBarrierProfile_periodic x]

private theorem movingBarrierGraph_phase_shift {l : ℝ→ℝ} (hl : Periodic l 1) (x θ : ℝ) :
    movingBarrierGraph l (x,θ+1)=movingBarrierGraph l (x,θ) := by
  simp only [movingBarrierGraph,hl θ]

theorem movingBarrierShift_exactDeck {l : ℝ→ℝ} (hl : Periodic l 1) :
    ExactPhysicalDeck (barrierShift (movingBarrierGraph l)) 1 := by
  apply exactPhysicalDeck_of_unit_shifts
  · rintro ⟨x,θ,z⟩
    simp [barrierShift,Prod.mk_add_mk,movingBarrierGraph_horizontal_shift]
  · rintro ⟨x,θ,z⟩
    simp [barrierShift,Prod.mk_add_mk,movingBarrierGraph_phase_shift hl]

theorem movingBarrierUnshift_exactDeck {l : ℝ→ℝ} (hl : Periodic l 1) :
    ExactPhysicalDeck (barrierUnshift (movingBarrierGraph l)) 1 := by
  apply exactPhysicalDeck_of_unit_shifts
  · rintro ⟨x,θ,z⟩
    simp [barrierUnshift,Prod.mk_add_mk,movingBarrierGraph_horizontal_shift]
  · rintro ⟨x,θ,z⟩
    simp [barrierUnshift,Prod.mk_add_mk,movingBarrierGraph_phase_shift hl]

/-- Descended coordinate changes for the actual moving barrier. -/
def movingBarrierShiftQuotient (l : ℝ→ℝ) : State→State :=
  quotientPhysicalLift (barrierShift (movingBarrierGraph l))

def movingBarrierUnshiftQuotient (l : ℝ→ℝ) : State→State :=
  quotientPhysicalLift (barrierUnshift (movingBarrierGraph l))

theorem movingBarrierQuotient_left {l : ℝ→ℝ} (hl : Periodic l 1) :
    LeftInverse (movingBarrierShiftQuotient l) (movingBarrierUnshiftQuotient l) :=
  quotientPhysicalLift_leftInverse (movingBarrierUnshift_exactDeck hl) (movingBarrierShift_exactDeck hl)
    (fun p => by simp [barrierUnshift,barrierShift])

theorem movingBarrierQuotient_right {l : ℝ→ℝ} (hl : Periodic l 1) :
    RightInverse (movingBarrierShiftQuotient l) (movingBarrierUnshiftQuotient l) :=
  quotientPhysicalLift_leftInverse (movingBarrierShift_exactDeck hl) (movingBarrierUnshift_exactDeck hl)
    (fun p => by simp [barrierUnshift,barrierShift])

theorem movingBarrierShiftQuotient_continuous {l : ℝ→ℝ} (hl : Periodic l 1) (hc : ContDiff ℝ 2 l) :
    Continuous (movingBarrierShiftQuotient l) :=
  quotientPhysicalLift_continuous (barrierShift_contDiff (movingBarrierGraph_contDiff hc)).continuous
    (movingBarrierShift_exactDeck hl)

theorem movingBarrierUnshiftQuotient_continuous {l : ℝ→ℝ} (hl : Periodic l 1) (hc : ContDiff ℝ 2 l) :
    Continuous (movingBarrierUnshiftQuotient l) :=
  quotientPhysicalLift_continuous (barrierUnshift_contDiff (movingBarrierGraph_contDiff hc)).continuous
    (movingBarrierUnshift_exactDeck hl)

def movingUpperBand (l : ℝ→ℝ) : Set State := (movingBarrierShiftQuotient l) ⁻¹' upperBand
def movingUpperOpen (l : ℝ→ℝ) : Set State := (movingBarrierShiftQuotient l) ⁻¹' openSlab 0 highTop

theorem movingUpperOpen_subset (l : ℝ→ℝ) : movingUpperOpen l⊆movingUpperBand l :=
  preimage_mono (openSlab_subset _ _)

theorem movingUpperOpen_isOpen {l : ℝ→ℝ} (hl : Periodic l 1) (hc : ContDiff ℝ 2 l) :
    IsOpen (movingUpperOpen l) :=
  (openSlab_isOpen _ _).preimage (movingBarrierShiftQuotient_continuous hl hc)

theorem movingUpperBand_compact {l : ℝ→ℝ} (hl : Periodic l 1) (hc : ContDiff ℝ 2 l) :
    IsCompact (movingUpperBand l) := by
  have hEq : movingUpperBand l=movingBarrierUnshiftQuotient l '' upperBand := by
    ext p
    change movingBarrierShiftQuotient l p∈upperBand ↔ _
    constructor
    · intro hp
      exact ⟨movingBarrierShiftQuotient l p,hp,movingBarrierQuotient_right hl p⟩
    · rintro ⟨q,hq,rfl⟩
      rwa [movingBarrierQuotient_left hl q]
  rw [hEq]
  exact (slab_compact 0 highTop).image (movingBarrierUnshiftQuotient_continuous hl hc)

theorem movingBarrierShift_axis {l : ℝ→ℝ} (hl : Periodic l 1) (θ : Circle) (z : ℝ) :
    movingBarrierShiftQuotient l (0,θ,z)=(0,θ,z) := by
  obtain ⟨t,_,ht⟩ := AddCircle.eq_coe_Ico θ
  have e : liftProjection (0,t,z)=(0,θ,z) := by
    change (((0:ℝ):Circle),(t:Circle),z)=(0,θ,z)
    rw [AddCircle.coe_zero,ht]
  rw [←e]
  change quotientPhysicalLift (barrierShift (movingBarrierGraph l)) (liftProjection (0,t,z))=_
  rw [← quotientPhysicalLift_semiconj (movingBarrierShift_exactDeck hl)]
  simp only [barrierShift,movingBarrierGraph_axis_zero,sub_zero]

theorem movingBarrierUnshift_axis {l : ℝ→ℝ} (hl : Periodic l 1) (θ : Circle) (z : ℝ) :
    movingBarrierUnshiftQuotient l (0,θ,z)=(0,θ,z) := by
  have h := movingBarrierQuotient_right hl ((0,θ,z):State)
  rwa [movingBarrierShift_axis hl θ z] at h

/-- The shifted height on the physical quotient agrees with the
real-lift calculation at every representative. -/
theorem movingBarrierQuotient_output_height
    {L : LiftState→LiftState} {degree : ℤ} (hL : ExactPhysicalDeck L degree)
    {l : ℝ→ℝ} (hl : Periodic l 1) (x θ z : ℝ) :
    (movingBarrierShiftQuotient l (quotientPhysicalLift L
      (movingBarrierUnshiftQuotient l (liftProjection (x,θ,z))))).2.2 =
      shiftedFeedbackHeight L (movingBarrierGraph l) x θ z := by
  unfold movingBarrierShiftQuotient movingBarrierUnshiftQuotient
  rw [← quotientPhysicalLift_semiconj (movingBarrierUnshift_exactDeck hl),
    ← quotientPhysicalLift_semiconj hL,
    ← quotientPhysicalLift_semiconj (movingBarrierShift_exactDeck hl)]
  rfl

theorem movingUpperBand_map_of_height
    {L : LiftState→LiftState} {degree : ℤ} (hL : ExactPhysicalDeck L degree)
    {l : ℝ→ℝ} (hl : Periodic l 1) {U : Set ℝ}
    (hU : ∀ x θ z, z∈Icc 0 highTop → shiftedFeedbackHeight L (movingBarrierGraph l) x θ z∈U) :
    MapsTo (quotientPhysicalLift L) (movingUpperBand l)
      {p | (movingBarrierShiftQuotient l p).2.2∈U} := by
  intro p hp
  obtain ⟨⟨x,θ,z⟩,he⟩ := liftProjection_openQuotient.surjective (movingBarrierShiftQuotient l p)
  have hInv : movingBarrierUnshiftQuotient l (liftProjection (x,θ,z))=p := by
    rw [he,movingBarrierQuotient_right hl p]
  have hz : z∈Icc 0 highTop := by
    change (liftProjection (x,θ,z)).2.2∈Icc 0 highTop
    rw [he]
    exact hp
  change (movingBarrierShiftQuotient l (quotientPhysicalLift L p)).2.2∈U
  rw [← hInv,movingBarrierQuotient_output_height hL hl]
  exact hU x θ z hz

#print axioms movingBarrierQuotient_output_height
#print axioms movingUpperBand_map_of_height
#print axioms movingUpperBand_compact

end
end BasinCrisis
