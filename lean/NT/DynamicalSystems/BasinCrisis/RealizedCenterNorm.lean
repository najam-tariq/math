import NT.DynamicalSystems.BasinCrisis.PrecriticalCenterNeighborhood

namespace BasinCrisis

open Real Set Function Filter MeasureTheory
open scoped Topology

noncomputable section

/-- The full lifted derivative restricted to the actual center
graph at a given initial lift. No projection is used here. -/
def RealizedBandCenterLaw.liftOperator {L : LiftState→LiftState} {F : State→State} {lo hi : ℝ}
    {hIn : MapsTo F (physicalWindow lo hi) (physicalWindow lo hi)}
    (D : RealizedBandCenterLaw L F lo hi hIn)
    (p : LiftState) (hp : p.2.2∈Icc lo hi) (n : ℕ) : CenterVector→L[ℝ] LiftState :=
  (fderiv ℝ (L^[n]) p).comp ((D.slope ⟨liftProjection p,hp⟩).prod (ContinuousLinearMap.id ℝ CenterVector))

/-- The graph parametrizations at both ends are isometric in
the product max norm, so the coordinate product and the true
restricted derivative have the same operator norm. -/
theorem realized_center_operator_norm {L : LiftState→LiftState} {F : State→State} {lo hi : ℝ}
    {hIn : MapsTo F (physicalWindow lo hi) (physicalWindow lo hi)}
    (D : RealizedBandCenterLaw L F lo hi hIn) (p : LiftState) (hp : p.2.2∈Icc lo hi) (n : ℕ) :
    ‖D.liftOperator p hp n‖ =
      ‖centerBlockProduct (bandDynamics F lo hi hIn) D.field n ⟨liftProjection p,hp⟩‖ := by
  let x : BandState lo hi := ⟨liftProjection p,hp⟩
  let G := bandDynamics F lo hi hIn
  let T := D.liftOperator p hp n
  let C := centerBlockProduct G D.field n x
  have hs : ‖D.slope ((G^[n]) x)‖≤1 :=
    (D.slope.norm_coe_le_norm _).trans D.slope_norm
  have h (v : CenterVector) : ‖T v‖=‖C v‖ := by
    change ‖fderiv ℝ (L^[n]) p (D.slope x v,v)‖=_
    rw [D.realizes p hp n v]
    exact centerGraphCoordinates_isometry _ hs _
  exact le_antisymm
    (T.opNorm_le_bound (norm_nonneg C) fun v => (h v).trans_le (C.le_opNorm v))
    (C.opNorm_le_bound (norm_nonneg T) fun v => (h v).symm.trans_le (T.le_opNorm v))

theorem NegativeRealizedCenter.lift_operator_rate {L : LiftState→LiftState} {F : State→State}
    {hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop)}
    {δ ε η : ℝ} (h : NegativeRealizedCenter L F hIn δ ε η) :
    ∃ D : RealizedBandCenterLaw L F 0 highTop hIn, ∃ rate : ℝ,
      rate < -(min (δ^2/16) (ε^2*η))/2 ∧
      ∀ᵐ x ∂(D.law : Measure (BandState 0 highTop)),
        ∀ (p : LiftState) (hp : p.2.2∈Icc 0 highTop), liftProjection p=x.val →
          Tendsto (fun n => log ‖D.liftOperator p hp n‖/(n:ℝ)) atTop (𝓝 rate) := by
  obtain ⟨D,rate,hr,hRate⟩ := h
  refine ⟨D,rate,hr,?_⟩
  filter_upwards [hRate] with x hx
  intro p hp hp'
  have he : (⟨liftProjection p,hp⟩ : BandState 0 highTop)=x := Subtype.ext hp'
  simp_rw [realized_center_operator_norm,he]
  exact hx

#print axioms realized_center_operator_norm
#print axioms NegativeRealizedCenter.lift_operator_rate

end
end BasinCrisis
