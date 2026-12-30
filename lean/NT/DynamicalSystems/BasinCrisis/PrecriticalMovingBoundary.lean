import NT.DynamicalSystems.BasinCrisis.CriticalMovingContact

namespace BasinCrisis

open Set Filter Function
open scoped Topology
noncomputable section

theorem movingUpperBand_disjoint_lowBand {l : ℝ→ℝ} (hl : Periodic l 1)
    (hℓ : ∀ θ, |l θ|≤1/2) : Disjoint (movingUpperBand l) lowBand := by
  apply disjoint_left.mpr
  intro p hp hpl
  obtain ⟨⟨x,θ,z⟩,rfl⟩ := liftProjection_openQuotient.surjective p
  have hh := quotientPhysicalLift_semiconj (movingBarrierShift_exactDeck hl) (x,θ,z)
  have hp₀ : 0≤(movingBarrierShiftQuotient l (liftProjection (x,θ,z))).2.2 := hp.1
  change liftProjection (barrierShift (movingBarrierGraph l) (x,θ,z))=
    movingBarrierShiftQuotient l (liftProjection (x,θ,z)) at hh
  rw [←hh] at hp₀
  change 0≤z-movingBarrierGraph l (x,θ) at hp₀
  have hgraph : |movingBarrierGraph l (x,θ)|≤1/2 := by
    rw [movingBarrierGraph,abs_mul]
    exact (mul_le_mul (movingBarrierProfile_abs_global _) (hℓ θ) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hzl : z≤lowTop := hpl.2
  norm_num [lowTop] at hzl
  linarith only [hp₀,hzl,(abs_le.mp hgraph).1]

theorem postcriticalOuterMargins_low_strict
    {L : LiftState→LiftState} {degree : ℤ} (hL : ExactPhysicalDeck L degree)
    {r d : ℝ} (M : PostcriticalOuterMargins L r d) :
    MapsTo (quotientPhysicalLift L) lowBand (openSlab bottom lowTop) := by
  intro p hp
  obtain ⟨q,rfl⟩ := liftProjection_openQuotient.surjective p
  rw [← quotientPhysicalLift_semiconj hL]
  exact M.low_inward q hp

set_option maxHeartbeats 1450000 in
/-- The two actual precritical entries bracket a point of the
upper basin frontier at every phase, within the explicit outer
square-root radius of the critical circle. -/
theorem precritical_quotient_basin_boundary
    {L : LiftState→LiftState} {degree : ℤ} (hL : ExactPhysicalDeck L degree) (hC : Continuous L)
    {r d c C m M dOut : ℝ} (hr : 0 < r) (hr₁ : r≤1) (hOut : PostcriticalOuterMargins L r dOut)
    (hdOut : 0<dOut) (hAxis : ∀ θ z, z∈Icc (-2:ℝ) 2 → (L (0,θ,z)).1=0)
    {l : ℝ→ℝ} (hl : Periodic l 1) (hls : ContDiff ℝ 2 l) (hℓ : ∀ θ, |l θ|≤1/2)
    (hBracket : PrecriticalCenterBrackets (centreLiftStep L) r d c C m M)
    (hB : Real.sqrt (4*M/c)*Real.sqrt d≤highTop)
    (hUpper : ∀ x θ z, z∈Icc 0 highTop →
      shiftedFeedbackHeight L (movingBarrierGraph l) x θ z∈Ioo 0 highTop) :
    let A := Real.sqrt (m/C)*Real.sqrt d
    let B := Real.sqrt (4*M/c)*Real.sqrt d
    let F := quotientPhysicalLift L
    ∀ θ : Circle, ∃ z∈Icc (-B) (-A),
      (0,θ,z)∈frontier (Enters F (movingUpperBand l)) ∧ dist ((0,θ,z):State) (contact θ)≤B := by
  dsimp only
  let A := Real.sqrt (m/C)*Real.sqrt d
  let B := Real.sqrt (4*M/c)*Real.sqrt d
  let F := quotientPhysicalLift L
  let W := movingUpperBand l
  let U := movingUpperOpen l
  have hF := quotientPhysicalLift_continuous hC hL
  have hUp : MapsTo F W U := movingUpperBand_map_of_height hL hl hUpper
  have hLow := postcriticalOuterMargins_low_strict hL hOut
  have hUpOpen : IsOpen (Enters F W) := by
    rw [enters_eq_of_strict_inward (movingUpperOpen_subset l) hUp]
    exact enters_open_of_open hF (movingUpperOpen_isOpen hl hls)
  have hLowOpen : IsOpen (Enters F lowBand) := by
    have he : Enters F lowBand=Enters F (openSlab bottom lowTop) :=
      enters_eq_of_strict_inward (openSlab_subset _ _) hLow
    rw [he]
    exact enters_open_of_open hF (openSlab_isOpen _ _)
  have hDis := enters_disjoint (movingUpperBand_disjoint_lowBand hl hℓ)
    (fun _ hp => movingUpperOpen_subset l (hUp hp)) (fun _ hp => openSlab_subset _ _ (hLow hp))
  have hEntries := precritical_centre_brackets_enter_both_bands hL hr hr₁ hOut hdOut hAxis hl hBracket hB
  have ⟨hA,hAB,_⟩ := hBracket.1
  intro θ
  obtain ⟨t,_,rfl⟩ := AddCircle.eq_coe_Ico θ
  let γ (z : ℝ) : State := (0,(t:Circle),z)
  have hγ : Continuous γ := by unfold γ; fun_prop
  have hEntry₁ : γ (-B)∈Enters F lowBand := by
    simpa only [γ,← AddCircle.coe_zero] using (hEntries t).2
  have hEntry₂ : γ (-A)∈Enters F W := by
    simpa only [γ,← AddCircle.coe_zero] using (hEntries t).1
  obtain ⟨z,hz,hfront⟩ := frontier_on_basin_bracket γ (neg_le_neg hAB.le) hγ.continuousOn
    hUpOpen hLowOpen hDis hEntry₁ hEntry₂
  refine ⟨z,hz,hfront,?_⟩
  change max (dist (0:Circle) 0) (max (dist (t:Circle) (t:Circle)) (dist z 0))≤B
  have hz₀ : z≤0 := hz.2.trans (neg_nonpos.mpr hA.le)
  rw [dist_self,dist_self,Real.dist_eq,sub_zero,abs_of_nonpos hz₀,
    max_eq_right (neg_nonneg.mpr hz₀),max_eq_right (neg_nonneg.mpr hz₀)]
  exact neg_le.mp hz.1

#print axioms precritical_quotient_basin_boundary

end
end BasinCrisis
