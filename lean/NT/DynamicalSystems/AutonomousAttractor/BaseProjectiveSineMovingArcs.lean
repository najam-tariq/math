import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveHigherMovingArcs

namespace AutonomousStrange.BaseProjective

open Set
noncomputable section

/-- All levels use the same sine slope and the same implicit
velocity error conversion. -/
theorem implicit_sine_velocity_close (b τ : ℝ) (hb : 24 ≤ b) (hτ : τ∈initialTwistWindow)
    {u : ℝ} (hu : (u:UnitAddCircle)∈firstCritical b τ) {c v : ℝ}
    (hv : Real.pi/4 ≤ |v|) (hc : |c-1| ≤ 19*(b⁻¹)^2)
    (h : |v-BaseSine.slope (u:UnitAddCircle)| ≤ 19*(b⁻¹)^2*(2*Real.pi)) :
    |(-c/v)-(-(BaseSine.slope (u:UnitAddCircle))⁻¹)| ≤ secondHigherVelocityError b := by
  let s := BaseSine.slope (u:UnitAddCircle)
  have hs : Real.pi/2 ≤ |s| := firstCritical_explicit_phase_slope b τ hb hτ hu
  have hcos := circleTest_bounded false (u:UnitAddCircle)
  change |BaseSine.cosine (u:UnitAddCircle)| ≤ 1 at hcos
  have hs' : |s| ≤ 2*Real.pi := by
    change |2*Real.pi*BaseSine.cosine (u:UnitAddCircle)| ≤ _
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hcos (by positivity : 0 ≤ 2*Real.pi)
  exact stripVelocity_ratio_bound b c v s hv hs hs' hc h

/-- The velocity order follows from the original arcs and the
numerical error, regardless of the stage or selected endpoints. -/
theorem sine_endpoint_deriv_ordered (b τ : ℝ) (hb : 24 ≤ b) (hτ : τ∈initialTwistWindow)
    (hErr : 2*secondHigherVelocityError b ≤ initialVelocityMargin/2)
    {i j : InitialArcLabel} (hij : initialVelocityRank i < initialVelocityRank j)
    {x y : ℝ→ℝ} {v w : ℝ}
    (hx : (x τ:UnitAddCircle)∈initialArc (initialBandRadius b) τ i)
    (hy : (y τ:UnitAddCircle)∈initialArc (initialBandRadius b) τ j)
    (hv : HasDerivAt x v τ) (hw : HasDerivAt y w τ)
    (hvc : |v-(-(BaseSine.slope (x τ:UnitAddCircle))⁻¹)| ≤ secondHigherVelocityError b)
    (hwc : |w-(-(BaseSine.slope (y τ:UnitAddCircle))⁻¹)| ≤ secondHigherVelocityError b) :
    deriv x τ+initialVelocityMargin/2 < deriv y τ := by
  have hδ := initialBandRadius_pos_le hb
  have h := initialArc_phaseRatio_ordered hδ.1.le hδ.2 hτ hij hx hy
  rw [hv.deriv,hw.deriv]
  linarith only [h,(abs_le.mp hvc).2,(abs_le.mp hwc).1,hErr]

/-- Actual interval endpoints with the sine-velocity estimate give
the common data needed by the next parameter exclusion. -/
def movingArcs_of_sine_endpoints (b : ℝ) (hb : 24 ≤ b) {U : Set ℝ} {W : ℝ}
    (hwin : U⊆initialTwistWindow) (hErr : 2*secondHigherVelocityError b ≤ initialVelocityMargin/2)
    (piece : ℝ→InitialArcLabel→Set UnitAddCircle) (left right : InitialArcLabel→ℝ→ℝ)
    (hend : ∀ τ∈U, ∀ i, left i τ < right i τ ∧
      piece τ i=((↑) : ℝ→UnitAddCircle) '' Ioo (left i τ) (right i τ))
    (hfund : ∀ τ∈U, ∀ i, left i τ∈Icc (-1/4:ℝ) (3/4))
    (hwidth : ∀ τ∈U, ∀ i, ∀ x∈piece τ i, ∀ y∈piece τ i, dist x y ≤ W)
    (hphase : ∀ τ∈U, ∀ i, (left i τ:UnitAddCircle)∈initialArc (initialBandRadius b) τ i)
    (hvelocity : ∀ τ∈U, ∀ i, ∃ v, HasDerivAt (left i) v τ ∧
      |v-(-(BaseSine.slope (left i τ:UnitAddCircle))⁻¹)| ≤ secondHigherVelocityError b) :
    MovingArcs U W (initialVelocityMargin/2) 2 := by
  refine ⟨piece,left,right,hend,hfund,hwidth,?_,?_⟩
  · intro τ hτ i
    obtain ⟨v,hv,he⟩ := hvelocity τ hτ i
    have hcrit : (left i τ:UnitAddCircle)∈firstCritical b τ := by
      rw [firstCritical_four_arcs b τ hb (hwin hτ)]
      exact mem_iUnion.mpr ⟨i,hphase τ hτ i⟩
    have hs := firstCritical_explicit_phase_slope b τ hb (hwin hτ) hcrit
    exact ⟨v,hv,root_velocity_abs_le_two b _ _ hb hs he⟩
  · intro τ hτ i j hij
    obtain ⟨v,hv,hvc⟩ := hvelocity τ hτ i
    obtain ⟨w,hw,hwc⟩ := hvelocity τ hτ j
    have hh := sine_endpoint_deriv_ordered b τ hb (hwin hτ) hErr hij
      (hphase τ hτ i) (hphase τ hτ j) hv hw hvc hwc
    linarith only [hh]

#print axioms implicit_sine_velocity_close
#print axioms sine_endpoint_deriv_ordered
#print axioms movingArcs_of_sine_endpoints

end
end AutonomousStrange.BaseProjective
