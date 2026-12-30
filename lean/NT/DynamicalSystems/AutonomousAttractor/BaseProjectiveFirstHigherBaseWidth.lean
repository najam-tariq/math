import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveFirstHigherNonempty

namespace AutonomousStrange.BaseProjective

open Set MeasureTheory
noncomputable section

theorem fiberForward_sine_offset (p : Parameter) (i : InitialArcLabel)
    (θ x : UnitAddCircle) (s q : ℝ)
    (hs : BaseSine.sine θ=initialLevel i.1 p.2.2+s)
    (hq : stretch p.2.1 x=(q:UnitAddCircle)+((1/2:ℝ):UnitAddCircle)) :
    fiberForward p θ x=((s+q:ℝ):UnitAddCircle) := by
  have hhalf : ((1/2:ℝ):UnitAddCircle)+((1/2:ℝ):UnitAddCircle)=0 := by
    simpa only [two_nsmul] using BaseSine.two_mul_half
  unfold fiberForward BaseSine.forcing
  rw [hq,hs,add_assoc,initialLevel_shift,AddCircle.coe_add]
  calc
    _ = (((1/2:ℝ):UnitAddCircle)+((1/2:ℝ):UnitAddCircle))+((s:UnitAddCircle)+(q:UnitAddCircle)) := by
      abel
    _ = _ := by rw [hhalf,zero_add]

/-- The entire projected overlap sits in a narrower band of the
actual sine forcing. This uses the incoming and outgoing fiber
locations, independently of any boundary-graph estimates. -/
theorem firstHigherCritical_sine_deviation (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M : ℕ} (hM : 0 < M)
    (hr : initialNoShortReturn b τ (α:UnitAddCircle) M) (i : InitialArcLabel) {θ : UnitAddCircle}
    (hθ : θ∈firstHigherCritical b (α,scaleAnisotropy b (by linarith),τ) M)
    (hi : θ∈initialArc (initialBandRadius b) τ i) :
    |BaseSine.sine θ-initialLevel i.1 τ| ≤ (b⁻¹)^3 := by
  have hb₀ : 0 < b := by linarith
  have h₄ : 4 ≤ b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  obtain ⟨z,hz,hzp⟩ := interior_subset hθ
  have hbands := firstOverlap_pre_post_bands b hb₀ h₄ α τ M hM hr z hz
  let s := BaseSine.sine θ-initialLevel i.1 τ
  let e := firstStripAngleSize b
  have he : e < 1/4 := firstStripAngleSize_lt_quarter hb
  let q := smallAngleLift (stretch p.2.1 z.2-((1/2:ℝ):UnitAddCircle))
  let t := smallAngleLift (baseReturn p z).2
  have hq : (q:UnitAddCircle)=stretch p.2.1 z.2-((1/2:ℝ):UnitAddCircle) ∧ |q| ≤ e := by
    apply smallAngleLift_exact he
    rw [dist_zero_right,← dist_eq_norm]
    exact firstContracting_stretch_dist_half b hb₀ hbands.2.1
  have ht : (t:UnitAddCircle)=(baseReturn p z).2 ∧ |t| ≤ e :=
    smallAngleLift_exact he (firstExpanding_dist_zero b hb₀ hbands.2.2.2)
  have hδ := initialBandRadius_pos_le hb
  have hband := initialArc_sine_mem hδ.1.le hδ.2 hτ i hi
  have hs : |s| < initialBandRadius b := abs_lt.mpr
    ⟨by dsimp [s]; linarith [hband.1],by dsimp [s]; linarith [hband.2]⟩
  have hEq : ((s+q:ℝ):UnitAddCircle)=(t:UnitAddCircle) := by
    rw [ht.1]
    change _ = fiberForward p z.1 z.2
    exact (fiberForward_sine_offset p i z.1 z.2 s q
      (by rw [hzp]; dsimp [p,s]; ring) (eq_add_of_sub_eq hq.1.symm)).symm
  have hsq : s+q∈Ico (-1/2:ℝ) (-1/2+1) := by
    have hss := abs_lt.mp hs
    have hqs := abs_le.mp hq.2
    exact ⟨by linarith only [hss.1,hqs.1,he,hδ.2],by linarith only [hss.2,hqs.2,he,hδ.2]⟩
  have htt : t∈Ico (-1/2:ℝ) (-1/2+1) := by
    have hts := abs_le.mp ht.2
    exact ⟨by linarith only [hts.1,he],by linarith only [hts.2,he]⟩
  have hreal := (AddCircle.coe_eq_coe_iff_of_mem_Ico hsq htt).mp hEq
  have hbound : |s| ≤ 2*e := abs_le.mpr
    ⟨by linarith only [hreal,(abs_le.mp hq.2).2,(abs_le.mp ht.2).1],
      by linarith only [hreal,(abs_le.mp hq.2).1,(abs_le.mp ht.2).2]⟩
  exact hbound.trans_eq (by dsimp [e,firstStripAngleSize]; ring)

private theorem initialArc_dist_le_sine_sub {δ τ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1/16)
    (hτ : τ∈initialTwistWindow) (i : InitialArcLabel) {x y : UnitAddCircle}
    (hx : x∈initialArc δ τ i) (hy : y∈initialArc δ τ i) :
    dist x y ≤ |BaseSine.sine x-BaseSine.sine y| := by
  have hrepr (z : UnitAddCircle) (hz : z∈initialArc δ τ i) :
      initialArc_phaseAtLevel i (BaseSine.sine z)=z := by
    have h := initialArc_sine_mem hδ₀ hδ₁ hτ i hz
    obtain ⟨w,_,huniq⟩ := initialArc_existsUnique_sine hδ₀ hδ₁ hτ i h
    exact (huniq _ (initialArc_phaseAtLevel_spec hδ₀ hδ₁ hτ i h)).trans ((huniq z ⟨hz,rfl⟩).symm)
  have hbound (z : UnitAddCircle) (hz : z∈initialArc δ τ i) :
      BaseSine.sine z∈Icc (-15/16:ℝ) (15/16) := by
    have ht₀ := hτ.1
    have ht₁ := hτ.2
    have h := initialArc_sine_mem hδ₀ hδ₁ hτ i hz
    by_cases hp : i.1=true <;> simp [initialLevel,hp] at h <;> exact ⟨by linarith [h.1],by linarith [h.2]⟩
  let r := BaseSine.sine x
  let s := BaseSine.sine y
  have hd := sineInverse_abs_sub_le (hbound y hy) (hbound x hx)
  calc
    _ = dist (initialArc_phaseAtLevel i r) (initialArc_phaseAtLevel i s) := by rw [hrepr x hx,hrepr y hy]
    _ ≤ _ := by
      unfold initialArc_phaseAtLevel
      split
      · exact (circle_dist_le_lift_dist _ _).trans hd
      · refine (circle_dist_le_lift_dist _ _).trans ?_
        rw [show (1/2-sineInverse r)-(1/2-sineInverse s)=sineInverse s-sineInverse r by ring,
          abs_sub_comm (sineInverse s)]
        exact hd

/-- A bound for the actual base spread in each initial arc, using
no unproved assertion that the projected overlap is already an
interval. It is deliberately independent of the return length M. -/
theorem firstHigherCritical_base_spread (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M : ℕ} (hM : 0 < M)
    (hr : initialNoShortReturn b τ (α:UnitAddCircle) M) (i : InitialArcLabel) {x y : UnitAddCircle}
    (hx : x∈firstHigherCritical b (α,scaleAnisotropy b (by linarith),τ) M)
    (hy : y∈firstHigherCritical b (α,scaleAnisotropy b (by linarith),τ) M)
    (hxi : x∈initialArc (initialBandRadius b) τ i)
    (hyi : y∈initialArc (initialBandRadius b) τ i) :
    dist x y ≤ 2*(b⁻¹)^3 := by
  have hδ := initialBandRadius_pos_le hb
  have hg := initialArc_dist_le_sine_sub hδ.1.le hδ.2 hτ i hxi hyi
  have hxd := firstHigherCritical_sine_deviation b α τ hb hτ hM hr i hx hxi
  have hyd := firstHigherCritical_sine_deviation b α τ hb hτ hM hr i hy hyi
  refine hg.trans ?_
  rw [show BaseSine.sine x-BaseSine.sine y =
    (BaseSine.sine x-initialLevel i.1 τ)-(BaseSine.sine y-initialLevel i.1 τ) by ring]
  exact (abs_sub _ _).trans ((add_le_add hxd hyd).trans_eq (by ring))

/-- The first higher region is nonempty in all four initial arcs
on an open, positive-measure set of twists for each eligible frequency. -/
theorem firstHigher_positive_measure_geometry (σ : ℝ) (hσ : 0 < σ) (M : ℕ) (hM : 0 < M) :
    ∃ B : ℝ, 24 ≤ B ∧ ∀ b≥B, ∀ α : ℝ, (α:UnitAddCircle)∈BaseDiophantine.good σ →
      ∃ (hb : 24 ≤ b) (U : Set ℝ), IsOpen U ∧ 0 < volume U ∧ U ⊆ Ioo (1/8) (3/8) ∧
        ∀ τ∈U, ∀ i : InitialArcLabel,
          let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
          let S := firstHigherCritical b p M ∩ initialArc (initialBandRadius b) τ i
          S.Nonempty ∧ ∀ x∈S, ∀ y∈S, dist x y ≤ 2*(b⁻¹)^3 := by
  obtain ⟨B,hB,h⟩ := positive_measure_initialNoShortReturn σ hσ M hM
  refine ⟨B,hB,?_⟩
  intro b hb α hα
  obtain ⟨U,ho,hv,hs,hret⟩ := h b hb (α:UnitAddCircle) hα
  have hb₂₄ := hB.trans hb
  refine ⟨hb₂₄,U,ho,hv,hs,?_⟩
  intro τ hτ i
  have ht : τ∈initialTwistWindow := Ioo_subset_Icc_self (hs hτ)
  exact ⟨firstHigherCritical_meets_initialArc b α τ hb₂₄ ht M (hret τ hτ) i,
    fun _ hx _ hy => firstHigherCritical_base_spread b α τ hb₂₄ ht hM (hret τ hτ) i
      hx.1 hy.1 hx.2 hy.2⟩

#print axioms firstHigherCritical_sine_deviation
#print axioms firstHigherCritical_base_spread
#print axioms firstHigher_positive_measure_geometry

end
end AutonomousStrange.BaseProjective
