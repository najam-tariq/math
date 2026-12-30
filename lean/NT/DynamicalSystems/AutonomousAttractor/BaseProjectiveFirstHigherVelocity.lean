import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveFirstHigherEndpointMotion

namespace AutonomousStrange.BaseProjective

open Set MeasureTheory
noncomputable section

/-- The error in the implicit endpoint velocity, in units of the
inverse base scale squared. -/
def firstHigherVelocityError (b : ℝ) : ℝ := (320/Real.pi)*(b⁻¹)^2

private theorem firstHigherVelocity_ratio_bound (b c v s : ℝ)
    (hv : Real.pi/4≤|v|) (hs : Real.pi/2≤|s|) (hs' : |s|≤2*Real.pi)
    (hc : |c-1|≤10*(b⁻¹)^2) (he : |v-s|≤10*(b⁻¹)^2*(2*Real.pi)) :
    |(-c/v)-(-s⁻¹)|≤firstHigherVelocityError b := by
  have hv₀ : v≠0 := by intro h; simp [h] at hv; linarith only [hv,Real.pi_pos]
  have hs₀ : s≠0 := by intro h; simp [h] at hs; linarith only [hs,Real.pi_pos]
  have hden : Real.pi^2/8≤|v*s| := by
    rw [abs_mul,show Real.pi^2/8=(Real.pi/4)*(Real.pi/2) by ring]
    exact mul_le_mul hv hs (by positivity) (abs_nonneg _)
  have hN : |v-c*s|≤40*Real.pi*(b⁻¹)^2 := by
    rw [show v-c*s=(v-s)+(1-c)*s by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_sub_comm 1 c]
    have hmul := mul_le_mul hc hs' (abs_nonneg _) (by positivity : 0≤10*(b⁻¹)^2)
    exact (add_le_add he hmul).trans_eq (by ring)
  calc
    _ = |(v-c*s)/(v*s)| := by
      apply congrArg abs
      field_simp [hv₀,hs₀] <;> ring
    _ = |v-c*s|/|v*s| := abs_div _ _
    _ ≤ (40*Real.pi*(b⁻¹)^2)/|v*s| := div_le_div_of_nonneg_right hN (abs_nonneg _)
    _ ≤ (40*Real.pi*(b⁻¹)^2)/(Real.pi^2/8) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = firstHigherVelocityError b := by
      unfold firstHigherVelocityError
      field_simp [Real.pi_ne_zero] <;> ring

/-- Each actual endpoint moves at the inverse sine slope up to an
explicit error of order b⁻². The endpoint remains the literal infimum
or supremum of the projected overlap throughout the open twist set. -/
theorem firstHigherEndpoint_velocity_close (b α τ : ℝ) (hb : 24 ≤ b)
    {M : ℕ} (hM : 0 < M) {U : Set ℝ} (hU : IsOpen U)
    (hτ : τ∈U) (hwin : U ⊆ initialTwistWindow)
    (hret : ∀ t∈U, initialNoShortReturn b t (α:UnitAddCircle) M)
    (i : InitialArcLabel) (right : Bool) :
    let e := firstHigherEndpoint b α (scaleAnisotropy b (by linarith)) M i right
    ∃ d, HasDerivAt e d τ ∧
      |d-(-(BaseSine.slope (e τ:UnitAddCircle))⁻¹)|≤firstHigherVelocityError b := by
  have hb₀ : 0 < b := by linarith
  let e := firstHigherEndpoint b α (scaleAnisotropy b hb₀) M i right
  let s := BaseSine.slope (e τ:UnitAddCircle)
  obtain ⟨c,v,hvsgn,hc,hv,hD⟩ :=
    firstHigherEndpoint_hasDerivAt b α τ hb hM hU hτ hwin hret i right
  have hv₁ : Real.pi/4≤|v| := by
    by_cases h : i.2=true
    · rw [if_pos h] at hvsgn
      exact hvsgn.trans (le_abs_self _)
    · rw [if_neg h] at hvsgn
      exact (show Real.pi/4≤ -v by linarith only [hvsgn]).trans (neg_le_abs _)
  have hu := (firstHigherEndpoint_mem_and_zero b α τ hb (hwin hτ) hM (hret τ hτ) i right).1
  have hu' : (e τ:UnitAddCircle)∈firstCritical b τ := by
    rw [firstCritical_four_arcs b τ hb (hwin hτ)]
    exact mem_iUnion.mpr ⟨i,e τ,hu,rfl⟩
  have hs : Real.pi/2≤|s| := firstCritical_explicit_phase_slope b τ hb (hwin hτ) hu'
  have hcos := circleTest_bounded false (e τ:UnitAddCircle)
  change |BaseSine.cosine (e τ:UnitAddCircle)|≤1 at hcos
  have hs' : |s|≤2*Real.pi := by
    change |2*Real.pi*BaseSine.cosine (e τ:UnitAddCircle)|≤_
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤2*Real.pi)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hcos (by positivity : 0≤2*Real.pi)
  exact ⟨-c/v,hD,firstHigherVelocity_ratio_bound b c v s hv₁ hs hs' hc hv⟩

/-- The relative ordering of endpoint velocities survives at the first
higher scale, uniformly for all choices of endpoints of distinct arcs. -/
theorem firstHigherEndpoint_velocity_ordered (b α τ : ℝ) (hb : 24 ≤ b)
    (hErr : 2*firstHigherVelocityError b ≤ initialVelocityMargin/2)
    {M : ℕ} (hM : 0 < M) {U : Set ℝ} (hU : IsOpen U)
    (hτ : τ∈U) (hwin : U ⊆ initialTwistWindow)
    (hret : ∀ t∈U, initialNoShortReturn b t (α:UnitAddCircle) M)
    {i j : InitialArcLabel} (hij : initialVelocityRank i < initialVelocityRank j)
    (r s : Bool) :
    let a := scaleAnisotropy b (by linarith)
    let x := firstHigherEndpoint b α a M i r
    let y := firstHigherEndpoint b α a M j s
    deriv x τ+initialVelocityMargin/2 < deriv y τ := by
  have hb₀ : 0 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let x := firstHigherEndpoint b α a M i r
  let y := firstHigherEndpoint b α a M j s
  obtain ⟨d₁,hd₁,h₁⟩ := firstHigherEndpoint_velocity_close b α τ hb hM hU hτ hwin hret i r
  obtain ⟨d₂,hd₂,h₂⟩ := firstHigherEndpoint_velocity_close b α τ hb hM hU hτ hwin hret j s
  have hx := (firstHigherEndpoint_mem_and_zero b α τ hb (hwin hτ) hM (hret τ hτ) i r).1
  have hy := (firstHigherEndpoint_mem_and_zero b α τ hb (hwin hτ) hM (hret τ hτ) j s).1
  have hx' : (x τ:UnitAddCircle)∈initialArc (initialBandRadius b) τ i := ⟨x τ,hx,rfl⟩
  have hy' : (y τ:UnitAddCircle)∈initialArc (initialBandRadius b) τ j := ⟨y τ,hy,rfl⟩
  have hδ := initialBandRadius_pos_le hb
  have hp := initialArc_phaseRatio_ordered hδ.1.le hδ.2 (hwin hτ) hij hx' hy'
  change deriv x τ+initialVelocityMargin/2 < deriv y τ
  rw [hd₁.deriv,hd₂.deriv]
  linarith only [hp,(abs_le.mp h₁).2,(abs_le.mp h₂).1,hErr]

/-- For a sufficiently large scale one can impose the velocity margin
and the finite initial exclusion on the same open twist set. -/
theorem firstHigher_positive_measure_endpoint_motion (σ : ℝ) (hσ : 0 < σ)
    (M : ℕ) (hM : 0 < M) :
    ∃ B : ℝ, 24≤B ∧ ∀ b≥B, ∀ α : ℝ, (α:UnitAddCircle)∈BaseDiophantine.good σ →
      ∃ (hb : 24≤b) (U : Set ℝ), IsOpen U ∧ 0 < volume U ∧ U⊆Ioo (1/8) (3/8) ∧
        ∀ τ∈U,
          let a := scaleAnisotropy b (by linarith)
          (∀ (i : InitialArcLabel) (r : Bool),
            let e := firstHigherEndpoint b α a M i r
            ∃ d, HasDerivAt e d τ ∧
              |d-(-(BaseSine.slope (e τ:UnitAddCircle))⁻¹)|≤firstHigherVelocityError b) ∧
          ∀ (i j : InitialArcLabel) (r s : Bool), initialVelocityRank i < initialVelocityRank j →
            deriv (firstHigherEndpoint b α a M i r) τ+initialVelocityMargin/2 <
              deriv (firstHigherEndpoint b α a M j s) τ := by
  obtain ⟨B,hB,h⟩ := positive_measure_initialNoShortReturn σ hσ M hM
  let K := (1280/Real.pi)/initialVelocityMargin
  have hm := initialVelocityMargin_pos
  refine ⟨max B K,hB.trans (le_max_left _ _),?_⟩
  intro b hb α hα
  have hb' : B≤b := (le_max_left _ _).trans hb
  have hb₂₄ := hB.trans hb'
  have hb₀ : 0 < b := by linarith
  have hKb : K≤b := (le_max_right _ _).trans hb
  have hK' : 1280/Real.pi≤b*initialVelocityMargin := (div_le_iff₀ hm).mp hKb
  have hInv : 0≤b⁻¹ := inv_nonneg.mpr hb₀.le
  have hInv₁ : b⁻¹≤1 := (inv_lt_one₀ hb₀).mpr (by linarith) |>.le
  have hInvSq : (b⁻¹)^2≤b⁻¹ := by
    simpa only [pow_two,mul_one] using mul_le_mul_of_nonneg_left hInv₁ hInv
  have hErr : 2*firstHigherVelocityError b ≤ initialVelocityMargin/2 := by
    unfold firstHigherVelocityError
    have hmid := mul_le_mul_of_nonneg_left hInvSq (show 0≤320/Real.pi by positivity)
    have hmid' : (320/Real.pi)*b⁻¹ ≤ initialVelocityMargin/4 := by
      rw [← div_eq_mul_inv]
      apply (div_le_iff₀ hb₀).mpr
      rw [show 320/Real.pi=(1280/Real.pi)/4 by ring,
        show initialVelocityMargin/4*b=(b*initialVelocityMargin)/4 by ring]
      exact div_le_div_of_nonneg_right hK' (by norm_num)
    linarith only [hmid,hmid']
  obtain ⟨U,ho,hv,hs,hret⟩ := h b hb' (α:UnitAddCircle) hα
  have hwin : U⊆initialTwistWindow := fun _ ht => Ioo_subset_Icc_self (hs ht)
  refine ⟨hb₂₄,U,ho,hv,hs,fun τ ht => ⟨?_,?_⟩⟩
  · exact fun i r => firstHigherEndpoint_velocity_close b α τ hb₂₄ hM ho ht hwin hret i r
  · exact fun i j r s hij => firstHigherEndpoint_velocity_ordered b α τ hb₂₄ hErr hM ho ht
      hwin hret hij r s

#print axioms firstHigherEndpoint_velocity_close
#print axioms firstHigherEndpoint_velocity_ordered
#print axioms firstHigher_positive_measure_endpoint_motion

end
end AutonomousStrange.BaseProjective
