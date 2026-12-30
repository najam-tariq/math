import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveFourthEndpointMotion

namespace AutonomousStrange.BaseProjective

open Set MeasureTheory
noncomputable section

theorem fourthHigherCritical_initialArc_eq_image_Ioo (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m n q L H Q : ℕ} (hM : 0 < M) (hm : M < m) (hn : m < n) (hq : n < q)
    (hL : 80*(M+2) ≤ L+1) (hH : 120*(m+2) ≤ H+1) (hQ : 120*(n+2) ≤ Q+1) (i : InitialArcLabel) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    FourthOverlapOrbitControl b p M m n q L H Q →
    ∃ l r : ℝ, l < r ∧ fourthHigherCritical b p M m n q ∩ initialArc (initialBandRadius b) τ i =
      ((↑) : ℝ→UnitAddCircle) '' Ioo l r := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  intro hc
  obtain ⟨l,r,_,_,hlr,_,hG,_,_⟩ := fourthHigherArcLift_geometry b α τ hb hτ hM hm hn hq hL hH hQ i hc
  refine ⟨l,r,hlr,?_⟩
  rw [←hG]
  ext θ
  constructor
  · rintro ⟨hθ,⟨u,hu,rfl⟩⟩
    have h₃ := fourthHigherCritical_subset_third b p M m n q hθ
    have h₂ := thirdHigherCritical_subset_second b p M m n h₃
    have h₁ := secondHigherCritical_subset_first b p M m h₂
    exact ⟨u,⟨⟨⟨⟨hu,h₁⟩,h₂⟩,h₃⟩,hθ⟩,rfl⟩
  · rintro ⟨u,⟨⟨⟨⟨hu,_⟩,_⟩,_⟩,hθ⟩,rfl⟩
    exact ⟨hθ,u,hu,rfl⟩

/-- Each fourth region intersection with an initial arc is an actual
connected component of the fourth region. -/
theorem fourthHigherCritical_connectedComponentIn (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m n q L H Q : ℕ} (hM : 0 < M) (hm : M < m) (hn : m < n) (hq : n < q)
    (hL : 80*(M+2) ≤ L+1) (hH : 120*(m+2) ≤ H+1) (hQ : 120*(n+2) ≤ Q+1) (i : InitialArcLabel) {θ : UnitAddCircle} :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    let S := fourthHigherCritical b p M m n q
    FourthOverlapOrbitControl b p M m n q L H Q →
    θ∈S → θ∈initialArc (initialBandRadius b) τ i →
    connectedComponentIn S θ=S∩initialArc (initialBandRadius b) τ i := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  let S := fourthHigherCritical b p M m n q
  let U := initialArc (initialBandRadius b) τ i
  intro hc hθ hi
  change connectedComponentIn S θ=S∩U
  have hs : S⊆firstCritical b τ :=
    (fourthHigherCritical_subset_third b p M m n q).trans
      ((thirdHigherCritical_subset_second b p M m n).trans
        ((secondHigherCritical_subset_first b p M m).trans (firstHigherCritical_subset_initial b p M)))
  have ht : connectedComponentIn S θ⊆U := by
    have hh := connectedComponentIn_mono θ hs
    rw [initialArc_connectedComponentIn hb hτ i hi] at hh
    exact hh
  obtain ⟨l,r,hlr,he⟩ := fourthHigherCritical_initialArc_eq_image_Ioo b α τ hb hτ hM hm hn hq hL hH hQ i hc
  have hh : IsPreconnected (S∩U) := by
    change IsPreconnected (fourthHigherCritical b p M m n q ∩ initialArc (initialBandRadius b) τ i)
    rw [he]
    exact isPreconnected_Ioo.image _ (AddCircle.continuous_mk' 1).continuousOn
  exact (subset_inter (connectedComponentIn_subset _ _) ht).antisymm
    (hh.subset_connectedComponentIn ⟨hθ,hi⟩ inter_subset_left)

theorem fourthHigherEndpoint_velocity_close (b α τ : ℝ) (hb : 24 ≤ b)
    {M m n q L H Q : ℕ} (hM : 0 < M) (hm : M < m) (hn : m < n) (hq : n < q)
    (hL : 80*(M+2) ≤ L+1) (hH : 120*(m+2) ≤ H+1) (hQ : 120*(n+2) ≤ Q+1)
    {U : Set ℝ} (hU : IsOpen U) (hτ : τ∈U) (hwin : U⊆initialTwistWindow)
    (hctrl : ∀ t∈U, FourthOverlapOrbitControl b (α,scaleAnisotropy b (by linarith),t) M m n q L H Q)
    (i : InitialArcLabel) (right : Bool) :
    let e := fourthHigherEndpoint b α (scaleAnisotropy b (by linarith)) M m n q i right
    ∃ d, HasDerivAt e d τ ∧
      |d-(-(BaseSine.slope (e τ:UnitAddCircle))⁻¹)| ≤ secondHigherVelocityError b := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let e := fourthHigherEndpoint b α (scaleAnisotropy b hb₀) M m n q i right
  let s := BaseSine.slope (e τ:UnitAddCircle)
  obtain ⟨c,v,hvsgn,hc,hv,hD⟩ :=
    fourthHigherEndpoint_hasDerivAt b α τ hb hM hm hn hq hL hH hQ hU hτ hwin hctrl i right
  have hv₁ : Real.pi/4 ≤ |v| := by
    by_cases h : i.2=true
    · rw [if_pos h] at hvsgn
      exact hvsgn.trans (le_abs_self _)
    · rw [if_neg h] at hvsgn
      exact (show Real.pi/4≤ -v by linarith only [hvsgn]).trans (neg_le_abs _)
  have hu := (fourthHigherEndpoint_mem_and_zero b α τ hb (hwin hτ) hM hm hn hq hL hH hQ i right (hctrl τ hτ)).1
  have hu' : (e τ:UnitAddCircle)∈firstCritical b τ := by
    rw [firstCritical_four_arcs b τ hb (hwin hτ)]
    exact mem_iUnion.mpr ⟨i,e τ,hu.1.1.1,rfl⟩
  have hs : Real.pi/2 ≤ |s| := firstCritical_explicit_phase_slope b τ hb (hwin hτ) hu'
  have hcos := circleTest_bounded false (e τ:UnitAddCircle)
  change |BaseSine.cosine (e τ:UnitAddCircle)| ≤ 1 at hcos
  have hs' : |s| ≤ 2*Real.pi := by
    change |2*Real.pi*BaseSine.cosine (e τ:UnitAddCircle)| ≤ _
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hcos (by positivity : 0 ≤ 2*Real.pi)
  exact ⟨-c/v,hD,stripVelocity_ratio_bound b c v s hv₁ hs hs' hc hv⟩

theorem fourthHigherEndpoint_velocity_ordered (b α τ : ℝ) (hb : 24 ≤ b)
    (hErr : 2*secondHigherVelocityError b ≤ initialVelocityMargin/2)
    {M m n q L H Q : ℕ} (hM : 0 < M) (hm : M < m) (hn : m < n) (hq : n < q)
    (hL : 80*(M+2) ≤ L+1) (hH : 120*(m+2) ≤ H+1) (hQ : 120*(n+2) ≤ Q+1)
    {U : Set ℝ} (hU : IsOpen U) (hτ : τ∈U) (hwin : U⊆initialTwistWindow)
    (hctrl : ∀ t∈U, FourthOverlapOrbitControl b (α,scaleAnisotropy b (by linarith),t) M m n q L H Q)
    {i j : InitialArcLabel} (hij : initialVelocityRank i < initialVelocityRank j)
    (r s : Bool) :
    let a := scaleAnisotropy b (by linarith)
    let x := fourthHigherEndpoint b α a M m n q i r
    let y := fourthHigherEndpoint b α a M m n q j s
    deriv x τ+initialVelocityMargin/2 < deriv y τ := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let x := fourthHigherEndpoint b α a M m n q i r
  let y := fourthHigherEndpoint b α a M m n q j s
  obtain ⟨d₁,hd₁,h₁⟩ := fourthHigherEndpoint_velocity_close b α τ hb hM hm hn hq hL hH hQ hU hτ hwin hctrl i r
  obtain ⟨d₂,hd₂,h₂⟩ := fourthHigherEndpoint_velocity_close b α τ hb hM hm hn hq hL hH hQ hU hτ hwin hctrl j s
  have hx := (fourthHigherEndpoint_mem_and_zero b α τ hb (hwin hτ) hM hm hn hq hL hH hQ i r (hctrl τ hτ)).1
  have hy := (fourthHigherEndpoint_mem_and_zero b α τ hb (hwin hτ) hM hm hn hq hL hH hQ j s (hctrl τ hτ)).1
  have hx' : (x τ:UnitAddCircle)∈initialArc (initialBandRadius b) τ i := ⟨x τ,hx.1.1.1,rfl⟩
  have hy' : (y τ:UnitAddCircle)∈initialArc (initialBandRadius b) τ j := ⟨y τ,hy.1.1.1,rfl⟩
  have hδ := initialBandRadius_pos_le hb
  have hp := initialArc_phaseRatio_ordered hδ.1.le hδ.2 (hwin hτ) hij hx' hy'
  change deriv x τ+initialVelocityMargin/2 < deriv y τ
  rw [hd₁.deriv,hd₂.deriv]
  linarith only [hp,(abs_le.mp h₁).2,(abs_le.mp h₂).1,hErr]

#print axioms fourthHigherCritical_initialArc_eq_image_Ioo
#print axioms fourthHigherCritical_connectedComponentIn
#print axioms fourthHigherEndpoint_velocity_close
#print axioms fourthHigherEndpoint_velocity_ordered

end
end AutonomousStrange.BaseProjective
