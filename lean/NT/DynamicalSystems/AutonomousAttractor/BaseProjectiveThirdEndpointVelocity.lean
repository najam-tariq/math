import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveThirdEndpointMotion

namespace AutonomousStrange.BaseProjective

open Set MeasureTheory
noncomputable section

theorem thirdHigherCritical_initialArc_eq_image_Ioo (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m n L H : ℕ} (hM : 0 < M) (hm : M < m) (hn : m < n)
    (hL : 80*(M+2) ≤ L+1) (hH : 80*(m+2) ≤ H+1) (i : InitialArcLabel) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    ThirdOverlapOrbitControl b p M m n L H →
    ∃ l r : ℝ, l < r ∧ thirdHigherCritical b p M m n ∩ initialArc (initialBandRadius b) τ i =
      ((↑) : ℝ→UnitAddCircle) '' Ioo l r := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  intro hc
  obtain ⟨l,r,_,_,hlr,_,hG,_,_⟩ := thirdHigherArcLift_geometry b α τ hb hτ hM hm hn hL hH i hc
  refine ⟨l,r,hlr,?_⟩
  rw [←hG]
  ext θ
  constructor
  · rintro ⟨hθ,⟨u,hu,rfl⟩⟩
    have h₂ := thirdHigherCritical_subset_second b p M m n hθ
    have h₁ := secondHigherCritical_subset_first b p M m h₂
    exact ⟨u,⟨⟨⟨hu,h₁⟩,h₂⟩,hθ⟩,rfl⟩
  · rintro ⟨u,⟨⟨⟨hu,_⟩,_⟩,hθ⟩,rfl⟩
    exact ⟨hθ,u,hu,rfl⟩

/-- Each third region intersection with an initial arc is an actual
connected component of the third region. -/
theorem thirdHigherCritical_connectedComponentIn (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m n L H : ℕ} (hM : 0 < M) (hm : M < m) (hn : m < n)
    (hL : 80*(M+2) ≤ L+1) (hH : 80*(m+2) ≤ H+1) (i : InitialArcLabel) {θ : UnitAddCircle} :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    let S := thirdHigherCritical b p M m n
    ThirdOverlapOrbitControl b p M m n L H →
    θ∈S → θ∈initialArc (initialBandRadius b) τ i →
    connectedComponentIn S θ=S∩initialArc (initialBandRadius b) τ i := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  let S := thirdHigherCritical b p M m n
  let U := initialArc (initialBandRadius b) τ i
  intro hc hθ hi
  change connectedComponentIn S θ=S∩U
  have hs : S⊆firstCritical b τ :=
    (thirdHigherCritical_subset_second b p M m n).trans
      ((secondHigherCritical_subset_first b p M m).trans (firstHigherCritical_subset_initial b p M))
  have ht : connectedComponentIn S θ⊆U := by
    have hh := connectedComponentIn_mono θ hs
    rw [initialArc_connectedComponentIn hb hτ i hi] at hh
    exact hh
  obtain ⟨l,r,hlr,he⟩ := thirdHigherCritical_initialArc_eq_image_Ioo b α τ hb hτ hM hm hn hL hH i hc
  have hh : IsPreconnected (S∩U) := by
    change IsPreconnected (thirdHigherCritical b p M m n ∩ initialArc (initialBandRadius b) τ i)
    rw [he]
    exact isPreconnected_Ioo.image _ (AddCircle.continuous_mk' 1).continuousOn
  exact (subset_inter (connectedComponentIn_subset _ _) ht).antisymm
    (hh.subset_connectedComponentIn ⟨hθ,hi⟩ inter_subset_left)

theorem thirdHigherEndpoint_velocity_close (b α τ : ℝ) (hb : 24 ≤ b)
    {M m n L H : ℕ} (hM : 0 < M) (hm : M < m) (hn : m < n)
    (hL : 80*(M+2) ≤ L+1) (hH : 80*(m+2) ≤ H+1)
    {U : Set ℝ} (hU : IsOpen U) (hτ : τ∈U) (hwin : U⊆initialTwistWindow)
    (hctrl : ∀ t∈U, ThirdOverlapOrbitControl b (α,scaleAnisotropy b (by linarith),t) M m n L H)
    (i : InitialArcLabel) (right : Bool) :
    let e := thirdHigherEndpoint b α (scaleAnisotropy b (by linarith)) M m n i right
    ∃ d, HasDerivAt e d τ ∧
      |d-(-(BaseSine.slope (e τ:UnitAddCircle))⁻¹)| ≤ secondHigherVelocityError b := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let e := thirdHigherEndpoint b α (scaleAnisotropy b hb₀) M m n i right
  let s := BaseSine.slope (e τ:UnitAddCircle)
  obtain ⟨c,v,hvsgn,hc,hv,hD⟩ :=
    thirdHigherEndpoint_hasDerivAt b α τ hb hM hm hn hL hH hU hτ hwin hctrl i right
  have hv₁ : Real.pi/4 ≤ |v| := by
    by_cases h : i.2=true
    · rw [if_pos h] at hvsgn
      exact hvsgn.trans (le_abs_self _)
    · rw [if_neg h] at hvsgn
      exact (show Real.pi/4≤ -v by linarith only [hvsgn]).trans (neg_le_abs _)
  have hu := (thirdHigherEndpoint_mem_and_zero b α τ hb (hwin hτ) hM hm hn hL hH i right (hctrl τ hτ)).1
  have hu' : (e τ:UnitAddCircle)∈firstCritical b τ := by
    rw [firstCritical_four_arcs b τ hb (hwin hτ)]
    exact mem_iUnion.mpr ⟨i,e τ,hu.1.1,rfl⟩
  have hs : Real.pi/2 ≤ |s| := firstCritical_explicit_phase_slope b τ hb (hwin hτ) hu'
  have hcos := circleTest_bounded false (e τ:UnitAddCircle)
  change |BaseSine.cosine (e τ:UnitAddCircle)| ≤ 1 at hcos
  have hs' : |s| ≤ 2*Real.pi := by
    change |2*Real.pi*BaseSine.cosine (e τ:UnitAddCircle)| ≤ _
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hcos (by positivity : 0 ≤ 2*Real.pi)
  exact ⟨-c/v,hD,stripVelocity_ratio_bound b c v s hv₁ hs hs' hc hv⟩

theorem thirdHigherEndpoint_velocity_ordered (b α τ : ℝ) (hb : 24 ≤ b)
    (hErr : 2*secondHigherVelocityError b ≤ initialVelocityMargin/2)
    {M m n L H : ℕ} (hM : 0 < M) (hm : M < m) (hn : m < n)
    (hL : 80*(M+2) ≤ L+1) (hH : 80*(m+2) ≤ H+1)
    {U : Set ℝ} (hU : IsOpen U) (hτ : τ∈U) (hwin : U⊆initialTwistWindow)
    (hctrl : ∀ t∈U, ThirdOverlapOrbitControl b (α,scaleAnisotropy b (by linarith),t) M m n L H)
    {i j : InitialArcLabel} (hij : initialVelocityRank i < initialVelocityRank j)
    (r s : Bool) :
    let a := scaleAnisotropy b (by linarith)
    let x := thirdHigherEndpoint b α a M m n i r
    let y := thirdHigherEndpoint b α a M m n j s
    deriv x τ+initialVelocityMargin/2 < deriv y τ := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let x := thirdHigherEndpoint b α a M m n i r
  let y := thirdHigherEndpoint b α a M m n j s
  obtain ⟨d₁,hd₁,h₁⟩ := thirdHigherEndpoint_velocity_close b α τ hb hM hm hn hL hH hU hτ hwin hctrl i r
  obtain ⟨d₂,hd₂,h₂⟩ := thirdHigherEndpoint_velocity_close b α τ hb hM hm hn hL hH hU hτ hwin hctrl j s
  have hx := (thirdHigherEndpoint_mem_and_zero b α τ hb (hwin hτ) hM hm hn hL hH i r (hctrl τ hτ)).1
  have hy := (thirdHigherEndpoint_mem_and_zero b α τ hb (hwin hτ) hM hm hn hL hH j s (hctrl τ hτ)).1
  have hx' : (x τ:UnitAddCircle)∈initialArc (initialBandRadius b) τ i := ⟨x τ,hx.1.1,rfl⟩
  have hy' : (y τ:UnitAddCircle)∈initialArc (initialBandRadius b) τ j := ⟨y τ,hy.1.1,rfl⟩
  have hδ := initialBandRadius_pos_le hb
  have hp := initialArc_phaseRatio_ordered hδ.1.le hδ.2 (hwin hτ) hij hx' hy'
  change deriv x τ+initialVelocityMargin/2 < deriv y τ
  rw [hd₁.deriv,hd₂.deriv]
  linarith only [hp,(abs_le.mp h₁).2,(abs_le.mp h₂).1,hErr]

#print axioms thirdHigherCritical_initialArc_eq_image_Ioo
#print axioms thirdHigherCritical_connectedComponentIn
#print axioms thirdHigherEndpoint_velocity_close
#print axioms thirdHigherEndpoint_velocity_ordered

end
end AutonomousStrange.BaseProjective
