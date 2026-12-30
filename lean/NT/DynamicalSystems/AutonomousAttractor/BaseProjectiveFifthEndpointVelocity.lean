import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveFifthEndpointMotion
import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveSineMovingArcs

namespace AutonomousStrange.BaseProjective

open Set MeasureTheory
noncomputable section

theorem fifthHigherCritical_initialArc_eq_image_Ioo (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m n q r L H Q P : ℕ} (hM : 0 < M) (hm : M < m) (hn : m < n) (hq : n < q) (hr : q < r)
    (hL : 120*(M+2) ≤ L+1) (hH : 120*(m+2) ≤ H+1) (hQ : 120*(n+2) ≤ Q+1) (hP : 120*(q+2) ≤ P+1) (i : InitialArcLabel) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    FifthOverlapOrbitControl b p M m n q r L H Q P →
    ∃ l uR : ℝ, l < uR ∧ fifthHigherCritical b p M m n q r ∩ initialArc (initialBandRadius b) τ i =
      ((↑) : ℝ→UnitAddCircle) '' Ioo l uR := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  intro hc
  obtain ⟨l,uR,_,_,hlr,_,hG,_,_⟩ := fifthHigherArcLift_geometry b α τ hb hτ hM hm hn hq hr hL hH hQ hP i hc
  refine ⟨l,uR,hlr,?_⟩
  rw [←hG]
  ext θ
  constructor
  · rintro ⟨hθ,⟨u,hu,rfl⟩⟩
    have h₄ := fifthHigherCritical_subset_fourth b p M m n q r hθ
    have h₃ := fourthHigherCritical_subset_third b p M m n q h₄
    have h₂ := thirdHigherCritical_subset_second b p M m n h₃
    have h₁ := secondHigherCritical_subset_first b p M m h₂
    exact ⟨u,⟨⟨⟨⟨⟨hu,h₁⟩,h₂⟩,h₃⟩,h₄⟩,hθ⟩,rfl⟩
  · rintro ⟨u,⟨⟨⟨⟨⟨hu,_⟩,_⟩,_⟩,_⟩,hθ⟩,rfl⟩
    exact ⟨hθ,u,hu,rfl⟩

/-- Each fifth region intersection with an initial arc is an actual
connected component of the fifth region. -/
theorem fifthHigherCritical_connectedComponentIn (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m n q r L H Q P : ℕ} (hM : 0 < M) (hm : M < m) (hn : m < n) (hq : n < q) (hr : q < r)
    (hL : 120*(M+2) ≤ L+1) (hH : 120*(m+2) ≤ H+1) (hQ : 120*(n+2) ≤ Q+1) (hP : 120*(q+2) ≤ P+1) (i : InitialArcLabel) {θ : UnitAddCircle} :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    let S := fifthHigherCritical b p M m n q r
    FifthOverlapOrbitControl b p M m n q r L H Q P →
    θ∈S → θ∈initialArc (initialBandRadius b) τ i →
    connectedComponentIn S θ=S∩initialArc (initialBandRadius b) τ i := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  let S := fifthHigherCritical b p M m n q r
  let U := initialArc (initialBandRadius b) τ i
  intro hc hθ hi
  change connectedComponentIn S θ=S∩U
  have hs : S⊆firstCritical b τ :=
    (fifthHigherCritical_subset_fourth b p M m n q r).trans
      ((fourthHigherCritical_subset_third b p M m n q).trans
        ((thirdHigherCritical_subset_second b p M m n).trans
          ((secondHigherCritical_subset_first b p M m).trans (firstHigherCritical_subset_initial b p M))))
  have ht : connectedComponentIn S θ⊆U := by
    have hh := connectedComponentIn_mono θ hs
    rw [initialArc_connectedComponentIn hb hτ i hi] at hh
    exact hh
  obtain ⟨l,uR,hlr,he⟩ := fifthHigherCritical_initialArc_eq_image_Ioo b α τ hb hτ hM hm hn hq hr hL hH hQ hP i hc
  have hh : IsPreconnected (S∩U) := by
    change IsPreconnected (fifthHigherCritical b p M m n q r ∩ initialArc (initialBandRadius b) τ i)
    rw [he]
    exact isPreconnected_Ioo.image _ (AddCircle.continuous_mk' 1).continuousOn
  exact (subset_inter (connectedComponentIn_subset _ _) ht).antisymm
    (hh.subset_connectedComponentIn ⟨hθ,hi⟩ inter_subset_left)

theorem fifthHigherEndpoint_velocity_close (b α τ : ℝ) (hb : 24 ≤ b)
    {M m n q r L H Q P : ℕ} (hM : 0 < M) (hm : M < m) (hn : m < n) (hq : n < q) (hr : q < r)
    (hL : 120*(M+2) ≤ L+1) (hH : 120*(m+2) ≤ H+1) (hQ : 120*(n+2) ≤ Q+1) (hP : 120*(q+2) ≤ P+1)
    {U : Set ℝ} (hU : IsOpen U) (hτ : τ∈U) (hwin : U⊆initialTwistWindow)
    (hctrl : ∀ t∈U, FifthOverlapOrbitControl b (α,scaleAnisotropy b (by linarith),t) M m n q r L H Q P)
    (i : InitialArcLabel) (right : Bool) :
    let e := fifthHigherEndpoint b α (scaleAnisotropy b (by linarith)) M m n q r i right
    ∃ d, HasDerivAt e d τ ∧
      |d-(-(BaseSine.slope (e τ:UnitAddCircle))⁻¹)| ≤ secondHigherVelocityError b := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let e := fifthHigherEndpoint b α (scaleAnisotropy b hb₀) M m n q r i right
  obtain ⟨c,v,hvsgn,hc,hv,hD⟩ :=
    fifthHigherEndpoint_hasDerivAt b α τ hb hM hm hn hq hr hL hH hQ hP hU hτ hwin hctrl i right
  have hv₁ : Real.pi/4 ≤ |v| := by
    by_cases h : i.2=true
    · rw [if_pos h] at hvsgn
      exact hvsgn.trans (le_abs_self _)
    · rw [if_neg h] at hvsgn
      exact (show Real.pi/4≤ -v by linarith only [hvsgn]).trans (neg_le_abs _)
  have hu := (fifthHigherEndpoint_mem_and_zero b α τ hb (hwin hτ) hM hm hn hq hr hL hH hQ hP i right (hctrl τ hτ)).1
  have hu' : (e τ:UnitAddCircle)∈firstCritical b τ := by
    rw [firstCritical_four_arcs b τ hb (hwin hτ)]
    exact mem_iUnion.mpr ⟨i,e τ,hu.1.1.1.1,rfl⟩
  exact ⟨-c/v,hD,implicit_sine_velocity_close b τ hb (hwin hτ) hu' hv₁ hc hv⟩

theorem fifthHigherEndpoint_velocity_ordered (b α τ : ℝ) (hb : 24 ≤ b)
    (hErr : 2*secondHigherVelocityError b ≤ initialVelocityMargin/2)
    {M m n q r L H Q P : ℕ} (hM : 0 < M) (hm : M < m) (hn : m < n) (hq : n < q) (hr : q < r)
    (hL : 120*(M+2) ≤ L+1) (hH : 120*(m+2) ≤ H+1) (hQ : 120*(n+2) ≤ Q+1) (hP : 120*(q+2) ≤ P+1)
    {U : Set ℝ} (hU : IsOpen U) (hτ : τ∈U) (hwin : U⊆initialTwistWindow)
    (hctrl : ∀ t∈U, FifthOverlapOrbitControl b (α,scaleAnisotropy b (by linarith),t) M m n q r L H Q P)
    {i j : InitialArcLabel} (hij : initialVelocityRank i < initialVelocityRank j)
    (uR s : Bool) :
    let a := scaleAnisotropy b (by linarith)
    let x := fifthHigherEndpoint b α a M m n q r i uR
    let y := fifthHigherEndpoint b α a M m n q r j s
    deriv x τ+initialVelocityMargin/2 < deriv y τ := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let x := fifthHigherEndpoint b α a M m n q r i uR
  let y := fifthHigherEndpoint b α a M m n q r j s
  obtain ⟨d₁,hd₁,h₁⟩ := fifthHigherEndpoint_velocity_close b α τ hb hM hm hn hq hr hL hH hQ hP hU hτ hwin hctrl i uR
  obtain ⟨d₂,hd₂,h₂⟩ := fifthHigherEndpoint_velocity_close b α τ hb hM hm hn hq hr hL hH hQ hP hU hτ hwin hctrl j s
  have hx := (fifthHigherEndpoint_mem_and_zero b α τ hb (hwin hτ) hM hm hn hq hr hL hH hQ hP i uR (hctrl τ hτ)).1
  have hy := (fifthHigherEndpoint_mem_and_zero b α τ hb (hwin hτ) hM hm hn hq hr hL hH hQ hP j s (hctrl τ hτ)).1
  have hx' : (x τ:UnitAddCircle)∈initialArc (initialBandRadius b) τ i := ⟨x τ,hx.1.1.1.1,rfl⟩
  have hy' : (y τ:UnitAddCircle)∈initialArc (initialBandRadius b) τ j := ⟨y τ,hy.1.1.1.1,rfl⟩
  exact sine_endpoint_deriv_ordered b τ hb (hwin hτ) hErr hij hx' hy' hd₁ hd₂ h₁ h₂

#print axioms fifthHigherCritical_initialArc_eq_image_Ioo
#print axioms fifthHigherCritical_connectedComponentIn
#print axioms fifthHigherEndpoint_velocity_close
#print axioms fifthHigherEndpoint_velocity_ordered

end
end AutonomousStrange.BaseProjective
