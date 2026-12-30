import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveSecondEndpointMotion

namespace AutonomousStrange.BaseProjective

open Set MeasureTheory
noncomputable section

theorem secondHigherCritical_initialArc_eq_image_Ioo (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m L : ℕ} (hM : 0 < M) (hm : M < m)
    (hL : 7*(M+2) ≤ L) (i : InitialArcLabel) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    SecondOverlapOrbitControl b p M m L →
    ∃ l r : ℝ, l < r ∧ secondHigherCritical b p M m ∩ initialArc (initialBandRadius b) τ i =
      ((↑) : ℝ→UnitAddCircle) '' Ioo l r := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  intro hc
  obtain ⟨l,r,_,_,hlr,_,hG,_,_⟩ := secondHigherArcLift_geometry b α τ hb hτ hM hm hL i hc
  refine ⟨l,r,hlr,?_⟩
  rw [←hG]
  ext θ
  constructor
  · rintro ⟨hθ,⟨u,hu,rfl⟩⟩
    exact ⟨u,⟨⟨hu,secondHigherCritical_subset_first b p M m hθ⟩,hθ⟩,rfl⟩
  · rintro ⟨u,⟨⟨hu,_⟩,hθ⟩,rfl⟩
    exact ⟨hθ,u,hu,rfl⟩

/-- Each second region intersection with an initial arc is an actual
connected component of the second region. -/
theorem secondHigherCritical_connectedComponentIn (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m L : ℕ} (hM : 0 < M) (hm : M < m)
    (hL : 7*(M+2) ≤ L) (i : InitialArcLabel) {θ : UnitAddCircle} :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    let S := secondHigherCritical b p M m
    SecondOverlapOrbitControl b p M m L →
    θ∈S → θ∈initialArc (initialBandRadius b) τ i →
    connectedComponentIn S θ=S∩initialArc (initialBandRadius b) τ i := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  let S := secondHigherCritical b p M m
  let U := initialArc (initialBandRadius b) τ i
  intro hc hθ hi
  change connectedComponentIn S θ=S∩U
  have hs : S⊆firstCritical b τ :=
    (secondHigherCritical_subset_first b p M m).trans (firstHigherCritical_subset_initial b p M)
  have ht : connectedComponentIn S θ⊆U := by
    have hh := connectedComponentIn_mono θ hs
    rw [initialArc_connectedComponentIn hb hτ i hi] at hh
    exact hh
  obtain ⟨l,r,hlr,he⟩ := secondHigherCritical_initialArc_eq_image_Ioo b α τ hb hτ hM hm hL i hc
  have hh : IsPreconnected (S∩U) := by
    change IsPreconnected (secondHigherCritical b p M m ∩ initialArc (initialBandRadius b) τ i)
    rw [he]
    exact isPreconnected_Ioo.image _ (AddCircle.continuous_mk' 1).continuousOn
  exact (subset_inter (connectedComponentIn_subset _ _) ht).antisymm
    (hh.subset_connectedComponentIn ⟨hθ,hi⟩ inter_subset_left)

def secondHigherVelocityError (b : ℝ) : ℝ := (608/Real.pi)*(b⁻¹)^2

theorem stripVelocity_ratio_bound (b c v s : ℝ)
    (hv : Real.pi/4 ≤ |v|) (hs : Real.pi/2 ≤ |s|) (hs' : |s| ≤ 2*Real.pi)
    (hc : |c-1| ≤ 19*(b⁻¹)^2) (he : |v-s| ≤ 19*(b⁻¹)^2*(2*Real.pi)) :
    |(-c/v)-(-s⁻¹)| ≤ secondHigherVelocityError b := by
  have hv₀ : v≠0 := by intro h; simp [h] at hv; linarith only [hv,Real.pi_pos]
  have hs₀ : s≠0 := by intro h; simp [h] at hs; linarith only [hs,Real.pi_pos]
  have hden : Real.pi^2/8 ≤ |v*s| := by
    rw [abs_mul,show Real.pi^2/8=(Real.pi/4)*(Real.pi/2) by ring]
    exact mul_le_mul hv hs (by positivity) (abs_nonneg _)
  have hN : |v-c*s| ≤ 76*Real.pi*(b⁻¹)^2 := by
    rw [show v-c*s=(v-s)+(1-c)*s by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_sub_comm 1 c]
    have hm := mul_le_mul hc hs' (abs_nonneg _) (by positivity : 0 ≤ 19*(b⁻¹)^2)
    exact (add_le_add he hm).trans_eq (by ring)
  calc
    _ = |(v-c*s)/(v*s)| := by
      apply congrArg abs
      field_simp [hv₀,hs₀] <;> ring
    _ = |v-c*s|/|v*s| := abs_div _ _
    _ ≤ (76*Real.pi*(b⁻¹)^2)/|v*s| := div_le_div_of_nonneg_right hN (abs_nonneg _)
    _ ≤ (76*Real.pi*(b⁻¹)^2)/(Real.pi^2/8) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = secondHigherVelocityError b := by
      unfold secondHigherVelocityError
      field_simp [Real.pi_ne_zero] <;> ring

theorem secondHigherEndpoint_velocity_close (b α τ : ℝ) (hb : 24 ≤ b)
    {M m L : ℕ} (hM : 0 < M) (hm : M < m) (hL : 7*(M+2) ≤ L)
    {U : Set ℝ} (hU : IsOpen U) (hτ : τ∈U) (hwin : U⊆initialTwistWindow)
    (hctrl : ∀ t∈U, SecondOverlapOrbitControl b (α,scaleAnisotropy b (by linarith),t) M m L)
    (i : InitialArcLabel) (right : Bool) :
    let e := secondHigherEndpoint b α (scaleAnisotropy b (by linarith)) M m i right
    ∃ d, HasDerivAt e d τ ∧
      |d-(-(BaseSine.slope (e τ:UnitAddCircle))⁻¹)| ≤ secondHigherVelocityError b := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let e := secondHigherEndpoint b α (scaleAnisotropy b hb₀) M m i right
  let s := BaseSine.slope (e τ:UnitAddCircle)
  obtain ⟨c,v,hvsgn,hc,hv,hD⟩ :=
    secondHigherEndpoint_hasDerivAt b α τ hb hM hm hL hU hτ hwin hctrl i right
  have hv₁ : Real.pi/4 ≤ |v| := by
    by_cases h : i.2=true
    · rw [if_pos h] at hvsgn
      exact hvsgn.trans (le_abs_self _)
    · rw [if_neg h] at hvsgn
      exact (show Real.pi/4≤ -v by linarith only [hvsgn]).trans (neg_le_abs _)
  have hu := (secondHigherEndpoint_mem_and_zero b α τ hb (hwin hτ) hM hm hL i right (hctrl τ hτ)).1
  have hu' : (e τ:UnitAddCircle)∈firstCritical b τ := by
    rw [firstCritical_four_arcs b τ hb (hwin hτ)]
    exact mem_iUnion.mpr ⟨i,e τ,hu.1,rfl⟩
  have hs : Real.pi/2 ≤ |s| := firstCritical_explicit_phase_slope b τ hb (hwin hτ) hu'
  have hcos := circleTest_bounded false (e τ:UnitAddCircle)
  change |BaseSine.cosine (e τ:UnitAddCircle)| ≤ 1 at hcos
  have hs' : |s| ≤ 2*Real.pi := by
    change |2*Real.pi*BaseSine.cosine (e τ:UnitAddCircle)| ≤ _
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hcos (by positivity : 0 ≤ 2*Real.pi)
  exact ⟨-c/v,hD,stripVelocity_ratio_bound b c v s hv₁ hs hs' hc hv⟩

theorem secondHigherEndpoint_velocity_ordered (b α τ : ℝ) (hb : 24 ≤ b)
    (hErr : 2*secondHigherVelocityError b ≤ initialVelocityMargin/2)
    {M m L : ℕ} (hM : 0 < M) (hm : M < m) (hL : 7*(M+2) ≤ L)
    {U : Set ℝ} (hU : IsOpen U) (hτ : τ∈U) (hwin : U⊆initialTwistWindow)
    (hctrl : ∀ t∈U, SecondOverlapOrbitControl b (α,scaleAnisotropy b (by linarith),t) M m L)
    {i j : InitialArcLabel} (hij : initialVelocityRank i < initialVelocityRank j)
    (r s : Bool) :
    let a := scaleAnisotropy b (by linarith)
    let x := secondHigherEndpoint b α a M m i r
    let y := secondHigherEndpoint b α a M m j s
    deriv x τ+initialVelocityMargin/2 < deriv y τ := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let x := secondHigherEndpoint b α a M m i r
  let y := secondHigherEndpoint b α a M m j s
  obtain ⟨d₁,hd₁,h₁⟩ := secondHigherEndpoint_velocity_close b α τ hb hM hm hL hU hτ hwin hctrl i r
  obtain ⟨d₂,hd₂,h₂⟩ := secondHigherEndpoint_velocity_close b α τ hb hM hm hL hU hτ hwin hctrl j s
  have hx := (secondHigherEndpoint_mem_and_zero b α τ hb (hwin hτ) hM hm hL i r (hctrl τ hτ)).1
  have hy := (secondHigherEndpoint_mem_and_zero b α τ hb (hwin hτ) hM hm hL j s (hctrl τ hτ)).1
  have hx' : (x τ:UnitAddCircle)∈initialArc (initialBandRadius b) τ i := ⟨x τ,hx.1,rfl⟩
  have hy' : (y τ:UnitAddCircle)∈initialArc (initialBandRadius b) τ j := ⟨y τ,hy.1,rfl⟩
  have hδ := initialBandRadius_pos_le hb
  have hp := initialArc_phaseRatio_ordered hδ.1.le hδ.2 (hwin hτ) hij hx' hy'
  change deriv x τ+initialVelocityMargin/2 < deriv y τ
  rw [hd₁.deriv,hd₂.deriv]
  linarith only [hp,(abs_le.mp h₁).2,(abs_le.mp h₂).1,hErr]

/-- On one open set of positive measure the second region has its
literal interval components and their endpoint motions, with a
uniform velocity gap between different arcs. -/
theorem concrete_secondHigher_endpoint_geometry (σ : ℝ) (hσ : 0 < σ)
    (M L K : ℕ) (hM : 0 < M) (hL : 40*(M+2) ≤ L+1) (hK : 0 < K) :
    ∃ B : ℝ, 24 ≤ B ∧ ∀ b ≥ B, ∀ α : ℝ, (α:UnitAddCircle)∈BaseDiophantine.good σ →
      ∃ (hb : 24 ≤ b) (m : ℕ) (V : Set ℝ), M < m ∧ IsOpen V ∧
        0 < volume V ∧ V⊆Ioo (1/8) (3/8) ∧
        ∀ τ∈V,
          let a := scaleAnisotropy b (by linarith)
          let p : Parameter := (α,a,τ)
          (∀ i : InitialArcLabel, ∃ l r : ℝ, l < r ∧
            secondHigherCritical b p M m ∩ initialArc (initialBandRadius b) τ i =
              ((↑) : ℝ→UnitAddCircle) '' Ioo l r) ∧
          (∀ (i : InitialArcLabel) (right : Bool),
            let e := secondHigherEndpoint b α a M m i right
            ∃ d, HasDerivAt e d τ ∧
              |d-(-(BaseSine.slope (e τ:UnitAddCircle))⁻¹)| ≤ secondHigherVelocityError b) ∧
          ∀ (i j : InitialArcLabel) (r s : Bool), initialVelocityRank i < initialVelocityRank j →
            deriv (secondHigherEndpoint b α a M m i r) τ+initialVelocityMargin/2 <
              deriv (secondHigherEndpoint b α a M m j s) τ := by
  obtain ⟨A,hA,h⟩ := concrete_secondStrips_width σ hσ M L K hM hL hK
  let Q := (2432/Real.pi)/initialVelocityMargin
  have hη := initialVelocityMargin_pos
  refine ⟨max A Q,hA.trans (le_max_left _ _),?_⟩
  intro b hb α hα
  have hbA : A ≤ b := (le_max_left _ _).trans hb
  have hb₂₄ := hA.trans hbA
  have hb₀ : 0 < b := by linarith
  have hQ : Q ≤ b := (le_max_right _ _).trans hb
  have hprod : 2432/Real.pi ≤ b*initialVelocityMargin := (div_le_iff₀ hη).mp hQ
  have hInv₁ : b⁻¹ ≤ 1 := (inv_lt_one₀ hb₀).mpr (by linarith) |>.le
  have hInvSq : (b⁻¹)^2 ≤ b⁻¹ := by
    simpa only [pow_two,mul_one] using mul_le_mul_of_nonneg_left hInv₁ (inv_nonneg.mpr hb₀.le)
  have hErr : 2*secondHigherVelocityError b ≤ initialVelocityMargin/2 := by
    unfold secondHigherVelocityError
    have hs := mul_le_mul_of_nonneg_left hInvSq (show 0 ≤ 608/Real.pi by positivity)
    have hf : (608/Real.pi)*b⁻¹ ≤ initialVelocityMargin/4 := by
      rw [← div_eq_mul_inv]
      apply (div_le_iff₀ hb₀).mpr
      rw [show 608/Real.pi=(2432/Real.pi)/4 by ring,show initialVelocityMargin/4*b=(b*initialVelocityMargin)/4 by ring]
      exact div_le_div_of_nonneg_right hprod (by norm_num)
    linarith only [hs,hf]
  obtain ⟨hb',m,V,hm,_,hVo,hV,hsub,hgeo⟩ := h b hbA α hα
  have hwin : V⊆initialTwistWindow := fun _ ht => Ioo_subset_Icc_self (hsub ht)
  have hL' : 7*(M+2) ≤ L := by omega
  have hctrl := fun t (ht : t∈V) => (hgeo t ht).1
  refine ⟨hb',m,V,hm,hVo,hV,hsub,?_⟩
  intro τ hτ
  dsimp only
  exact ⟨fun i => secondHigherCritical_initialArc_eq_image_Ioo b α τ hb' (hwin hτ) hM hm hL' i (hctrl τ hτ),
    fun i r => secondHigherEndpoint_velocity_close b α τ hb' hM hm hL' hVo hτ hwin hctrl i r,
    fun i j r s hij => secondHigherEndpoint_velocity_ordered b α τ hb' hErr hM hm hL'
      hVo hτ hwin hctrl hij r s⟩

#print axioms secondHigherCritical_initialArc_eq_image_Ioo
#print axioms secondHigherCritical_connectedComponentIn
#print axioms secondHigherEndpoint_velocity_close
#print axioms secondHigherEndpoint_velocity_ordered
#print axioms concrete_secondHigher_endpoint_geometry

end
end AutonomousStrange.BaseProjective
