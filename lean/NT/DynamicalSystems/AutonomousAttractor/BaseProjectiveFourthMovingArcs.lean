import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveFourthEndpointVelocity

namespace AutonomousStrange.BaseProjective

open Set MeasureTheory
noncomputable section

/-- The actual fourth interval family gives all the geometric data
needed by the moving-arc exclusion theorem. -/
def fourthHigherMovingArcs (b α : ℝ) (hb : 24 ≤ b) {M m n q L H Q : ℕ}
    (hM : 0 < M) (hm : M < m) (hn : m < n) (hq : n < q)
    (hspace : 80*(M+2) ≤ L+1) (hgapH : 120*(m+2) ≤ H+1) (hgapQ : 120*(n+2) ≤ Q+1)
    {U : Set ℝ} (hU : IsOpen U) (hwin : U⊆initialTwistWindow)
    (hctrl : ∀ τ∈U, FourthOverlapOrbitControl b (α,scaleAnisotropy b (by linarith),τ) M m n q L H Q)
    (hwidth : ∀ τ∈U,
      let p := (α,scaleAnisotropy b (by linarith),τ)
      let J := thirdHigherCritical b p M m n
      stripFiberWidthLE (criticalForwardStrip b p J q) ((b⁻¹)^(q/2)/2) ∧
      stripFiberWidthLE (criticalBackwardStrip b p J q) ((b⁻¹)^(q/2)/2))
    (hErr : 2*secondHigherVelocityError b ≤ initialVelocityMargin/2) :
    MovingArcs U (secondBaseDiameter b q) (initialVelocityMargin/2) 2 := by
  have hb₀ : 0 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let p (τ : ℝ) : Parameter := (α,a,τ)
  let e (i : InitialArcLabel) (r : Bool) := fourthHigherEndpoint b α a M m n q i r
  let C (τ : ℝ) (i : InitialArcLabel) := fourthHigherCritical b (p τ) M m n q ∩ initialArc (initialBandRadius b) τ i
  refine ⟨C,(fun i => e i false),(fun i => e i true),?_,?_,?_,?_,?_⟩
  · intro τ hτ i
    let S := fourthHigherArcLift b (p τ) M m n q i
    obtain ⟨l,r,_,_,hlr,_,hS,_,_⟩ := fourthHigherArcLift_geometry b α τ hb (hwin hτ) hM hm hn hq hspace hgapH hgapQ i (hctrl τ hτ)
    change S=Ioo l r at hS
    have hl : e i false τ=l := by change sInf S=l; rw [hS,csInf_Ioo hlr]
    have hr : e i true τ=r := by change sSup S=r; rw [hS,csSup_Ioo hlr]
    change e i false τ < e i true τ ∧
      C τ i = ((↑) : ℝ→UnitAddCircle) '' Ioo (e i false τ) (e i true τ)
    refine ⟨by rw [hl,hr]; exact hlr,?_⟩
    rw [hl,hr,←hS]
    ext θ
    constructor
    · rintro ⟨hθ,⟨u,hu,rfl⟩⟩
      have h₃ := fourthHigherCritical_subset_third b (p τ) M m n q hθ
      have h₂ := thirdHigherCritical_subset_second b (p τ) M m n h₃
      have h₁ := secondHigherCritical_subset_first b (p τ) M m h₂
      exact ⟨u,⟨⟨⟨⟨hu,h₁⟩,h₂⟩,h₃⟩,hθ⟩,rfl⟩
    · rintro ⟨u,⟨⟨⟨⟨hu,_⟩,_⟩,_⟩,hθ⟩,rfl⟩
      exact ⟨hθ,u,hu,rfl⟩
  · intro τ hτ i
    have he := (fourthHigherEndpoint_mem_and_zero b α τ hb (hwin hτ) hM hm hn hq hspace hgapH hgapQ i false (hctrl τ hτ)).1
    have hδ := initialBandRadius_pos_le hb
    have hl := initialEndpoint_fundamental hδ.1.le hδ.2 (hwin hτ) i false
    have hr := initialEndpoint_fundamental hδ.1.le hδ.2 (hwin hτ) i true
    exact ⟨hl.1.trans he.1.1.1.1.le,he.1.1.1.2.le.trans hr.2⟩
  · intro τ hτ i x hx y hy
    obtain ⟨hF,hB⟩ := hwidth τ hτ
    exact fourthHigherCritical_exponential_base_width b α τ hb (hwin hτ) hM hm hn hq hspace hgapH hgapQ i
      (hctrl τ hτ) hF hB x hx y hy
  · intro τ hτ i
    obtain ⟨d,hd,he⟩ := fourthHigherEndpoint_velocity_close b α τ hb hM hm hn hq hspace hgapH hgapQ hU hτ hwin hctrl i false
    have hmem := (fourthHigherEndpoint_mem_and_zero b α τ hb (hwin hτ) hM hm hn hq hspace hgapH hgapQ i false (hctrl τ hτ)).1
    have hcrit : (e i false τ:UnitAddCircle)∈firstCritical b τ := by
      rw [firstCritical_four_arcs b τ hb (hwin hτ)]
      exact mem_iUnion.mpr ⟨i,e i false τ,hmem.1.1.1,rfl⟩
    have hs := firstCritical_explicit_phase_slope b τ hb (hwin hτ) hcrit
    exact ⟨d,hd,root_velocity_abs_le_two b _ _ hb hs he⟩
  · intro τ hτ i j hij
    have he := fourthHigherEndpoint_velocity_ordered b α τ hb hErr hM hm hn hq hspace hgapH hgapQ hU hτ hwin hctrl hij false false
    change initialVelocityMargin/2 ≤ deriv (e j false) τ-deriv (e i false) τ
    change deriv (e i false) τ+initialVelocityMargin/2 < deriv (e j false) τ at he
    linarith only [he]

theorem fourthHigherMovingArcs_region (b α : ℝ) (hb : 24 ≤ b) {M m n q L H Q : ℕ}
    (hM : 0 < M) (hm : M < m) (hn : m < n) (hq : n < q)
    (hspace : 80*(M+2) ≤ L+1) (hgapH : 120*(m+2) ≤ H+1) (hgapQ : 120*(n+2) ≤ Q+1)
    {U : Set ℝ} (hU : IsOpen U) (hwin : U⊆initialTwistWindow)
    (hctrl : ∀ t∈U, FourthOverlapOrbitControl b (α,scaleAnisotropy b (by linarith),t) M m n q L H Q)
    (hwidth : ∀ τ∈U,
      let p := (α,scaleAnisotropy b (by linarith),τ)
      let J := thirdHigherCritical b p M m n
      stripFiberWidthLE (criticalForwardStrip b p J q) ((b⁻¹)^(q/2)/2) ∧
      stripFiberWidthLE (criticalBackwardStrip b p J q) ((b⁻¹)^(q/2)/2))
    (hErr : 2*secondHigherVelocityError b ≤ initialVelocityMargin/2) {τ : ℝ} (hτ : τ∈U) :
    (fourthHigherMovingArcs b α hb hM hm hn hq hspace hgapH hgapQ hU hwin hctrl hwidth hErr).region τ =
      fourthHigherCritical b (α,scaleAnisotropy b (by linarith),τ) M m n q := by
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  change (⋃ i, fourthHigherCritical b p M m n q ∩ initialArc (initialBandRadius b) τ i)=_
  ext x
  constructor
  · intro hx
    obtain ⟨_,hd⟩ := mem_iUnion.mp hx
    exact hd.1
  · intro hx
    have hc := firstHigherCritical_subset_initial b p M (secondHigherCritical_subset_first b p M m
      (thirdHigherCritical_subset_second b p M m n
        (fourthHigherCritical_subset_third b p M m n q hx)))
    rw [firstCritical_four_arcs b τ hb (hwin hτ)] at hc
    obtain ⟨i,hi⟩ := mem_iUnion.mp hc
    exact mem_iUnion.mpr ⟨i,hx,hi⟩

/-- Fifth-stage self-separation for the actual fourth region, with
a prescribed surviving radius and the two scalar budgets. -/
theorem fourthHigher_next_exclusion_cell (b α σ ε l r ρ : ℝ) (hb : 24 ≤ b)
    (hσ : 0 < σ) (hε : 0 ≤ ε) (hρ : 0 < ρ) {M m n q L H Q : ℕ}
    (hM : 0 < M) (hm : M < m) (hn : m < n) (hq : n < q)
    (hspace : 80*(M+2) ≤ L+1) (hgapH : 120*(m+2) ≤ H+1) (hgapQ : 120*(n+2) ≤ Q+1)
    (hω : (α:UnitAddCircle)∈BaseDiophantine.good σ)
    {U : Set ℝ} (hU : IsOpen U) (hwin : U⊆initialTwistWindow) (hKU : Icc l r⊆U)
    (hctrl : ∀ t∈U, FourthOverlapOrbitControl b (α,scaleAnisotropy b (by linarith),t) M m n q L H Q)
    (hwidth : ∀ τ∈U,
      let p := (α,scaleAnisotropy b (by linarith),τ)
      let J := thirdHigherCritical b p M m n
      stripFiberWidthLE (criticalForwardStrip b p J q) ((b⁻¹)^(q/2)/2) ∧
      stripFiberWidthLE (criticalBackwardStrip b p J q) ((b⁻¹)^(q/2)/2))
    (hErr : 2*secondHigherVelocityError b ≤ initialVelocityMargin/2) (N : ℕ)
    (hgap : ε+secondBaseDiameter b q ≤ σ/(N:ℝ)^2)
    (hbudget : 128*(N:ℝ)*(ε+2*secondBaseDiameter b q+4*2*ρ)/(initialVelocityMargin/2) < r-l-4*ρ) :
    ∃ t, Ioo (t-2*ρ) (t+2*ρ)⊆Ioo l r ∧
      ∀ τ∈Ioo (t-2*ρ) (t+2*ρ), ∀ k : ℕ, 0 < k → k ≤ N →
        let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
        ∀ x∈fourthHigherCritical b p M m n q, ∀ y∈fourthHigherCritical b p M m n q,
          ε < dist y (x+(k:ℤ) • (α:UnitAddCircle)) := by
  obtain ⟨t,ht,h⟩ := (fourthHigherMovingArcs b α hb hM hm hn hq hspace hgapH hgapQ hU hwin hctrl hwidth hErr).surviving_cell
    (by linarith only [initialVelocityMargin_pos]) (by norm_num) hKU hρ hσ hω N
    (secondBaseDiameter_pos b (by linarith) q).le hε hgap hbudget
  refine ⟨t,ht,?_⟩
  intro τ hτ k hk hkN
  dsimp only
  have hτU : τ∈U := hKU (Ioo_subset_Icc_self (ht hτ))
  have hh := h τ hτ k hk hkN
  rw [fourthHigherMovingArcs_region b α hb hM hm hn hq hspace hgapH hgapQ hU hwin hctrl hwidth hErr hτU] at hh
  exact hh

/-- The fourth components provide the moving-arc data for the next
exclusion on the same fixed time cell, with all previous gap data. -/
theorem concrete_fourthMovingArcs_on_cell (σ : ℝ) (hσ : 0 < σ)
    (M L K₁ K₂ K₃ : ℕ) (hM : 0 < M) (hspace : 80*(M+2) ≤ L+1)
    (hK₁ : 64 ≤ K₁) (hK₂ : 64 ≤ K₂) (hK₃ : 0 < K₃) :
    ∃ B : ℝ, 24 ≤ B ∧ ∀ b ≥ B, ∀ α : ℝ, (α:UnitAddCircle)∈BaseDiophantine.good σ →
      ∃ (hb : 24 ≤ b) (m n q : ℕ) (s : ℝ),
        let e := fourthMixedCellRadius b M m L
        let U := Ioo (s-2*e) (s+2*e)
        let a := scaleAnisotropy b (by linarith)
        M < m ∧ 40*(M+2) ≤ m ∧ m ≤ firstNextReturnHorizon b M ∧ m < n ∧
        80*firstNextReturnHorizon b M ≤ n ∧ n < q ∧
        2*K₂*n ≤ thirdSelfHorizon b M ∧ 128*thirdSelfHorizon b M ≤ q ∧
        2*K₃*q ≤ fourthSelfHorizon b M ∧ 0 < e ∧ 0 < volume U ∧ U⊆Ioo (1/8) (3/8) ∧
        ∃ D : MovingArcs U (secondBaseDiameter b q) (initialVelocityMargin/2) 2,
          ∀ τ∈U,
            D.region τ=fourthHigherCritical b (α,a,τ) M m n q ∧
            FourthOverlapOrbitControl b (α,a,τ) M m n q L (2*K₁*m) (2*K₂*n) ∧
            thirdRegionSelfSeparation b (α,a,τ) M m n (fourthSelfHorizon b M) ∧
            (∀ i r, ∃ v, HasDerivAt (fourthHigherEndpoint b α a M m n q i r) v τ ∧
              |v-(-(BaseSine.slope (fourthHigherEndpoint b α a M m n q i r τ:UnitAddCircle))⁻¹)|
                ≤ secondHigherVelocityError b) ∧
            ∀ (i j : InitialArcLabel) (r s : Bool), initialVelocityRank i < initialVelocityRank j →
              deriv (fourthHigherEndpoint b α a M m n q i r) τ+initialVelocityMargin/2 <
                deriv (fourthHigherEndpoint b α a M m n q j s) τ := by
  obtain ⟨A,hA,h⟩ := concrete_fourthStrips_width_with_separation σ hσ M L K₁ K₂ K₃
    hM hspace hK₁ hK₂ hK₃
  let E := ((4*608)/Real.pi)/initialVelocityMargin
  refine ⟨max A E,hA.trans (le_max_left _ _),?_⟩
  intro b hb α hα
  obtain ⟨hb',m,n,q,s,hm,htime,hmN,hn,hnlow,hq,hnup,hqlow,hqup,he,hH,hQ,hU,hμ,hsub,hgeo⟩ :=
    h b ((le_max_left _ _).trans hb) α hα
  let e := fourthMixedCellRadius b M m L
  let U := Ioo (s-2*e) (s+2*e)
  have hwin : U⊆initialTwistWindow := fun _ hτ => Ioo_subset_Icc_self (hsub hτ)
  have hctrl := fun τ (hτ : τ∈U) => (hgeo τ hτ).1
  have hwidth := fun τ (hτ : τ∈U) => (hgeo τ hτ).2.2
  have hErr : 2*secondHigherVelocityError b ≤ initialVelocityMargin/2 :=
    velocityError_halved_gap b 608 hb' (by norm_num) ((le_max_right _ _).trans hb)
  let D := fourthHigherMovingArcs b α hb' hM hm hn hq hspace hH hQ hU hwin hctrl hwidth hErr
  refine ⟨hb',m,n,q,s,hm,htime,hmN,hn,hnlow,hq,hnup,hqlow,hqup,he,hμ,hsub,D,?_⟩
  intro τ hτ
  exact ⟨fourthHigherMovingArcs_region b α hb' hM hm hn hq hspace hH hQ hU hwin hctrl hwidth hErr hτ,
    hctrl τ hτ,(hgeo τ hτ).2.1,
    fun i r => fourthHigherEndpoint_velocity_close b α τ hb' hM hm hn hq hspace hH hQ hU hτ hwin hctrl i r,
    fun i j r s hRank => fourthHigherEndpoint_velocity_ordered b α τ hb' hErr hM hm hn hq hspace hH hQ
      hU hτ hwin hctrl hRank r s⟩

#print axioms fourthHigherMovingArcs_region
#print axioms fourthHigher_next_exclusion_cell
#print axioms concrete_fourthMovingArcs_on_cell

end
end AutonomousStrange.BaseProjective
