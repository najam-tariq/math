import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveThirdEndpointVelocity

namespace AutonomousStrange.BaseProjective

open Set MeasureTheory
noncomputable section

/-- The actual third interval family gives all the geometric data
needed by the moving-arc exclusion theorem. -/
def thirdHigherMovingArcs (b α : ℝ) (hb : 24 ≤ b) {M m n L H : ℕ}
    (hM : 0 < M) (hm : M < m) (hn : m < n)
    (hspace : 80*(M+2) ≤ L+1) (hgapH : 80*(m+2) ≤ H+1)
    {U : Set ℝ} (hU : IsOpen U) (hwin : U⊆initialTwistWindow)
    (hctrl : ∀ τ∈U, ThirdOverlapOrbitControl b (α,scaleAnisotropy b (by linarith),τ) M m n L H)
    (hwidth : ∀ τ∈U,
      let p := (α,scaleAnisotropy b (by linarith),τ)
      let J := secondHigherCritical b p M m
      stripFiberWidthLE (criticalForwardStrip b p J n) ((b⁻¹)^(n/2)/2) ∧
      stripFiberWidthLE (criticalBackwardStrip b p J n) ((b⁻¹)^(n/2)/2))
    (hErr : 2*secondHigherVelocityError b ≤ initialVelocityMargin/2) :
    MovingArcs U (secondBaseDiameter b n) (initialVelocityMargin/2) 2 := by
  have hb₀ : 0 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let p (τ : ℝ) : Parameter := (α,a,τ)
  let e (i : InitialArcLabel) (r : Bool) := thirdHigherEndpoint b α a M m n i r
  let C (τ : ℝ) (i : InitialArcLabel) := thirdHigherCritical b (p τ) M m n ∩ initialArc (initialBandRadius b) τ i
  refine ⟨C,(fun i => e i false),(fun i => e i true),?_,?_,?_,?_,?_⟩
  · intro τ hτ i
    let S := thirdHigherArcLift b (p τ) M m n i
    obtain ⟨l,r,_,_,hlr,_,hS,_,_⟩ := thirdHigherArcLift_geometry b α τ hb (hwin hτ) hM hm hn hspace hgapH i (hctrl τ hτ)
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
      have h₂ := thirdHigherCritical_subset_second b (p τ) M m n hθ
      have h₁ := secondHigherCritical_subset_first b (p τ) M m h₂
      exact ⟨u,⟨⟨⟨hu,h₁⟩,h₂⟩,hθ⟩,rfl⟩
    · rintro ⟨u,⟨⟨⟨hu,_⟩,_⟩,hθ⟩,rfl⟩
      exact ⟨hθ,u,hu,rfl⟩
  · intro τ hτ i
    have he := (thirdHigherEndpoint_mem_and_zero b α τ hb (hwin hτ) hM hm hn hspace hgapH i false (hctrl τ hτ)).1
    have hδ := initialBandRadius_pos_le hb
    have hl := initialEndpoint_fundamental hδ.1.le hδ.2 (hwin hτ) i false
    have hr := initialEndpoint_fundamental hδ.1.le hδ.2 (hwin hτ) i true
    exact ⟨hl.1.trans he.1.1.1.le,he.1.1.2.le.trans hr.2⟩
  · intro τ hτ i x hx y hy
    obtain ⟨hF,hB⟩ := hwidth τ hτ
    exact thirdHigherCritical_exponential_base_width b α τ hb (hwin hτ) hM hm hn hspace hgapH i
      (hctrl τ hτ) hF hB x hx y hy
  · intro τ hτ i
    obtain ⟨d,hd,he⟩ := thirdHigherEndpoint_velocity_close b α τ hb hM hm hn hspace hgapH hU hτ hwin hctrl i false
    have hmem := (thirdHigherEndpoint_mem_and_zero b α τ hb (hwin hτ) hM hm hn hspace hgapH i false (hctrl τ hτ)).1
    have hcrit : (e i false τ:UnitAddCircle)∈firstCritical b τ := by
      rw [firstCritical_four_arcs b τ hb (hwin hτ)]
      exact mem_iUnion.mpr ⟨i,e i false τ,hmem.1.1,rfl⟩
    have hs := firstCritical_explicit_phase_slope b τ hb (hwin hτ) hcrit
    exact ⟨d,hd,root_velocity_abs_le_two b _ _ hb hs he⟩
  · intro τ hτ i j hij
    have he := thirdHigherEndpoint_velocity_ordered b α τ hb hErr hM hm hn hspace hgapH hU hτ hwin hctrl hij false false
    change initialVelocityMargin/2 ≤ deriv (e j false) τ-deriv (e i false) τ
    change deriv (e i false) τ+initialVelocityMargin/2 < deriv (e j false) τ at he
    linarith only [he]

theorem thirdHigherMovingArcs_region (b α : ℝ) (hb : 24 ≤ b) {M m n L H : ℕ}
    (hM : 0 < M) (hm : M < m) (hn : m < n)
    (hspace : 80*(M+2) ≤ L+1) (hgapH : 80*(m+2) ≤ H+1)
    {U : Set ℝ} (hU : IsOpen U) (hwin : U⊆initialTwistWindow)
    (hctrl : ∀ t∈U, ThirdOverlapOrbitControl b (α,scaleAnisotropy b (by linarith),t) M m n L H)
    (hwidth : ∀ τ∈U,
      let p := (α,scaleAnisotropy b (by linarith),τ)
      let J := secondHigherCritical b p M m
      stripFiberWidthLE (criticalForwardStrip b p J n) ((b⁻¹)^(n/2)/2) ∧
      stripFiberWidthLE (criticalBackwardStrip b p J n) ((b⁻¹)^(n/2)/2))
    (hErr : 2*secondHigherVelocityError b ≤ initialVelocityMargin/2) {τ : ℝ} (hτ : τ∈U) :
    (thirdHigherMovingArcs b α hb hM hm hn hspace hgapH hU hwin hctrl hwidth hErr).region τ =
      thirdHigherCritical b (α,scaleAnisotropy b (by linarith),τ) M m n := by
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  change (⋃ i, thirdHigherCritical b p M m n ∩ initialArc (initialBandRadius b) τ i)=_
  ext x
  constructor
  · intro hx
    obtain ⟨_,hd⟩ := mem_iUnion.mp hx
    exact hd.1
  · intro hx
    have hc := firstHigherCritical_subset_initial b p M (secondHigherCritical_subset_first b p M m
      (thirdHigherCritical_subset_second b p M m n hx))
    rw [firstCritical_four_arcs b τ hb (hwin hτ)] at hc
    obtain ⟨i,hi⟩ := mem_iUnion.mp hc
    exact mem_iUnion.mpr ⟨i,hx,hi⟩

/-- Fourth-stage self-separation for the actual third region, with
a prescribed surviving radius and the two scalar budgets. -/
theorem thirdHigher_next_exclusion_cell (b α σ ε l r ρ : ℝ) (hb : 24 ≤ b)
    (hσ : 0 < σ) (hε : 0 ≤ ε) (hρ : 0 < ρ) {M m n L H : ℕ}
    (hM : 0 < M) (hm : M < m) (hn : m < n)
    (hspace : 80*(M+2) ≤ L+1) (hgapH : 80*(m+2) ≤ H+1)
    (hω : (α:UnitAddCircle)∈BaseDiophantine.good σ)
    {U : Set ℝ} (hU : IsOpen U) (hwin : U⊆initialTwistWindow) (hKU : Icc l r⊆U)
    (hctrl : ∀ t∈U, ThirdOverlapOrbitControl b (α,scaleAnisotropy b (by linarith),t) M m n L H)
    (hwidth : ∀ τ∈U,
      let p := (α,scaleAnisotropy b (by linarith),τ)
      let J := secondHigherCritical b p M m
      stripFiberWidthLE (criticalForwardStrip b p J n) ((b⁻¹)^(n/2)/2) ∧
      stripFiberWidthLE (criticalBackwardStrip b p J n) ((b⁻¹)^(n/2)/2))
    (hErr : 2*secondHigherVelocityError b ≤ initialVelocityMargin/2) (N : ℕ)
    (hgap : ε+secondBaseDiameter b n ≤ σ/(N:ℝ)^2)
    (hbudget : 128*(N:ℝ)*(ε+2*secondBaseDiameter b n+4*2*ρ)/(initialVelocityMargin/2) < r-l-4*ρ) :
    ∃ t, Ioo (t-2*ρ) (t+2*ρ)⊆Ioo l r ∧
      ∀ τ∈Ioo (t-2*ρ) (t+2*ρ), ∀ k : ℕ, 0 < k → k ≤ N →
        let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
        ∀ x∈thirdHigherCritical b p M m n, ∀ y∈thirdHigherCritical b p M m n,
          ε < dist y (x+(k:ℤ) • (α:UnitAddCircle)) := by
  obtain ⟨t,ht,h⟩ := (thirdHigherMovingArcs b α hb hM hm hn hspace hgapH hU hwin hctrl hwidth hErr).surviving_cell
    (by linarith only [initialVelocityMargin_pos]) (by norm_num) hKU hρ hσ hω N
    (secondBaseDiameter_pos b (by linarith) n).le hε hgap hbudget
  refine ⟨t,ht,?_⟩
  intro τ hτ k hk hkN
  dsimp only
  have hτU : τ∈U := hKU (Ioo_subset_Icc_self (ht hτ))
  have hh := h τ hτ k hk hkN
  rw [thirdHigherMovingArcs_region b α hb hM hm hn hspace hgapH hU hwin hctrl hwidth hErr hτU] at hh
  exact hh

/-- On one explicit open cell the actual third components have the
moving-arc data and both endpoint derivatives. The return-time bounds
and the cell radius are retained for the next exclusion. -/
theorem concrete_thirdMovingArcs_on_cell (σ : ℝ) (hσ : 0 < σ)
    (M L K₁ K₂ : ℕ) (hM : 0 < M) (hspace : 80*(M+2) ≤ L+1)
    (hK₁ : 64 ≤ K₁) (hK₂ : 0 < K₂) :
    ∃ B : ℝ, 24 ≤ B ∧ ∀ b ≥ B, ∀ α : ℝ, (α:UnitAddCircle)∈BaseDiophantine.good σ →
      ∃ (hb : 24 ≤ b) (m n : ℕ) (t : ℝ),
        let d := thirdMixedCellRadius b M L
        let U := Ioo (t-2*d) (t+2*d)
        let a := scaleAnisotropy b (by linarith)
        M < m ∧ 40*(M+2) ≤ m ∧ m ≤ firstNextReturnHorizon b M ∧ m < n ∧
        2*K₂*n ≤ thirdSelfHorizon b M ∧ 80*firstNextReturnHorizon b M ≤ n ∧
        0 < d ∧ 0 < volume U ∧ U⊆Ioo (1/8) (3/8) ∧
        ∃ D : MovingArcs U (secondBaseDiameter b n) (initialVelocityMargin/2) 2,
          ∀ τ∈U,
            D.region τ=thirdHigherCritical b (α,a,τ) M m n ∧
            ThirdOverlapOrbitControl b (α,a,τ) M m n L (2*K₁*m) ∧
            ThirdSeedSeparationData b (α,a,τ) M m n L (2*K₁*m) (2*K₂*n) ∧
            (∀ i r, ∃ v, HasDerivAt (thirdHigherEndpoint b α a M m n i r) v τ ∧
              |v-(-(BaseSine.slope (thirdHigherEndpoint b α a M m n i r τ:UnitAddCircle))⁻¹)|
                ≤ secondHigherVelocityError b) ∧
            ∀ (i j : InitialArcLabel) (r s : Bool), initialVelocityRank i < initialVelocityRank j →
              deriv (thirdHigherEndpoint b α a M m n i r) τ+initialVelocityMargin/2 <
                deriv (thirdHigherEndpoint b α a M m n j s) τ := by
  obtain ⟨A,hA,h⟩ := concrete_thirdStrips_width_on_cell σ hσ M L K₁ K₂ hM hspace hK₁ hK₂
  let Q := ((4*608)/Real.pi)/initialVelocityMargin
  refine ⟨max A Q,hA.trans (le_max_left _ _),?_⟩
  intro b hb α hα
  obtain ⟨hb',m,n,t,hm,htime,hmN,hn,hnup,hnlow,hH,hd,hU,hμ,hsub,hgeo⟩ :=
    h b ((le_max_left _ _).trans hb) α hα
  let d := thirdMixedCellRadius b M L
  let U := Ioo (t-2*d) (t+2*d)
  have hwin : U⊆initialTwistWindow := fun _ hτ => Ioo_subset_Icc_self (hsub hτ)
  have hctrl := fun τ (hτ : τ∈U) => (hgeo τ hτ).1
  have hwidth := fun τ (hτ : τ∈U) => (hgeo τ hτ).2.2
  have hErr : 2*secondHigherVelocityError b ≤ initialVelocityMargin/2 :=
    velocityError_halved_gap b 608 hb' (by norm_num) ((le_max_right _ _).trans hb)
  let D := thirdHigherMovingArcs b α hb' hM hm hn hspace hH hU hwin hctrl hwidth hErr
  refine ⟨hb',m,n,t,hm,htime,hmN,hn,hnup,hnlow,hd,hμ,hsub,D,?_⟩
  intro τ hτ
  exact ⟨thirdHigherMovingArcs_region b α hb' hM hm hn hspace hH hU hwin hctrl hwidth hErr hτ,
    hctrl τ hτ,(hgeo τ hτ).2.1,
    fun i r => thirdHigherEndpoint_velocity_close b α τ hb' hM hm hn hspace hH hU hτ hwin hctrl i r,
    fun i j r s hRank => thirdHigherEndpoint_velocity_ordered b α τ hb' hErr hM hm hn hspace hH
      hU hτ hwin hctrl hRank r s⟩

#print axioms concrete_thirdMovingArcs_on_cell
#print axioms thirdHigherMovingArcs_region
#print axioms thirdHigher_next_exclusion_cell

end
end AutonomousStrange.BaseProjective
