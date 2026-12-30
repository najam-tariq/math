import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveFifthEndpointVelocity

namespace AutonomousStrange.BaseProjective

open Set MeasureTheory
noncomputable section

/-- The actual fifth intervals instantiate the reusable sine
moving-arc construction for the next exclusion. -/
def fifthHigherMovingArcs (b α : ℝ) (hb : 24 ≤ b) {M m n q r L H Q P : ℕ}
    (hM : 0 < M) (hm : M < m) (hn : m < n) (hq : n < q) (hr : q < r)
    (hL : 120*(M+2) ≤ L+1) (hH : 120*(m+2) ≤ H+1) (hQ : 120*(n+2) ≤ Q+1)
    (hP : 120*(q+2) ≤ P+1)
    {U : Set ℝ} (hU : IsOpen U) (hwin : U⊆initialTwistWindow)
    (hctrl : ∀ τ∈U, FifthOverlapOrbitControl b (α,scaleAnisotropy b (by linarith),τ)
      M m n q r L H Q P)
    (hwidth : ∀ τ∈U,
      let p := (α,scaleAnisotropy b (by linarith),τ)
      let J := fourthHigherCritical b p M m n q
      stripFiberWidthLE (criticalForwardStrip b p J r) ((b⁻¹)^(r/2)/2) ∧
      stripFiberWidthLE (criticalBackwardStrip b p J r) ((b⁻¹)^(r/2)/2))
    (hErr : 2*secondHigherVelocityError b ≤ initialVelocityMargin/2) :
    MovingArcs U (secondBaseDiameter b r) (initialVelocityMargin/2) 2 := by
  have hb₀ : 0 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let p (τ : ℝ) : Parameter := (α,a,τ)
  let e (i : InitialArcLabel) (side : Bool) := fifthHigherEndpoint b α a M m n q r i side
  let C (τ : ℝ) (i : InitialArcLabel) := fifthHigherCritical b (p τ) M m n q r ∩ initialArc (initialBandRadius b) τ i
  refine movingArcs_of_sine_endpoints b hb hwin hErr C (fun i => e i false) (fun i => e i true)
    ?_ ?_ ?_ ?_ ?_
  · intro τ hτ i
    let S := fifthHigherArcLift b (p τ) M m n q r i
    obtain ⟨l,uR,_,_,hlr,_,hS,_,_⟩ := fifthHigherArcLift_geometry b α τ hb (hwin hτ)
      hM hm hn hq hr hL hH hQ hP i (hctrl τ hτ)
    change S=Ioo l uR at hS
    have hl : e i false τ=l := by change sInf S=l; rw [hS,csInf_Ioo hlr]
    have hR : e i true τ=uR := by change sSup S=uR; rw [hS,csSup_Ioo hlr]
    change e i false τ < e i true τ ∧
      C τ i = ((↑) : ℝ→UnitAddCircle) '' Ioo (e i false τ) (e i true τ)
    refine ⟨by rw [hl,hR]; exact hlr,?_⟩
    rw [hl,hR,←hS]
    ext θ
    constructor
    · rintro ⟨hθ,⟨u,hu,rfl⟩⟩
      have h₄ := fifthHigherCritical_subset_fourth b (p τ) M m n q r hθ
      have h₃ := fourthHigherCritical_subset_third b (p τ) M m n q h₄
      have h₂ := thirdHigherCritical_subset_second b (p τ) M m n h₃
      have h₁ := secondHigherCritical_subset_first b (p τ) M m h₂
      exact ⟨u,⟨⟨⟨⟨⟨hu,h₁⟩,h₂⟩,h₃⟩,h₄⟩,hθ⟩,rfl⟩
    · rintro ⟨u,⟨⟨⟨⟨⟨hu,_⟩,_⟩,_⟩,_⟩,hθ⟩,rfl⟩
      exact ⟨hθ,u,hu,rfl⟩
  · intro τ hτ i
    have he := (fifthHigherEndpoint_mem_and_zero b α τ hb (hwin hτ)
      hM hm hn hq hr hL hH hQ hP i false (hctrl τ hτ)).1
    have hδ := initialBandRadius_pos_le hb
    have hl := initialEndpoint_fundamental hδ.1.le hδ.2 (hwin hτ) i false
    have hR := initialEndpoint_fundamental hδ.1.le hδ.2 (hwin hτ) i true
    exact ⟨hl.1.trans he.1.1.1.1.1.le,he.1.1.1.1.2.le.trans hR.2⟩
  · intro τ hτ i x hx y hy
    obtain ⟨hF,hB⟩ := hwidth τ hτ
    exact fifthHigherCritical_exponential_base_width b α τ hb (hwin hτ)
      hM hm hn hq hr hL hH hQ hP i (hctrl τ hτ) hF hB x hx y hy
  · intro τ hτ i
    have he := (fifthHigherEndpoint_mem_and_zero b α τ hb (hwin hτ)
      hM hm hn hq hr hL hH hQ hP i false (hctrl τ hτ)).1
    exact ⟨e i false τ,he.1.1.1.1,rfl⟩
  · intro τ hτ i
    exact fifthHigherEndpoint_velocity_close b α τ hb hM hm hn hq hr hL hH hQ hP
      hU hτ hwin hctrl i false

theorem fifthHigherMovingArcs_region (b α : ℝ) (hb : 24 ≤ b) {M m n q r L H Q P : ℕ}
    (hM : 0 < M) (hm : M < m) (hn : m < n) (hq : n < q) (hr : q < r)
    (hL : 120*(M+2) ≤ L+1) (hH : 120*(m+2) ≤ H+1) (hQ : 120*(n+2) ≤ Q+1)
    (hP : 120*(q+2) ≤ P+1)
    {U : Set ℝ} (hU : IsOpen U) (hwin : U⊆initialTwistWindow)
    (hctrl : ∀ τ∈U, FifthOverlapOrbitControl b (α,scaleAnisotropy b (by linarith),τ)
      M m n q r L H Q P)
    (hwidth : ∀ τ∈U,
      let p := (α,scaleAnisotropy b (by linarith),τ)
      let J := fourthHigherCritical b p M m n q
      stripFiberWidthLE (criticalForwardStrip b p J r) ((b⁻¹)^(r/2)/2) ∧
      stripFiberWidthLE (criticalBackwardStrip b p J r) ((b⁻¹)^(r/2)/2))
    (hErr : 2*secondHigherVelocityError b ≤ initialVelocityMargin/2) {τ : ℝ} (hτ : τ∈U) :
    (fifthHigherMovingArcs b α hb hM hm hn hq hr hL hH hQ hP hU hwin hctrl hwidth hErr).region τ =
      fifthHigherCritical b (α,scaleAnisotropy b (by linarith),τ) M m n q r := by
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  change (⋃ i, fifthHigherCritical b p M m n q r ∩ initialArc (initialBandRadius b) τ i)=_
  ext x
  constructor
  · intro hx
    obtain ⟨_,hh⟩ := mem_iUnion.mp hx
    exact hh.1
  · intro hx
    have h₄ := fifthHigherCritical_subset_fourth b p M m n q r hx
    have h₃ := fourthHigherCritical_subset_third b p M m n q h₄
    have h₂ := thirdHigherCritical_subset_second b p M m n h₃
    have h₁ := secondHigherCritical_subset_first b p M m h₂
    have h₀ := firstHigherCritical_subset_initial b p M h₁
    rw [firstCritical_four_arcs b τ hb (hwin hτ)] at h₀
    obtain ⟨i,hi⟩ := mem_iUnion.mp h₀
    exact mem_iUnion.mpr ⟨i,hx,hi⟩

/-- Concrete fifth endpoint motion and moving-arc data, retaining
the selected time bounds and earlier quantitative gap data. -/
theorem concrete_fifthMovingArcs_on_cell (σ : ℝ) (hσ : 0 < σ)
    (M L K₁ K₂ K₃ K₄ : ℕ) (hM : 0 < M) (hL : 120*(M+2) ≤ L+1)
    (hK₁ : 64 ≤ K₁) (hK₂ : 64 ≤ K₂) (hK₃ : 64 ≤ K₃) (hK₄ : 0 < K₄) :
    ∃ B : ℝ, 24 ≤ B ∧ ∀ b ≥ B, ∀ α : ℝ, (α:UnitAddCircle)∈BaseDiophantine.good σ →
      ∃ (hb : 24 ≤ b) (m n q r : ℕ) (v : ℝ),
        let e := fifthMixedCellRadius b M m n L
        let U := Ioo (v-2*e) (v+2*e)
        let a := scaleAnisotropy b (by linarith)
        M < m ∧ 40*(M+2) ≤ m ∧ m ≤ firstNextReturnHorizon b M ∧ m < n ∧
        80*firstNextReturnHorizon b M ≤ n ∧ 2*K₂*n ≤ thirdSelfHorizon b M ∧ n < q ∧
        128*thirdSelfHorizon b M ≤ q ∧ 2*K₃*q ≤ fourthSelfHorizon b M ∧
        FifthReturnTimeBounds b M q K₄ r ∧ 0 < e ∧ 0 < volume U ∧ U⊆Ioo (1/8) (3/8) ∧
        ∃ D : MovingArcs U (secondBaseDiameter b r) (initialVelocityMargin/2) 2,
          ∀ τ∈U,
            let p : Parameter := (α,a,τ)
            D.region τ=fifthHigherCritical b p M m n q r ∧
            FifthOverlapOrbitControl b p M m n q r L (2*K₁*m) (2*K₂*n) (2*K₃*q) ∧
            thirdRegionSelfSeparation b p M m n (fourthSelfHorizon b M) ∧
            (∀ k : ℕ, 0 < k → k ≤ fifthSelfHorizon b M →
              ∀ x∈fourthHigherCritical b p M m n q, ∀ y∈fourthHigherCritical b p M m n q,
                10*secondBaseDiameter b q < dist y (x+(k:ℤ) • (α:UnitAddCircle))) ∧
            (∀ i side, ∃ u, HasDerivAt (fifthHigherEndpoint b α a M m n q r i side) u τ ∧
              |u-(-(BaseSine.slope (fifthHigherEndpoint b α a M m n q r i side τ:UnitAddCircle))⁻¹)|
                ≤ secondHigherVelocityError b) := by
  have hL' : 80*(M+2) ≤ L+1 := by omega
  obtain ⟨A,hA,h⟩ := concrete_fifth_with_fixed_seeds σ hσ M L K₁ K₂ K₃ K₄
    hM hL' hK₁ hK₂ hK₃ hK₄
  let E := ((4*608)/Real.pi)/initialVelocityMargin
  refine ⟨max A E,hA.trans (le_max_left _ _),?_⟩
  intro b hb α hα
  obtain ⟨hb',m,n,q,r,v,hm,htime,hmN,hn,hnlow,hnup,hq,hqlow,hqup,hr,hrlow,hrP,hrup,he,hU,hμ,hsub,hgeo⟩ :=
    h b ((le_max_left _ _).trans hb) α hα
  let e := fifthMixedCellRadius b M m n L
  let U := Ioo (v-2*e) (v+2*e)
  have hwin : U⊆initialTwistWindow := fun _ hτ => Ioo_subset_Icc_self (hsub hτ)
  have hR : FifthReturnTimeBounds b M q K₄ r := ⟨hr,hrlow,hrP,hrup⟩
  have hmul₁ : 128*m ≤ 2*K₁*m := Nat.mul_le_mul_right _ (by omega)
  have hmul₂ : 128*n ≤ 2*K₂*n := Nat.mul_le_mul_right _ (by omega)
  have hmul₃ : 128*q ≤ 2*K₃*q := Nat.mul_le_mul_right _ (by omega)
  have hH : 120*(m+2) ≤ 2*K₁*m+1 := by omega
  have hQ : 120*(n+2) ≤ 2*K₂*n+1 := by omega
  have hP : 120*(q+2) ≤ 2*K₃*q+1 := by omega
  have hqr : 128*(128*q) ≤ r := (Nat.mul_le_mul_left _ (hmul₃.trans hqup)).trans hrlow
  have hrTime : 80*(M+m+n+q+8) ≤ r := by omega
  have hctrl (τ : ℝ) (hτ : τ∈U) :=
    fifthOrbit_of_selected_time b α τ hb' (hwin hτ) hM hm hn hq htime hL' hK₁ hK₂ hK₃ hK₄
      hqup hR (hgeo τ hτ).1 (hgeo τ hτ).2.1 (hgeo τ hτ).2.2.2 (hgeo τ hτ).2.2.1
  have hwidth (τ : ℝ) (hτ : τ∈U) := fifthStrips_exponential_fiber_width b α τ hb' hL'
    hH hQ hP hrTime (hctrl τ hτ)
  have hErr : 2*secondHigherVelocityError b ≤ initialVelocityMargin/2 :=
    velocityError_halved_gap b 608 hb' (by norm_num) ((le_max_right _ _).trans hb)
  let D := fifthHigherMovingArcs b α hb' hM hm hn hq hr hL hH hQ hP hU hwin hctrl hwidth hErr
  refine ⟨hb',m,n,q,r,v,hm,htime,hmN,hn,hnlow,hnup,hq,hqlow,hqup,hR,he,hμ,hsub,D,?_⟩
  intro τ hτ
  exact ⟨fifthHigherMovingArcs_region b α hb' hM hm hn hq hr hL hH hQ hP hU hwin hctrl hwidth hErr hτ,
    hctrl τ hτ,(hgeo τ hτ).2.1,(hgeo τ hτ).2.2.1,
    fun i side => fifthHigherEndpoint_velocity_close b α τ hb'
      hM hm hn hq hr hL hH hQ hP hU hτ hwin hctrl i side⟩

#print axioms fifthHigherMovingArcs_region
#print axioms concrete_fifthMovingArcs_on_cell

end
end AutonomousStrange.BaseProjective
