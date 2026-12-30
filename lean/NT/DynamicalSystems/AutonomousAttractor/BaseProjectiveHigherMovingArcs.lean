import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveMovingArcExclusion
import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveSecondEndpointVelocity

namespace AutonomousStrange.BaseProjective

open Set
noncomputable section

theorem velocityError_halved_gap (b C : ℝ) (hb : 24 ≤ b) (hC : 0 ≤ C)
    (hlarge : ((4*C)/Real.pi)/initialVelocityMargin ≤ b) :
    2*((C/Real.pi)*(b⁻¹)^2) ≤ initialVelocityMargin/2 := by
  have hb₀ : 0 < b := by linarith
  have hη := initialVelocityMargin_pos
  have hk := (div_le_iff₀ hη).mp hlarge
  have hi : b⁻¹ ≤ 1 := (inv_lt_one₀ hb₀).mpr (by linarith) |>.le
  have his : (b⁻¹)^2 ≤ b⁻¹ := by
    simpa only [pow_two,mul_one] using mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hb₀.le)
  have hmid := mul_le_mul_of_nonneg_left his (show 0 ≤ C/Real.pi by positivity)
  have hsmall : (C/Real.pi)*b⁻¹ ≤ initialVelocityMargin/4 := by
    rw [← div_eq_mul_inv]
    apply (div_le_iff₀ hb₀).mpr
    rw [show C/Real.pi=((4*C)/Real.pi)/4 by ring,
      show initialVelocityMargin/4*b=(b*initialVelocityMargin)/4 by ring]
    exact div_le_div_of_nonneg_right hk (by norm_num)
  linarith only [hmid,hsmall]

theorem root_velocity_abs_le_two (b s d : ℝ) (hb : 24 ≤ b) (hs : Real.pi/2 ≤ |s|)
    (hd : |d-(-s⁻¹)| ≤ (608/Real.pi)*(b⁻¹)^2) : |d| ≤ 2 := by
  have hb₀ : 0 < b := by linarith
  have hπ : 0 < Real.pi := Real.pi_pos
  have hs' : 1 ≤ |s| := by linarith only [hs,Real.pi_gt_three]
  have hInv : |s⁻¹| ≤ 1 := by rw [abs_inv]; exact inv_le_one_of_one_le₀ hs'
  have hi : b⁻¹ ≤ (1/24:ℝ) := by
    rw [← one_div]
    exact (div_le_iff₀ hb₀).mpr (by linarith)
  have he : (608/Real.pi)*(b⁻¹)^2 ≤ 1 := by
    have h₁ := pow_le_pow_left₀ (inv_nonneg.mpr hb₀.le) hi 2
    have h₂ : 608/Real.pi ≤ (608/3:ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) Real.pi_gt_three.le
    have hh := mul_le_mul h₂ h₁ (by positivity : 0 ≤ (b⁻¹)^2) (by norm_num : 0 ≤ (608/3:ℝ))
    exact hh.trans (by norm_num)
  have hInv' : |-s⁻¹| ≤ 1 := by simpa only [abs_neg] using hInv
  have h := (abs_add_le (d-(-s⁻¹)) (-s⁻¹)).trans (add_le_add (hd.trans he) hInv')
  rw [sub_add_cancel] at h
  linarith only [h]

/-- The actual first projected intervals, with their verified left
endpoint speeds, instantiate the common exclusion theorem. -/
def firstHigherMovingArcs (b α : ℝ) (hb : 24 ≤ b) {M : ℕ} (hM : 0 < M)
    {U : Set ℝ} (hU : IsOpen U) (hwin : U⊆initialTwistWindow)
    (hNR : ∀ τ∈U, initialNoShortReturn b τ (α:UnitAddCircle) M)
    (hErr : 2*firstHigherVelocityError b ≤ initialVelocityMargin/2) :
    MovingArcs U (firstHigherWidth b M) (initialVelocityMargin/2) 2 := by
  have hb₀ : 0 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let p (τ : ℝ) : Parameter := (α,a,τ)
  let e (i : InitialArcLabel) (r : Bool) := firstHigherEndpoint b α a M i r
  let C (τ : ℝ) (i : InitialArcLabel) := firstHigherCritical b (p τ) M ∩ initialArc (initialBandRadius b) τ i
  refine ⟨C,(fun i => e i false),(fun i => e i true),?_,?_,?_,?_,?_⟩
  · intro τ hτ i
    let S := firstHigherArcLift b (p τ) M i
    obtain ⟨he,hlt⟩ := firstHigherArcLift_eq_Ioo b α τ hb (hwin hτ) hM (hNR τ hτ) i
    change S=Ioo (e i false τ) (e i true τ) at he
    refine ⟨hlt,?_⟩
    rw [← he]
    ext θ
    constructor
    · rintro ⟨hθ,⟨u,hu,rfl⟩⟩
      exact ⟨u,⟨hu,hθ⟩,rfl⟩
    · rintro ⟨u,⟨hu,hθ⟩,rfl⟩
      exact ⟨hθ,u,hu,rfl⟩
  · intro τ hτ i
    have he := (firstHigherEndpoint_mem_and_zero b α τ hb (hwin hτ) hM (hNR τ hτ) i false).1
    have hδ := initialBandRadius_pos_le hb
    have hl := initialEndpoint_fundamental hδ.1.le hδ.2 (hwin hτ) i false
    have hr := initialEndpoint_fundamental hδ.1.le hδ.2 (hwin hτ) i true
    exact ⟨hl.1.trans he.1.le,he.2.le.trans hr.2⟩
  · intro τ hτ i x hx y hy
    exact firstHigherCritical_exponential_base_width b α τ hb (hwin hτ) hM (hNR τ hτ) i
      hx.1 hy.1 hx.2 hy.2
  · intro τ hτ i
    obtain ⟨d,hd,he⟩ := firstHigherEndpoint_velocity_close b α τ hb hM hU hτ hwin hNR i false
    have hmem := (firstHigherEndpoint_mem_and_zero b α τ hb (hwin hτ) hM (hNR τ hτ) i false).1
    have hcrit : (e i false τ:UnitAddCircle)∈firstCritical b τ := by
      rw [firstCritical_four_arcs b τ hb (hwin hτ)]
      exact mem_iUnion.mpr ⟨i,e i false τ,hmem,rfl⟩
    have hs := firstCritical_explicit_phase_slope b τ hb (hwin hτ) hcrit
    refine ⟨d,hd,root_velocity_abs_le_two b _ _ hb hs (he.trans ?_)⟩
    unfold firstHigherVelocityError
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) Real.pi_pos.le) (by positivity)
  · intro τ hτ i j hij
    have he := firstHigherEndpoint_velocity_ordered b α τ hb hErr hM hU hτ hwin hNR hij false false
    change initialVelocityMargin/2 ≤ deriv (e j false) τ-deriv (e i false) τ
    change deriv (e i false) τ+initialVelocityMargin/2 < deriv (e j false) τ at he
    linarith only [he]

theorem firstHigherMovingArcs_region (b α : ℝ) (hb : 24 ≤ b) {M : ℕ} (hM : 0 < M)
    {U : Set ℝ} (hU : IsOpen U) (hwin : U⊆initialTwistWindow)
    (hNR : ∀ τ∈U, initialNoShortReturn b τ (α:UnitAddCircle) M)
    (hErr : 2*firstHigherVelocityError b ≤ initialVelocityMargin/2)
    {τ : ℝ} (hτ : τ∈U) :
    (firstHigherMovingArcs b α hb hM hU hwin hNR hErr).region τ =
      firstHigherCritical b (α,scaleAnisotropy b (by linarith),τ) M := by
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  change (⋃ i, firstHigherCritical b p M ∩ initialArc (initialBandRadius b) τ i)=_
  ext x
  constructor
  · intro hx
    obtain ⟨_,hd⟩ := mem_iUnion.mp hx
    exact hd.1
  · intro hx
    have hc := firstHigherCritical_subset_initial b p M hx
    rw [firstCritical_four_arcs b τ hb (hwin hτ)] at hc
    obtain ⟨i,hi⟩ := mem_iUnion.mp hc
    exact mem_iUnion.mpr ⟨i,hx,hi⟩

def secondBaseDiameter (b : ℝ) (m : ℕ) : ℝ := (8/Real.pi)*(b⁻¹)^(m/2)

theorem secondBaseDiameter_pos (b : ℝ) (hb : 0 < b) (m : ℕ) : 0 < secondBaseDiameter b m := by
  unfold secondBaseDiameter
  positivity

/-- The interval and velocity witnesses at I₂ give the same data
without imposing any further hypotheses on its interval geometry. -/
def secondHigherMovingArcs (b α : ℝ) (hb : 24 ≤ b) {M m L : ℕ}
    (hM : 0 < M) (hm : M < m) (hspace : 40*(M+2) ≤ L+1) (htime : 40*(M+2) ≤ m)
    {U : Set ℝ} (hU : IsOpen U) (hwin : U⊆initialTwistWindow)
    (hctrl : ∀ τ∈U, SecondOverlapOrbitControl b (α,scaleAnisotropy b (by linarith),τ) M m L)
    (hErr : 2*secondHigherVelocityError b ≤ initialVelocityMargin/2) :
    MovingArcs U (secondBaseDiameter b m) (initialVelocityMargin/2) 2 := by
  have hb₀ : 0 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let p (τ : ℝ) : Parameter := (α,a,τ)
  let e (i : InitialArcLabel) (r : Bool) := secondHigherEndpoint b α a M m i r
  let C (τ : ℝ) (i : InitialArcLabel) := secondHigherCritical b (p τ) M m ∩ initialArc (initialBandRadius b) τ i
  have hL : 7*(M+2) ≤ L := by omega
  refine ⟨C,(fun i => e i false),(fun i => e i true),?_,?_,?_,?_,?_⟩
  · intro τ hτ i
    let S := secondHigherArcLift b (p τ) M m i
    obtain ⟨l,r,_,_,hlr,_,hS,_,_⟩ := secondHigherArcLift_geometry b α τ hb (hwin hτ) hM hm hL i (hctrl τ hτ)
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
      exact ⟨u,⟨⟨hu,secondHigherCritical_subset_first b (p τ) M m hθ⟩,hθ⟩,rfl⟩
    · rintro ⟨u,⟨⟨hu,_⟩,hθ⟩,rfl⟩
      exact ⟨hθ,u,hu,rfl⟩
  · intro τ hτ i
    have he := (secondHigherEndpoint_mem_and_zero b α τ hb (hwin hτ) hM hm hL i false (hctrl τ hτ)).1
    have hδ := initialBandRadius_pos_le hb
    have hl := initialEndpoint_fundamental hδ.1.le hδ.2 (hwin hτ) i false
    have hr := initialEndpoint_fundamental hδ.1.le hδ.2 (hwin hτ) i true
    exact ⟨hl.1.trans he.1.1.le,he.1.2.le.trans hr.2⟩
  · intro τ hτ i x hx y hy
    exact secondHigherCritical_exponential_base_width b α τ hb (hwin hτ) hM hm hspace htime i
      (hctrl τ hτ) x hx y hy
  · intro τ hτ i
    obtain ⟨d,hd,he⟩ := secondHigherEndpoint_velocity_close b α τ hb hM hm hL hU hτ hwin hctrl i false
    have hmem := (secondHigherEndpoint_mem_and_zero b α τ hb (hwin hτ) hM hm hL i false (hctrl τ hτ)).1
    have hcrit : (e i false τ:UnitAddCircle)∈firstCritical b τ := by
      rw [firstCritical_four_arcs b τ hb (hwin hτ)]
      exact mem_iUnion.mpr ⟨i,e i false τ,hmem.1,rfl⟩
    have hs := firstCritical_explicit_phase_slope b τ hb (hwin hτ) hcrit
    exact ⟨d,hd,root_velocity_abs_le_two b _ _ hb hs he⟩
  · intro τ hτ i j hij
    have he := secondHigherEndpoint_velocity_ordered b α τ hb hErr hM hm hL hU hτ hwin hctrl hij false false
    change initialVelocityMargin/2 ≤ deriv (e j false) τ-deriv (e i false) τ
    change deriv (e i false) τ+initialVelocityMargin/2 < deriv (e j false) τ at he
    linarith only [he]

theorem secondHigherMovingArcs_region (b α : ℝ) (hb : 24 ≤ b) {M m L : ℕ}
    (hM : 0 < M) (hm : M < m) (hspace : 40*(M+2) ≤ L+1) (htime : 40*(M+2) ≤ m)
    {U : Set ℝ} (hU : IsOpen U) (hwin : U⊆initialTwistWindow)
    (hctrl : ∀ t∈U, SecondOverlapOrbitControl b (α,scaleAnisotropy b (by linarith),t) M m L)
    (hErr : 2*secondHigherVelocityError b ≤ initialVelocityMargin/2) {τ : ℝ} (hτ : τ∈U) :
    (secondHigherMovingArcs b α hb hM hm hspace htime hU hwin hctrl hErr).region τ =
      secondHigherCritical b (α,scaleAnisotropy b (by linarith),τ) M m := by
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  change (⋃ i, secondHigherCritical b p M m ∩ initialArc (initialBandRadius b) τ i)=_
  ext x
  constructor
  · intro hx
    obtain ⟨_,hd⟩ := mem_iUnion.mp hx
    exact hd.1
  · intro hx
    have hc := firstHigherCritical_subset_initial b p M (secondHigherCritical_subset_first b p M m hx)
    rw [firstCritical_four_arcs b τ hb (hwin hτ)] at hc
    obtain ⟨i,hi⟩ := mem_iUnion.mp hc
    exact mem_iUnion.mpr ⟨i,hx,hi⟩

/-- Next-step self-separation of I₂, with a prescribed surviving
radius and with the two scalar budgets stated explicitly. -/
theorem secondHigher_next_exclusion_cell (b α σ ε l r ρ : ℝ) (hb : 24 ≤ b)
    (hσ : 0 < σ) (hε : 0 ≤ ε) (hρ : 0 < ρ) {M m L : ℕ}
    (hM : 0 < M) (hm : M < m) (hspace : 40*(M+2) ≤ L+1) (htime : 40*(M+2) ≤ m)
    (hω : (α:UnitAddCircle)∈BaseDiophantine.good σ)
    {U : Set ℝ} (hU : IsOpen U) (hwin : U⊆initialTwistWindow) (hKU : Icc l r⊆U)
    (hctrl : ∀ t∈U, SecondOverlapOrbitControl b (α,scaleAnisotropy b (by linarith),t) M m L)
    (hErr : 2*secondHigherVelocityError b ≤ initialVelocityMargin/2) (N : ℕ)
    (hgap : ε+secondBaseDiameter b m ≤ σ/(N:ℝ)^2)
    (hbudget : 128*(N:ℝ)*(ε+2*secondBaseDiameter b m+4*2*ρ)/(initialVelocityMargin/2) < r-l-4*ρ) :
    ∃ t, Ioo (t-2*ρ) (t+2*ρ)⊆Ioo l r ∧
      ∀ τ∈Ioo (t-2*ρ) (t+2*ρ), ∀ n : ℕ, 0 < n → n ≤ N →
        let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
        ∀ x∈secondHigherCritical b p M m, ∀ y∈secondHigherCritical b p M m,
          ε < dist y (x+(n:ℤ) • (α:UnitAddCircle)) := by
  obtain ⟨t,ht,h⟩ := (secondHigherMovingArcs b α hb hM hm hspace htime hU hwin hctrl hErr).surviving_cell
    (by linarith only [initialVelocityMargin_pos]) (by norm_num) hKU hρ hσ hω N
    (secondBaseDiameter_pos b (by linarith) m).le hε hgap hbudget
  refine ⟨t,ht,?_⟩
  intro τ hτ n hn hnN
  dsimp only
  have hτU : τ∈U := hKU (Ioo_subset_Icc_self (ht hτ))
  have hh := h τ hτ n hn hnN
  rw [secondHigherMovingArcs_region b α hb hM hm hspace htime hU hwin hctrl hErr hτU] at hh
  exact hh

#print axioms velocityError_halved_gap
#print axioms firstHigherMovingArcs_region
#print axioms secondHigherMovingArcs_region
#print axioms secondHigher_next_exclusion_cell

end
end AutonomousStrange.BaseProjective
