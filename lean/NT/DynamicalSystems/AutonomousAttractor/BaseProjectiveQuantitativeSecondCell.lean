import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveHigherMovingArcs

namespace AutonomousStrange.BaseProjective

open Set
noncomputable section

def firstHigherCellRadius (b : ℝ) (M L : ℕ) : ℝ :=
  min (initialTwistCellRadius L/16)
    (initialTwistCellRadius L*initialVelocityMargin/(8192*(firstNextReturnHorizon b M:ℝ)))

def secondOrbitCellRadius (b : ℝ) (M L : ℕ) : ℝ :=
  min (firstHigherCellRadius b M L) (1/(16*b))

theorem firstHigherCellRadius_pos (b : ℝ) (hb : 24 ≤ b) {M L : ℕ} (hL : 0 < L) :
    0 < firstHigherCellRadius b M L := by
  have hN : 0 < firstNextReturnHorizon b M :=
    (pow_pos (by decide : 0 < (4:ℕ)) _).trans_le (firstNextReturnHorizon_bounds b hb M).1
  have hN' : 0 < (firstNextReturnHorizon b M:ℝ) := by exact_mod_cast hN
  have hr := initialTwistCellRadius_pos hL
  have hη := initialVelocityMargin_pos
  exact lt_min (by positivity) (by positivity)

theorem secondOrbitCellRadius_pos (b : ℝ) (hb : 24 ≤ b) {M L : ℕ} (hL : 0 < L) :
    0 < secondOrbitCellRadius b M L := by
  have hb₀ : 0 < b := by linarith
  exact lt_min (firstHigherCellRadius_pos b hb hL) (by positivity)

/-- The first higher exclusion leaves a cell whose radius is controlled
below in terms of the explicit return horizon. -/
theorem concrete_firstHigher_surviving_cell (σ : ℝ) (hσ : 0 < σ)
    (M L : ℕ) (hM : 0 < M) (hML : M ≤ L) :
    ∃ B : ℝ, 24 ≤ B ∧ ∀ b ≥ B, ∀ α : ℝ, (α:UnitAddCircle)∈BaseDiophantine.good σ →
      ∃ (hb : 24 ≤ b) (t : ℝ),
        let d := firstHigherCellRadius b M L
        let U := Ioo (t-2*d) (t+2*d)
        U⊆Ioo (1/8) (3/8) ∧
        ∀ τ∈U,
          let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
          (∀ n : ℕ, 0 < n → n ≤ L → ∀ x∈firstCritical b τ, ∀ y∈firstCritical b τ,
            30/b < dist y (x+(n:ℤ) • (α:UnitAddCircle))) ∧
          ∀ n : ℕ, 0 < n → n ≤ firstNextReturnHorizon b M →
            ∀ x∈firstHigherCritical b p M, ∀ y∈firstHigherCritical b p M,
              10*firstHigherWidth b M < dist y (x+(n:ℤ) • (α:UnitAddCircle)) := by
  have hη := initialVelocityMargin_pos
  have hL := hM.trans_le hML
  let ρ₀ := initialTwistCellRadius L
  have hρ := initialTwistCellRadius_pos hL
  have hLr : 0 < (L:ℝ) := by exact_mod_cast hL
  let B₀ := 33*(L:ℝ)^2/σ
  let B₁ := 147456*(L:ℝ)/initialVelocityMargin
  let B₂ := (1280/Real.pi)/initialVelocityMargin
  let B₃ := 132/σ
  let B₄ := 147456/(ρ₀*initialVelocityMargin)
  let B := 24+B₀+B₁+B₂+B₃+B₄
  have h₀ : 0 ≤ B₀ := by positivity
  have h₁ : 0 ≤ B₁ := by positivity
  have h₂ : 0 ≤ B₂ := by positivity
  have h₃ : 0 ≤ B₃ := by positivity
  have h₄ : 0 ≤ B₄ := by positivity
  have hB : 24 ≤ B := by dsimp only [B]; linarith only [h₀,h₁,h₂,h₃,h₄]
  refine ⟨B,hB,?_⟩
  intro b hb α hω
  have hb₂₄ := hB.trans hb
  have hb₀ : 0 < b := by linarith
  have hb0 : B₀ ≤ b := by dsimp only [B] at hb; linarith only [hb,h₁,h₂,h₃,h₄]
  have hb1 : B₁ ≤ b := by dsimp only [B] at hb; linarith only [hb,h₀,h₂,h₃,h₄]
  have hb2 : B₂ ≤ b := by dsimp only [B] at hb; linarith only [hb,h₀,h₁,h₃,h₄]
  have hb3 : B₃ ≤ b := by dsimp only [B] at hb; linarith only [hb,h₀,h₁,h₂,h₄]
  have hb4 : B₄ ≤ b := by dsimp only [B] at hb; linarith only [hb,h₀,h₁,h₂,h₃]
  let V := initialGoodTwists b (α:UnitAddCircle) L (30/b+6/b)
  have hVo : IsOpen V := initialGoodTwists_open _ _ _ _
  have hwin : V⊆initialTwistWindow := fun _ hτ => Ioo_subset_Icc_self hτ.1
  have hsame : 30/b+3/b ≤ σ/(L:ℝ)^2 := by
    rw [← add_div]
    apply (div_le_div_iff₀ hb₀ (sq_pos_of_pos hLr)).mpr
    have hs : 33*(L:ℝ)^2 ≤ b*σ := (div_le_iff₀ hσ).mp hb0
    simpa only [show (30:ℝ)+3=33 by norm_num,mul_comm σ b] using hs
  have hret (τ : ℝ) (hτ : τ∈V) (n : ℕ) (hn : 0 < n) (hnL : n ≤ L)
      (x : UnitAddCircle) (hx : x∈firstCritical b τ)
      (y : UnitAddCircle) (hy : y∈firstCritical b τ) :
      30/b < dist y (x+(n:ℤ) • (α:UnitAddCircle)) :=
    initialGoodTwists_return_distance hb₂₄ hσ hω hsame hτ hn hnL hx hy
  have hnoret (τ : ℝ) (hτ : τ∈V) :
      initialNoShortReturn b τ (α:UnitAddCircle) M := by
    intro n hn hnM x hx y hy he
    have hd := hret τ hτ n hn (hnM.trans hML) x hx y hy
    rw [he,dist_self] at hd
    exact hd.not_ge (by positivity)
  have hErr : 2*firstHigherVelocityError b ≤ initialVelocityMargin/2 :=
    velocityError_halved_gap b 320 hb₂₄ (by norm_num) (by norm_num at hb2 ⊢; exact hb2)
  let D := firstHigherMovingArcs b α hb₂₄ hM hVo hwin hnoret hErr
  let N := firstNextReturnHorizon b M
  let w := firstHigherWidth b M
  let d := firstHigherCellRadius b M L
  have hd : 0 < d := firstHigherCellRadius_pos b hb₂₄ hL
  have hW : 0 ≤ w := by unfold w firstHigherWidth; positivity
  have hb4' : 36864/(ρ₀*initialVelocityMargin) ≤ b :=
    (div_le_div_of_nonneg_right (by norm_num) (by positivity : 0 ≤ ρ₀*initialVelocityMargin)).trans hb4
  obtain ⟨hN,hgap,_⟩ := concrete_next_horizon_budgets b σ hb₂₄ hσ hM hL hb3 hb4'
  have hNr : 0 < (N:ℝ) := by exact_mod_cast hN
  have hNs : (N:ℝ)^2 ≤ b^M := (firstNextReturnHorizon_bounds b hb₂₄ M).2
  have hN1 : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hNle : (N:ℝ) ≤ (N:ℝ)^2 := by
    simpa only [pow_two,one_mul] using mul_le_mul_of_nonneg_right hN1 hNr.le
  have hNw : (N:ℝ)*w ≤ 12/b := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (hNle.trans hNs) hW).trans (firstHigherWidth_mul_scale b hb₂₄ hM)
  have hterm0 : 3072*(N:ℝ)*w/initialVelocityMargin ≤ ρ₀/4 := by
    apply (div_le_iff₀ hη).mpr
    have h := (div_le_iff₀ (mul_pos hρ hη)).mp hb4
    have h' : 36864/b ≤ ρ₀/4*initialVelocityMargin := by
      apply (div_le_iff₀ hb₀).mpr
      rw [show (36864:ℝ)=147456/4 by norm_num,
        show ρ₀/4*initialVelocityMargin*b=b*(ρ₀*initialVelocityMargin)/4 by ring]
      exact div_le_div_of_nonneg_right h (by norm_num)
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hNw (by norm_num)).trans
      ((show 3072*(12/b)=36864/b by ring).le.trans h')
  have hd1 : d ≤ ρ₀/16 := min_le_left _ _
  have hd2 : d ≤ ρ₀*initialVelocityMargin/(8192*(N:ℝ)) := min_le_right _ _
  have hterm1 : 2048*(N:ℝ)*d/initialVelocityMargin ≤ ρ₀/4 := by
    apply (div_le_iff₀ hη).mpr
    have h := (le_div_iff₀ (show 0 < 8192*(N:ℝ) by positivity)).mp hd2
    rw [show 2048*(N:ℝ)*d=(d*(8192*(N:ℝ)))/4 by ring,
      show ρ₀/4*initialVelocityMargin=ρ₀*initialVelocityMargin/4 by ring]
    exact div_le_div_of_nonneg_right h (by norm_num)
  obtain ⟨t₀,_,_,hK⟩ := initialGoodTwists_contains_cell b hb₂₄ (α:UnitAddCircle) hL hb1
  let l := t₀-ρ₀
  let r := t₀+ρ₀
  have hbudget : 128*(N:ℝ)*(10*w+2*w+4*2*d)/(initialVelocityMargin/2) < r-l-4*d := by
    rw [show 128*(N:ℝ)*(10*w+2*w+4*2*d)/(initialVelocityMargin/2)=
      3072*(N:ℝ)*w/initialVelocityMargin+2048*(N:ℝ)*d/initialVelocityMargin by ring]
    dsimp only [r,l]
    linarith only [hterm0,hterm1,hd1,hρ]
  obtain ⟨t,ht,hsep⟩ := D.surviving_cell (by linarith only [hη]) (by norm_num)
    hK hd hσ hω N hW (by positivity) hgap hbudget
  have hTV : Ioo (t-2*d) (t+2*d)⊆V := ht.trans (Ioo_subset_Icc_self.trans hK)
  refine ⟨hb₂₄,t,fun u hu => (hTV hu).1,?_⟩
  intro u hu
  dsimp only
  refine ⟨hret u (hTV hu),?_⟩
  have hh := hsep u hu
  rw [firstHigherMovingArcs_region b α hb₂₄ hM hVo hwin hnoret hErr (hTV hu)] at hh
  exact hh

#print axioms secondOrbitCellRadius_pos
#print axioms concrete_firstHigher_surviving_cell

end
end AutonomousStrange.BaseProjective
