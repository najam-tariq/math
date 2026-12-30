import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveInitialTwistCell

namespace AutonomousStrange.BaseProjective

open Set MeasureTheory
noncomputable section

/-- A concrete growing second return horizon, compatible with the
first higher width at every M ≥ 1. -/
def firstNextReturnHorizon (b : ℝ) (M : ℕ) : ℕ := (⌊Real.sqrt b⌋₊)^M

theorem firstNextReturnHorizon_bounds (b : ℝ) (hb : 24 ≤ b) (M : ℕ) :
    4^M ≤ firstNextReturnHorizon b M ∧ (firstNextReturnHorizon b M:ℝ)^2 ≤ b^M := by
  have hb₀ : 0 ≤ b := by linarith
  have h₄ : (4:ℝ) ≤ Real.sqrt b := by
    rw [Real.le_sqrt (by norm_num) hb₀]
    linarith
  have hf : 4 ≤ ⌊Real.sqrt b⌋₊ := Nat.le_floor (by exact_mod_cast h₄)
  have hs : (⌊Real.sqrt b⌋₊:ℝ) ≤ Real.sqrt b := Nat.floor_le (Real.sqrt_nonneg b)
  refine ⟨Nat.pow_le_pow_left hf _,?_⟩
  have hs' : (⌊Real.sqrt b⌋₊:ℝ)^2 ≤ b := by
    exact (pow_le_pow_left₀ (by positivity) hs 2).trans_eq (Real.sq_sqrt hb₀)
  unfold firstNextReturnHorizon
  rw [Nat.cast_pow,← pow_mul,mul_comm M 2,pow_mul]
  exact pow_le_pow_left₀ (by positivity) hs' M

theorem firstHigherWidth_mul_scale (b : ℝ) (hb : 24 ≤ b) {M : ℕ} (hM : 0 < M) :
    firstHigherWidth b M*b^M ≤ 12/b := by
  have hb₀ : 0 < b := by linarith
  have hq : b⁻¹ ≤ 2/b := by
    rw [← one_div]
    exact div_le_div_of_nonneg_right (by norm_num) hb₀.le
  have hq₂ := pow_le_pow_left₀ (inv_nonneg.mpr hb₀.le) hq 2
  have hP := pow_le_pow_left₀ (sq_nonneg b⁻¹) hq₂ M
  have hπ : 8/Real.pi ≤ 3 := (div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
  have hW : firstHigherWidth b M ≤ 3*(((2/b)^2)^M) := by
    unfold firstHigherWidth
    calc
      _ ≤ (4/Real.pi)*(((2/b)^2)^M+((2/b)^2)^M) :=
        mul_le_mul_of_nonneg_left (add_le_add hP (le_refl _)) (by positivity)
      _ = (8/Real.pi)*(((2/b)^2)^M) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hπ (by positivity)
  have h₄ : 4/b ≤ 1 := (div_le_iff₀ hb₀).mpr (by linarith)
  have hpow : (4/b)^M ≤ (4/b)^1 := pow_le_pow_of_le_one (by positivity) h₄ hM
  calc
    _ ≤ (3*(((2/b)^2)^M))*b^M := mul_le_mul_of_nonneg_right hW (by positivity)
    _ = 3*(4/b)^M := by
      rw [mul_assoc,← mul_pow,show (2/b)^2*b=4/b by field_simp <;> norm_num]
    _ ≤ 3*(4/b)^1 := mul_le_mul_of_nonneg_left hpow (by norm_num)
    _ = _ := by ring

private theorem firstHigherVelocityError_small (b : ℝ) (hb : 24 ≤ b)
    (hlarge : (1280/Real.pi)/initialVelocityMargin ≤ b) :
    2*firstHigherVelocityError b ≤ initialVelocityMargin/2 := by
  have hb₀ : 0 < b := by linarith
  have hη := initialVelocityMargin_pos
  have hK := (div_le_iff₀ hη).mp hlarge
  have hInv₁ : b⁻¹ ≤ 1 := (inv_lt_one₀ hb₀).mpr (by linarith) |>.le
  have hInvSq : (b⁻¹)^2 ≤ b⁻¹ := by
    simpa only [pow_two,mul_one] using
      mul_le_mul_of_nonneg_left hInv₁ (inv_nonneg.mpr hb₀.le)
  have hmid := mul_le_mul_of_nonneg_left hInvSq (show 0 ≤ 320/Real.pi by positivity)
  have hmid' : (320/Real.pi)*b⁻¹ ≤ initialVelocityMargin/4 := by
    rw [← div_eq_mul_inv]
    apply (div_le_iff₀ hb₀).mpr
    rw [show 320/Real.pi=(1280/Real.pi)/4 by ring,
      show initialVelocityMargin/4*b=(b*initialVelocityMargin)/4 by ring]
    exact div_le_div_of_nonneg_right hK (by norm_num)
  unfold firstHigherVelocityError
  linarith only [hmid,hmid']

/-- The two explicit numerical hypotheses of the finite higher exclusion
for margin ten widths and the chosen growing horizon. -/
theorem concrete_next_horizon_budgets (b σ : ℝ) (hb : 24 ≤ b) (hσ : 0 < σ)
    {M L : ℕ} (hM : 0 < M) (hL : 0 < L) (hD : 132/σ ≤ b)
    (hV : 36864/(initialTwistCellRadius L*initialVelocityMargin) ≤ b) :
    let N := firstNextReturnHorizon b M
    let w := firstHigherWidth b M
    0 < N ∧ 10*w+w ≤ σ/(N:ℝ)^2 ∧
      256*(N:ℝ)*(10*w+2*w)/initialVelocityMargin < 2*initialTwistCellRadius L := by
  have hb₀ : 0 < b := by linarith
  have hη := initialVelocityMargin_pos
  have hρ := initialTwistCellRadius_pos hL
  let N := firstNextReturnHorizon b M
  let w := firstHigherWidth b M
  obtain ⟨hN₄,hNs⟩ := firstNextReturnHorizon_bounds b hb M
  have hN : 0 < N := (pow_pos (by decide : 0 < (4:ℕ)) _).trans_le hN₄
  have hNr : 0 < (N:ℝ) := by exact_mod_cast hN
  have hNo : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hNle : (N:ℝ) ≤ (N:ℝ)^2 := by
    simpa only [pow_two,one_mul] using mul_le_mul_of_nonneg_right hNo hNr.le
  have hw : 0 ≤ w := by unfold w firstHigherWidth; positivity
  have hprod : w*(N:ℝ)^2 ≤ 12/b :=
    (mul_le_mul_of_nonneg_left hNs hw).trans (firstHigherWidth_mul_scale b hb hM)
  have hprod' : (N:ℝ)*w ≤ 12/b := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hNle hw).trans hprod
  have hD' : 132/b ≤ σ := (div_le_iff₀ hb₀).mpr (by
    rw [mul_comm]
    exact (div_le_iff₀ hσ).mp hD)
  have hV' : 36864/b ≤ initialTwistCellRadius L*initialVelocityMargin :=
    (div_le_iff₀ hb₀).mpr (by
      rw [mul_comm]
      exact (div_le_iff₀ (mul_pos hρ hη)).mp hV)
  refine ⟨hN,?_,?_⟩
  · apply (le_div_iff₀ (sq_pos_of_pos hNr)).mpr
    change (10*w+w)*(N:ℝ)^2 ≤ σ
    calc
      _ = 11*(w*(N:ℝ)^2) := by ring
      _ ≤ 11*(12/b) := mul_le_mul_of_nonneg_left hprod (by norm_num)
      _ = 132/b := by ring
      _ ≤ σ := hD'
  · have h : 256*(N:ℝ)*(10*w+2*w)/initialVelocityMargin ≤ initialTwistCellRadius L := by
      apply (div_le_iff₀ hη).mpr
      calc
        _ = 3072*((N:ℝ)*w) := by ring
        _ ≤ 3072*(12/b) := mul_le_mul_of_nonneg_left hprod' (by norm_num)
        _ = 36864/b := by ring
        _ ≤ _ := hV'
    linarith only [h,hρ]

/-- Two successive finite separations for the actual sine-forced map
on the same open positive-measure twist set, with no interval input
and with a specified growing next horizon. -/
theorem concrete_two_scale_positive_measure (σ : ℝ) (hσ : 0 < σ) (M L : ℕ) (hM : 0 < M) (hML : M ≤ L) :
    ∃ B : ℝ, 24 ≤ B ∧ ∀ b ≥ B, ∀ α : ℝ, (α:UnitAddCircle)∈BaseDiophantine.good σ →
      ∃ (hb : 24 ≤ b) (V : Set ℝ), IsOpen V ∧ 0 < volume V ∧ V⊆Ioo (1/8) (3/8) ∧
        ∀ τ∈V,
          (∀ n : ℕ, 0 < n → n ≤ L → ∀ x∈firstCritical b τ, ∀ y∈firstCritical b τ,
            30/b < dist y (x+(n:ℤ) • (α:UnitAddCircle))) ∧
          ∀ n : ℕ, 0 < n → n ≤ firstNextReturnHorizon b M →
            let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
            ∀ x∈firstHigherCritical b p M, ∀ y∈firstHigherCritical b p M,
              10*firstHigherWidth b M < dist y (x+(n:ℤ) • (α:UnitAddCircle)) := by
  have hη := initialVelocityMargin_pos
  have hL := hM.trans_le hML
  have hρ := initialTwistCellRadius_pos hL
  have hm : 0 < (L:ℝ) := by exact_mod_cast hL
  let B₀ := 33*(L:ℝ)^2/σ
  let B₁ := 147456*(L:ℝ)/initialVelocityMargin
  let B₂ := (1280/Real.pi)/initialVelocityMargin
  let B₃ := 132/σ
  let B₄ := 36864/(initialTwistCellRadius L*initialVelocityMargin)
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
  let U := initialGoodTwists b (α:UnitAddCircle) L (30/b+6/b)
  have ho : IsOpen U := initialGoodTwists_open _ _ _ _
  have hw : U⊆initialTwistWindow := fun _ hτ => Ioo_subset_Icc_self hτ.1
  have hsame : 30/b+3/b ≤ σ/(L:ℝ)^2 := by
    rw [← add_div]
    apply (div_le_div_iff₀ hb₀ (sq_pos_of_pos hm)).mpr
    have hs : 33*(L:ℝ)^2 ≤ b*σ := (div_le_iff₀ hσ).mp hb0
    simpa only [show (30:ℝ)+3=33 by norm_num,mul_comm σ b] using hs
  have hrecur (τ : ℝ) (hτ : τ∈U) (n : ℕ) (hn : 0 < n) (hnM : n ≤ L)
      (x : UnitAddCircle) (hx : x∈firstCritical b τ)
      (y : UnitAddCircle) (hy : y∈firstCritical b τ) :
      30/b < dist y (x+(n:ℤ) • (α:UnitAddCircle)) :=
    initialGoodTwists_return_distance hb₂₄ hσ hω hsame hτ hn hnM hx hy
  have hnoret (τ : ℝ) (hτ : τ∈U) :
      initialNoShortReturn b τ (α:UnitAddCircle) M := by
    intro n hn hnM x hx y hy he
    have ht := hrecur τ hτ n hn (hnM.trans hML) x hx y hy
    rw [he,dist_self] at ht
    exact ht.not_ge (by positivity)
  obtain ⟨t,_,_,hK⟩ := initialGoodTwists_contains_cell b hb₂₄ (α:UnitAddCircle) hL hb1
  obtain ⟨hN,hgap,hbudget⟩ := concrete_next_horizon_budgets b σ hb₂₄ hσ hM hL hb3 hb4
  let l := t-initialTwistCellRadius L
  let r := t+initialTwistCellRadius L
  have hlen : r-l=2*initialTwistCellRadius L := by dsimp [r,l]; ring
  obtain ⟨V,hVo,hVv,hVsub,hVret⟩ :=
    firstHigherTwist_positive_measure_no_short_returns_on_interval b α σ
      (10*firstHigherWidth b M) l r hb₂₄ hσ (by unfold firstHigherWidth; positivity)
      (firstHigherVelocityError_small b hb₂₄ hb2) hM hN ho hK hw hnoret hω hgap
      (by rw [hlen]; exact hbudget)
  have hVU : V⊆U := hVsub.trans (Ioo_subset_Icc_self.trans hK)
  exact ⟨hb₂₄,V,hVo,hVv,fun τ ht => (hVU ht).1,
    fun τ ht => ⟨hrecur τ (hVU ht),hVret τ ht⟩⟩

#print axioms firstNextReturnHorizon_bounds
#print axioms firstHigherWidth_mul_scale
#print axioms concrete_next_horizon_budgets
#print axioms concrete_two_scale_positive_measure

end
end AutonomousStrange.BaseProjective
