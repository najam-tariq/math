import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveSecondOrbitCell

namespace AutonomousStrange.BaseProjective

open Set MeasureTheory
noncomputable section

def thirdSelfHorizon (b : ℝ) (M : ℕ) : ℕ := (firstNextReturnHorizon b M)^2

def thirdCellConstant (L : ℕ) : ℝ :=
  min (min (initialTwistCellRadius L/16) (initialTwistCellRadius L*initialVelocityMargin/8192)) (1/16)

def thirdSelfCellRadius (b : ℝ) (M L : ℕ) : ℝ :=
  min (secondOrbitCellRadius b M L/16)
    (secondOrbitCellRadius b M L*initialVelocityMargin/(8192*(thirdSelfHorizon b M:ℝ)))

theorem thirdCellConstant_pos {L : ℕ} (hL : 0 < L) : 0 < thirdCellConstant L := by
  have hρ := initialTwistCellRadius_pos hL
  have hη := initialVelocityMargin_pos
  exact lt_min (lt_min (by positivity) (by positivity)) (by positivity)

private theorem firstNextReturnHorizon_pos (b : ℝ) (hb : 24 ≤ b) (M : ℕ) :
    0 < firstNextReturnHorizon b M :=
  (pow_pos (by decide : 0 < (4:ℕ)) _).trans_le (firstNextReturnHorizon_bounds b hb M).1

theorem secondOrbitCellRadius_lower (b : ℝ) (hb : 24 ≤ b) (M : ℕ) {L : ℕ} (hL : 0 < L) :
    thirdCellConstant L/(b*(firstNextReturnHorizon b M:ℝ)) ≤ secondOrbitCellRadius b M L := by
  have hb₀ : 0 < b := by linarith
  have hb₁ : 1 ≤ b := by linarith
  let N := firstNextReturnHorizon b M
  let c := thirdCellConstant L
  let ρ := initialTwistCellRadius L
  have hN₀ : 0 < (N:ℝ) := by exact_mod_cast firstNextReturnHorizon_pos b hb M
  have hN₁ : 1 ≤ (N:ℝ) := by exact_mod_cast firstNextReturnHorizon_pos b hb M
  have hc : 0 ≤ c := (thirdCellConstant_pos hL).le
  have hc₁ : c ≤ ρ/16 := (min_le_left _ _).trans (min_le_left _ _)
  have hc₂ : c ≤ ρ*initialVelocityMargin/8192 := (min_le_left _ _).trans (min_le_right _ _)
  have hc₃ : c ≤ 1/16 := min_le_right _ _
  have hBN : 1 ≤ b*(N:ℝ) := by simpa only [one_mul] using
    (mul_le_mul hb₁ hN₁ zero_le_one hb₀.le)
  apply le_min
  · apply le_min
    · exact (div_le_self hc hBN).trans hc₁
    · calc
        c/(b*(N:ℝ)) ≤ c/(N:ℝ) :=
          div_le_div_of_nonneg_left hc hN₀ (by
            simpa only [one_mul] using mul_le_mul_of_nonneg_right hb₁ hN₀.le)
        _ ≤ ρ*initialVelocityMargin/(8192*(N:ℝ)) := by
          rw [show ρ*initialVelocityMargin/(8192*(N:ℝ))=(ρ*initialVelocityMargin/8192)/(N:ℝ) by ring]
          exact div_le_div_of_nonneg_right hc₂ hN₀.le
  · calc
      c/(b*(N:ℝ)) ≤ c/b :=
        div_le_div_of_nonneg_left hc hb₀ (by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hN₁ hb₀.le)
      _ ≤ 1/(16*b) := by
        rw [show (1:ℝ)/(16*b)=(1/16)/b by ring]
        exact div_le_div_of_nonneg_right hc₃ hb₀.le

private theorem secondDiameter_power_bound (b : ℝ) (hb : 24 ≤ b) {M m : ℕ}
    (hm : 40*(M+2) ≤ m) : secondBaseDiameter b m*b^(2*M+1) ≤ 3/b := by
  have hb₀ : 0 < b := by linarith
  have hi : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith : 1 ≤ b)
  have hπ : 8/Real.pi ≤ 3 :=
    (div_le_iff₀ Real.pi_pos).mpr (by linarith only [Real.pi_gt_three])
  let q := 2*M+1
  have hpow : (b⁻¹)^(m/2) ≤ (b⁻¹)^(q+1) :=
    pow_le_pow_of_le_one (by positivity) hi (by dsimp [q]; omega)
  have hc : secondBaseDiameter b m ≤ 3*(b⁻¹)^(q+1) := by
    unfold secondBaseDiameter
    exact mul_le_mul hπ hpow (by positivity) (by norm_num)
  have hcancel : (b⁻¹)^(q+1)*b^q=b⁻¹ := by
    calc
      _ = (b⁻¹)^q*b^q*b⁻¹ := by rw [pow_succ]; ring
      _ = _ := by rw [← mul_pow,inv_mul_cancel₀ hb₀.ne',one_pow,one_mul]
  calc
    _ ≤ (3*(b⁻¹)^(q+1))*b^q := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by rw [mul_assoc,hcancel,div_eq_mul_inv]

/-- The third finite horizon is quadratic in the earlier horizon.
The exponential second diameter pays for both numeric budgets on
the quantitatively selected second orbit cell. -/
theorem thirdSelf_exclusion_budgets (b σ : ℝ) (hb : 24 ≤ b) (hσ : 0 < σ)
    {M m L : ℕ} (hL : 0 < L) (hm : 40*(M+2) ≤ m) (hD : 33/σ ≤ b)
    (hV : 36864/(thirdCellConstant L*initialVelocityMargin) ≤ b) :
    let N := thirdSelfHorizon b M
    let w := secondBaseDiameter b m
    let d := secondOrbitCellRadius b M L
    let ρ := thirdSelfCellRadius b M L
    0 < ρ ∧ 10*w+w ≤ σ/(N:ℝ)^2 ∧
      128*(N:ℝ)*(10*w+2*w+4*2*ρ)/(initialVelocityMargin/2) < 2*d-4*ρ := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  have hb₁ : 1 ≤ b := by linarith
  have hη := initialVelocityMargin_pos
  let N₀ := firstNextReturnHorizon b M
  let N := thirdSelfHorizon b M
  let w := secondBaseDiameter b m
  let d := secondOrbitCellRadius b M L
  let ρ := thirdSelfCellRadius b M L
  let c := thirdCellConstant L
  have hN₀ : 0 < (N₀:ℝ) := by exact_mod_cast firstNextReturnHorizon_pos b hb M
  have hN₁ : 1 ≤ (N₀:ℝ) := by exact_mod_cast firstNextReturnHorizon_pos b hb M
  have hN : 0 < (N:ℝ) := by
    change 0 < ((N₀^2:ℕ):ℝ)
    rw [Nat.cast_pow]
    exact pow_pos hN₀ 2
  have hw : 0 ≤ w := (secondBaseDiameter_pos b hb₀ m).le
  have hd : 0 < d := secondOrbitCellRadius_pos b hb hL
  have hc : 0 < c := thirdCellConstant_pos hL
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρ₁ : ρ ≤ d/16 := min_le_left _ _
  have hρ₂ : ρ ≤ d*initialVelocityMargin/(8192*(N:ℝ)) := min_le_right _ _
  have hNle : (N:ℝ) ≤ b^M := by
    simpa only [N,thirdSelfHorizon,Nat.cast_pow] using (firstNextReturnHorizon_bounds b hb M).2
  have hN₀le : (N₀:ℝ) ≤ b^M := by
    have h := mul_le_mul_of_nonneg_right hN₁ hN₀.le
    have hh : (N₀:ℝ) ≤ (N₀:ℝ)^2 := by simpa only [one_mul,pow_two] using h
    exact hh.trans (firstNextReturnHorizon_bounds b hb M).2
  have hp : w*b^(2*M+1) ≤ 3/b := secondDiameter_power_bound b hb hm
  have hNN : (N:ℝ)^2 ≤ b^(2*M+1) := by
    calc
      _ ≤ (b^M)^2 := pow_le_pow_left₀ hN.le hNle 2
      _ = b^(2*M) := by rw [← pow_mul,mul_comm M 2]
      _ ≤ _ := pow_le_pow_right₀ hb₁ (by omega)
  have hWNN : w*(N:ℝ)^2 ≤ 3/b := (mul_le_mul_of_nonneg_left hNN hw).trans hp
  have hσ' : 33/b ≤ σ := (div_le_iff₀ hb₀).mpr (by
    rw [mul_comm]
    exact (div_le_iff₀ hσ).mp hD)
  have hgap : 10*w+w ≤ σ/(N:ℝ)^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hN)).mpr
    calc
      _ = 11*(w*(N:ℝ)^2) := by ring
      _ ≤ 11*(3/b) := mul_le_mul_of_nonneg_left hWNN (by norm_num)
      _ = 33/b := by ring
      _ ≤ σ := hσ'
  have hP : (N:ℝ)*(b*(N₀:ℝ)) ≤ b^(2*M+1) := by
    calc
      _ = (N:ℝ)*(N₀:ℝ)*b := by ring
      _ ≤ b^M*b^M*b := mul_le_mul_of_nonneg_right
        (mul_le_mul hNle hN₀le hN₀.le (by positivity)) hb₀.le
      _ = _ := by rw [←pow_add,←pow_succ]; congr 1; omega
  have hP' : (w*(N:ℝ))*(b*(N₀:ℝ)) ≤ 3/b := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hP hw).trans hp
  have hBN : 0 < b*(N₀:ℝ) := by positivity
  have hV' : 9216/(b*initialVelocityMargin) ≤ c/4 := by
    have h := (div_le_iff₀ (mul_pos hc hη)).mp hV
    apply (div_le_iff₀ (mul_pos hb₀ hη)).mpr
    rw [show (9216:ℝ)=36864/4 by norm_num,
      show c/4*(b*initialVelocityMargin)=b*(c*initialVelocityMargin)/4 by ring]
    exact div_le_div_of_nonneg_right h (by norm_num)
  have hterm0 : 3072*(N:ℝ)*w/initialVelocityMargin ≤ d/4 := by
    have h' : (3072*(N:ℝ)*w/initialVelocityMargin)*(b*(N₀:ℝ)) ≤ c/4 := by
      calc
        _ = (3072/initialVelocityMargin)*((w*(N:ℝ))*(b*(N₀:ℝ))) := by ring
        _ ≤ (3072/initialVelocityMargin)*(3/b) :=
          mul_le_mul_of_nonneg_left hP' (by positivity)
        _ = 9216/(b*initialVelocityMargin) := by ring
        _ ≤ _ := hV'
    have hd' := secondOrbitCellRadius_lower b hb M hL
    have hh : 3072*(N:ℝ)*w/initialVelocityMargin ≤ c/(b*(N₀:ℝ))/4 := by
      rw [show c/(b*(N₀:ℝ))/4=(c/4)/(b*(N₀:ℝ)) by ring]
      exact (le_div_iff₀ hBN).mpr h'
    exact hh.trans (div_le_div_of_nonneg_right hd' (by norm_num))
  have hterm1 : 2048*(N:ℝ)*ρ/initialVelocityMargin ≤ d/4 := by
    apply (div_le_iff₀ hη).mpr
    have h := (le_div_iff₀ (show 0 < 8192*(N:ℝ) by positivity)).mp hρ₂
    rw [show 2048*(N:ℝ)*ρ=(ρ*(8192*(N:ℝ)))/4 by ring,
      show d/4*initialVelocityMargin=d*initialVelocityMargin/4 by ring]
    exact div_le_div_of_nonneg_right h (by norm_num)
  refine ⟨hρ,hgap,?_⟩
  change 128*(N:ℝ)*(10*w+2*w+4*2*ρ)/(initialVelocityMargin/2) < 2*d-4*ρ
  rw [show 128*(N:ℝ)*(10*w+2*w+4*2*ρ)/(initialVelocityMargin/2)=
    3072*(N:ℝ)*w/initialVelocityMargin+2048*(N:ℝ)*ρ/initialVelocityMargin by ring]
  linarith only [hterm0,hterm1,hρ₁,hd]

/-- All previous separations persist, and the literal I₂ separates
through the next horizon, on the same quantitative open twist cell.
This statement needs no supplied interval or numerical budget. -/
theorem concrete_third_self_separation (σ : ℝ) (hσ : 0 < σ)
    (M L K : ℕ) (hM : 0 < M) (hspace : 40*(M+2) ≤ L+1) (hK : 0 < K) :
    ∃ B : ℝ, 24 ≤ B ∧ ∀ b ≥ B, ∀ α : ℝ, (α:UnitAddCircle)∈BaseDiophantine.good σ →
      ∃ (hb : 24 ≤ b) (m : ℕ) (t : ℝ),
        let ρ := thirdSelfCellRadius b M L
        let V := Ioo (t-2*ρ) (t+2*ρ)
        M < m ∧ 40*(M+2) ≤ m ∧ 2*K*m ≤ firstNextReturnHorizon b M ∧
        0 < ρ ∧ V⊆Ioo (1/8) (3/8) ∧
        ∀ τ∈V,
          let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
          (∀ n : ℕ, 0 < n → n ≤ L → ∀ x∈firstCritical b τ, ∀ y∈firstCritical b τ,
            30/b < dist y (x+(n:ℤ) • (α:UnitAddCircle))) ∧
          firstHigherSelfSeparation b p M (2*K*m) ∧
          secondSeedMixedSeparation b p M m ∧ SecondOverlapOrbitControl b p M m L ∧
          ∀ n : ℕ, 0 < n → n ≤ thirdSelfHorizon b M →
            ∀ x∈secondHigherCritical b p M m, ∀ y∈secondHigherCritical b p M m,
              10*secondBaseDiameter b m < dist y (x+(n:ℤ) • (α:UnitAddCircle)) := by
  have hL : 0 < L := by omega
  obtain ⟨A,hA,h⟩ := concrete_secondOrbit_surviving_cell σ hσ M L K hM hspace hK
  let D := 33/σ
  let E := 36864/(thirdCellConstant L*initialVelocityMargin)
  let G := (2432/Real.pi)/initialVelocityMargin
  let B := max A (max D (max E G))
  have hB : 24 ≤ B := hA.trans (le_max_left _ _)
  refine ⟨B,hB,?_⟩
  intro b hb α hα
  have hbA : A ≤ b := (le_max_left _ _).trans hb
  have hbD : D ≤ b := (le_max_left _ _).trans ((le_max_right _ _).trans hb)
  have hbE : E ≤ b := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hb))
  have hbG : G ≤ b := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hb))
  obtain ⟨hb',m,t,hm,htime,hmN,_,hUsub,hUsep⟩ := h b hbA α hα
  let d := secondOrbitCellRadius b M L
  let ρ := thirdSelfCellRadius b M L
  let U := Ioo (t-2*d) (t+2*d)
  let l := t-d
  let r := t+d
  have hd : 0 < d := secondOrbitCellRadius_pos b hb' hL
  have hKU : Icc l r⊆U := fun _ hx =>
    ⟨by change t-2*d < _; linarith only [hx.1,hd],by change _ < t+2*d; linarith only [hx.2,hd]⟩
  have hwin : U⊆initialTwistWindow := fun _ hτ => Ioo_subset_Icc_self (hUsub hτ)
  have hctrl := fun τ (hτ : τ∈U) => (hUsep τ hτ).2.2.2
  have hErr : 2*secondHigherVelocityError b ≤ initialVelocityMargin/2 :=
    velocityError_halved_gap b 608 hb' (by norm_num) (by norm_num at hbG ⊢; exact hbG)
  obtain ⟨hρ,hgap,hbudget⟩ := thirdSelf_exclusion_budgets b σ hb' hσ hL htime hbD hbE
  have hlen : r-l=2*d := by dsimp [r,l]; ring
  obtain ⟨s,hs,hsep⟩ := secondHigher_next_exclusion_cell b α σ (10*secondBaseDiameter b m)
    l r ρ hb' hσ (by have h := secondBaseDiameter_pos b (by linarith) m; positivity)
    hρ hM hm hspace htime hα (isOpen_Ioo : IsOpen U) hwin hKU hctrl hErr _ hgap
    (by rw [hlen]; exact hbudget)
  have hV : Ioo (s-2*ρ) (s+2*ρ) ⊆ U := hs.trans (Ioo_subset_Icc_self.trans hKU)
  refine ⟨hb',m,s,hm,htime,hmN,hρ,hV.trans hUsub,?_⟩
  intro τ hτ
  dsimp only
  have hh := hUsep τ (hV hτ)
  exact ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2,hsep τ hτ⟩

#print axioms secondOrbitCellRadius_lower
#print axioms thirdSelf_exclusion_budgets
#print axioms concrete_third_self_separation

end
end AutonomousStrange.BaseProjective
