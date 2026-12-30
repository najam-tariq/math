import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveFourthMovingArcs
import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveNextExclusionBudget

namespace AutonomousStrange.BaseProjective

open Set MeasureTheory
noncomputable section

def fifthSelfHorizon (b : ℝ) (M : ℕ) : ℕ := (fourthSelfHorizon b M)^2

def fifthCellConstant (L : ℕ) : ℝ :=
  min (min (fourthCellConstant L/32) (fourthCellConstant L*initialVelocityMargin/16384))
    (min (1/8) (min (1/(4*Real.pi)) (1/(2*Real.pi))))

def fifthSelfCellRadius (b : ℝ) (M m L : ℕ) : ℝ :=
  nextExclusionRadius (fourthMixedCellRadius b M m L) initialVelocityMargin (fifthSelfHorizon b M)

theorem fifthCellConstant_pos {L : ℕ} (hL : 0 < L) : 0 < fifthCellConstant L := by
  have hc := fourthCellConstant_pos hL
  have hη := initialVelocityMargin_pos
  unfold fifthCellConstant
  exact lt_min (lt_min (by positivity) (by positivity))
    (lt_min (by norm_num) (lt_min (by positivity) (by positivity)))

private theorem firstHorizon_pos (b : ℝ) (hb : 24 ≤ b) (M : ℕ) :
    0 < firstNextReturnHorizon b M :=
  (pow_pos (by decide : (0:ℕ)<4) M).trans_le (firstNextReturnHorizon_bounds b hb M).1

theorem fourthSelfHorizon_le_power (b : ℝ) (hb : 24 ≤ b) (M : ℕ) :
    (fourthSelfHorizon b M:ℝ) ≤ b^(2*M) := by
  have hH : (thirdSelfHorizon b M:ℝ) ≤ b^M := by
    simpa only [thirdSelfHorizon,Nat.cast_pow] using (firstNextReturnHorizon_bounds b hb M).2
  unfold fourthSelfHorizon
  rw [Nat.cast_pow]
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hH 2).trans_eq (by rw [←pow_mul,mul_comm M 2])

/-- The fourth cell keeps all three mixed margins; its size pays
for the earlier second width as well as the fourth exclusion. -/
theorem fourthMixedCellRadius_lower (b : ℝ) (hb : 24 ≤ b) (M m : ℕ) {L : ℕ} (hL : 0 < L) :
    fifthCellConstant L/b^(m+4*M+1) ≤ fourthMixedCellRadius b M m L := by
  have hb₀ : 0 < b := by linarith
  have hb₁ : 1 ≤ b := by linarith
  have hη := initialVelocityMargin_pos
  let F := fourthSelfHorizon b M
  let d := thirdMixedCellRadius b M L
  let c := fourthCellConstant L
  let C := fifthCellConstant L
  let E := b^(2*M+1)
  let P := b^(m+4*M+1)
  have hC := (fifthCellConstant_pos hL).le
  have hC₀ : C ≤ c/32 := (min_le_left _ _).trans (min_le_left _ _)
  have hC₁ : C ≤ c*initialVelocityMargin/16384 := (min_le_left _ _).trans (min_le_right _ _)
  have hC₂ : C ≤ 1/8 := (min_le_right _ _).trans (min_le_left _ _)
  have hC₃ : C ≤ 1/(4*Real.pi) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hC₄ : C ≤ 1/(2*Real.pi) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hF : 0 < (F:ℝ) := by
    have hN := firstHorizon_pos b hb M
    have hf : 0 < F := by unfold F fourthSelfHorizon thirdSelfHorizon; positivity
    exact_mod_cast hf
  have hFle : (F:ℝ) ≤ b^(2*M) := fourthSelfHorizon_le_power b hb M
  have hE : 0 < E := by dsimp [E]; positivity
  have hEP : E≤P := pow_le_pow_right₀ hb₁ (by omega)
  have hFP : E*(F:ℝ)≤P := calc
    _ ≤ E*b^(2*M) := mul_le_mul_of_nonneg_left hFle hE.le
    _ = b^(4*M+1) := by dsimp only [E]; rw [←pow_add]; congr 1; omega
    _ ≤ _ := pow_le_pow_right₀ hb₁ (by omega)
  have hd : c/E≤d := thirdMixedCellRadius_lower b hb M hL
  have hd₀ : C/P ≤ d/32 := calc
    _ ≤ C/E := div_le_div_of_nonneg_left hC hE hEP
    _ ≤ (c/32)/E := div_le_div_of_nonneg_right hC₀ hE.le
    _ = (c/E)/32 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hd (by norm_num)
  have hd₁ : C/P ≤ (d*initialVelocityMargin/(8192*(F:ℝ)))/2 := calc
    _ ≤ C/(E*(F:ℝ)) := div_le_div_of_nonneg_left hC (mul_pos hE hF) hFP
    _ ≤ (c*initialVelocityMargin/16384)/(E*(F:ℝ)) :=
      div_le_div_of_nonneg_right hC₁ (by positivity)
    _ = ((c/E)*initialVelocityMargin/(8192*(F:ℝ)))/2 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hd hη.le) (by positivity)) (by norm_num)
  have hcb : C/P ≤ 1/(8*b) := by
    have h := pow_le_pow_right₀ hb₁ (show 1 ≤ m+4*M+1 by omega)
    rw [pow_one] at h
    exact (div_le_div_of_nonneg_left hC hb₀ h).trans
      ((div_le_div_of_nonneg_right hC₂ hb₀.le).trans_eq (by ring))
  have hcw₁ : C/P ≤ firstHigherWidth b M/16 := by
    have h := pow_le_pow_right₀ hb₁ (show 2*M ≤ m+4*M+1 by omega)
    calc
      _ ≤ C/b^(2*M) := div_le_div_of_nonneg_left hC (by positivity) h
      _ ≤ (1/(4*Real.pi))/b^(2*M) := div_le_div_of_nonneg_right hC₃ (by positivity)
      _ = ((4/Real.pi)*((b⁻¹)^2)^M)/16 := by rw [←pow_mul,inv_pow]; ring
      _ ≤ _ := by
        unfold firstHigherWidth
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (by positivity)) (by positivity)) (by norm_num)
  have hcw₂ : C/P ≤ secondBaseDiameter b m/16 := by
    have h := pow_le_pow_right₀ hb₁ (show m/2 ≤ m+4*M+1 by omega)
    calc
      _ ≤ C/b^(m/2) := div_le_div_of_nonneg_left hC (by positivity) h
      _ ≤ (1/(2*Real.pi))/b^(m/2) := div_le_div_of_nonneg_right hC₄ (by positivity)
      _ = _ := by unfold secondBaseDiameter; rw [inv_pow]; ring
  change C/P ≤ min (min (d/16) (d*initialVelocityMargin/(8192*(F:ℝ)))/2) _
  rw [← min_div_div_right (by norm_num : (0:ℝ)≤2)]
  exact le_min (le_min (hd₀.trans_eq (by ring)) hd₁) (le_min hcb (le_min hcw₁ hcw₂))

private theorem fifthWidth_power_bound (b : ℝ) (hb : 24 ≤ b) {M m q : ℕ}
    (hm : m ≤ firstNextReturnHorizon b M) (hq : 128*thirdSelfHorizon b M ≤ q) :
    secondBaseDiameter b q*b^(m+8*M+1) ≤ 3/b := by
  have hb₀ : 0 < b := by linarith
  have hi : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith : 1 ≤ b)
  have hπ : 8/Real.pi ≤ 3 :=
    (div_le_iff₀ Real.pi_pos).mpr (by linarith only [Real.pi_gt_three])
  let N := firstNextReturnHorizon b M
  have hNm : M+1 ≤ N :=
    (Nat.lt_pow_self (show 1 < (4:ℕ) by decide)).trans_le (firstNextReturnHorizon_bounds b hb M).1
  have hNN : N ≤ thirdSelfHorizon b M := by
    change N ≤ N^2
    simpa only [one_mul,pow_two] using Nat.mul_le_mul_right N (show 1 ≤ N by omega)
  have hq' : 128*N ≤ q := (Nat.mul_le_mul_left _ hNN).trans hq
  let v := m+8*M+1
  have hp : (b⁻¹)^(q/2) ≤ (b⁻¹)^(v+1) :=
    pow_le_pow_of_le_one (by positivity) hi (by dsimp [v]; omega)
  have hw : secondBaseDiameter b q ≤ 3*(b⁻¹)^(v+1) :=
    mul_le_mul hπ hp (by positivity) (by norm_num)
  have he : ((b⁻¹)^(v+1))*b^v=b⁻¹ := by
    rw [pow_succ,show (b⁻¹)^v*b⁻¹*b^v=(b⁻¹)^v*b^v*b⁻¹ by ring,
      ← mul_pow,inv_mul_cancel₀ hb₀.ne',one_pow,one_mul]
  exact (mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ b^v)).trans_eq
    (by rw [mul_assoc,he,div_eq_mul_inv])

/-- Both fifth budgets follow by instantiating the general scaled
exclusion criterion with the actual fourth width and radius. -/
theorem fifthSelf_exclusion_budgets (b σ : ℝ) (hb : 24 ≤ b) (hσ : 0 < σ)
    {M m q L : ℕ} (hL : 0 < L) (hm : m ≤ firstNextReturnHorizon b M)
    (hq : 128*thirdSelfHorizon b M ≤ q)
    (hD : 33/σ ≤ b) (hV : 36864/(fifthCellConstant L*initialVelocityMargin) ≤ b) :
    let T := fifthSelfHorizon b M
    let w := secondBaseDiameter b q
    let d := fourthMixedCellRadius b M m L
    let ρ := fifthSelfCellRadius b M m L
    0 < ρ ∧ 10*w+w ≤ σ/(T:ℝ)^2 ∧
      128*(T:ℝ)*(10*w+2*w+4*2*ρ)/(initialVelocityMargin/2) < 2*d-4*ρ := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  have hb₁ : 1 ≤ b := by linarith
  let T := fifthSelfHorizon b M
  let w := secondBaseDiameter b q
  let E := b^(m+4*M+1)
  have hE : 0 < E := by dsimp [E]; positivity
  have hT : 0 < T := by
    have hN := firstHorizon_pos b hb M
    unfold T fifthSelfHorizon fourthSelfHorizon thirdSelfHorizon
    positivity
  have hTle : (T:ℝ) ≤ b^(4*M) := by
    change (((fourthSelfHorizon b M)^2:ℕ):ℝ) ≤ _
    rw [Nat.cast_pow]
    calc
      _ ≤ (b^(2*M))^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (fourthSelfHorizon_le_power b hb M) 2
      _ = _ := by rw [←pow_mul]; congr 1; omega
  have hsq : (T:ℝ)^2 ≤ b^(m+8*M+1) := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hTle 2).trans ?_
    rw [←pow_mul]
    exact pow_le_pow_right₀ hb₁ (by omega)
  have hprod : (T:ℝ)*E ≤ b^(m+8*M+1) := calc
    _ ≤ b^(4*M)*E := mul_le_mul_of_nonneg_right hTle hE.le
    _ = _ := by dsimp only [E]; rw [←pow_add]; congr 1; omega
  have hw := (secondBaseDiameter_pos b hb₀ q).le
  have hpow := fifthWidth_power_bound b hb hm hq
  have hws := (mul_le_mul_of_nonneg_left hsq hw).trans hpow
  have hwp : (w*(T:ℝ))*E ≤ 3/b := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hprod hw).trans hpow
  exact nextExclusion_scaled_budgets b σ w (fourthMixedCellRadius b M m L) (fifthCellConstant L) E
    initialVelocityMargin T hb₀ hσ (fifthCellConstant_pos hL) hE initialVelocityMargin_pos hT
    (fourthMixedCellRadius_lower b hb M m hL) hD hV hws hwp

/-- The fifth horizon self-separation of the actual fourth region
holds on a concrete positive-measure subcell. -/
theorem concrete_fifth_self_separation (σ : ℝ) (hσ : 0 < σ)
    (M L K₁ K₂ K₃ : ℕ) (hM : 0 < M) (hspace : 80*(M+2) ≤ L+1)
    (hK₁ : 64 ≤ K₁) (hK₂ : 64 ≤ K₂) (hK₃ : 0 < K₃) :
    ∃ B : ℝ, 24 ≤ B ∧ ∀ b ≥ B, ∀ α : ℝ, (α:UnitAddCircle)∈BaseDiophantine.good σ →
      ∃ (hb : 24 ≤ b) (m n q : ℕ) (s v : ℝ),
        let d := fourthMixedCellRadius b M m L
        let ρ := fifthSelfCellRadius b M m L
        let U := Ioo (s-2*d) (s+2*d)
        let W := Ioo (v-2*ρ) (v+2*ρ)
        let a := scaleAnisotropy b (by linarith)
        M < m ∧ 40*(M+2) ≤ m ∧ m ≤ firstNextReturnHorizon b M ∧ m < n ∧
        80*firstNextReturnHorizon b M ≤ n ∧ n < q ∧
        2*K₂*n ≤ thirdSelfHorizon b M ∧ 128*thirdSelfHorizon b M ≤ q ∧
        2*K₃*q ≤ fourthSelfHorizon b M ∧ 0 < ρ ∧ 0 < volume W ∧ W⊆U ∧ U⊆Ioo (1/8) (3/8) ∧
        ∃ D : MovingArcs U (secondBaseDiameter b q) (initialVelocityMargin/2) 2,
          (∀ τ∈U, D.region τ=fourthHigherCritical b (α,a,τ) M m n q ∧
            FourthOverlapOrbitControl b (α,a,τ) M m n q L (2*K₁*m) (2*K₂*n) ∧
            thirdRegionSelfSeparation b (α,a,τ) M m n (fourthSelfHorizon b M)) ∧
          ∀ τ∈W, ∀ k : ℕ, 0 < k → k ≤ fifthSelfHorizon b M →
            ∀ x∈fourthHigherCritical b (α,a,τ) M m n q, ∀ y∈fourthHigherCritical b (α,a,τ) M m n q,
              10*secondBaseDiameter b q < dist y (x+(k:ℤ) • (α:UnitAddCircle)) := by
  obtain ⟨A,hA,h⟩ := concrete_fourthMovingArcs_on_cell σ hσ M L K₁ K₂ K₃ hM hspace hK₁ hK₂ hK₃
  let J := 33/σ
  let P := 36864/(fifthCellConstant L*initialVelocityMargin)
  refine ⟨max A (max J P),hA.trans (le_max_left _ _),?_⟩
  intro b hb α hα
  have hbA : A ≤ b := (le_max_left _ _).trans hb
  have hbJ : J ≤ b := (le_max_left _ _).trans ((le_max_right _ _).trans hb)
  have hbP : P ≤ b := (le_max_right _ _).trans ((le_max_right _ _).trans hb)
  obtain ⟨hb',m,n,q,s,hm,htime,hmN,hn,hnlow,hq,hnup,hqlow,hqup,hd,_,hsub,D,hD⟩ := h b hbA α hα
  let d := fourthMixedCellRadius b M m L
  let ρ := fifthSelfCellRadius b M m L
  let U := Ioo (s-2*d) (s+2*d)
  let T := fifthSelfHorizon b M
  let w := secondBaseDiameter b q
  obtain ⟨hρ,hgap,hbudget⟩ := fifthSelf_exclusion_budgets b σ hb' hσ (by omega) hmN hqlow hbJ hbP
  have hKU : Icc (s-d) (s+d)⊆U := by
    intro x hx
    exact ⟨lt_of_lt_of_le (by linarith only [hd]) hx.1,lt_of_le_of_lt hx.2 (by linarith only [hd])⟩
  have hbudget' :
      128*(T:ℝ)*(10*w+2*w+4*2*ρ)/(initialVelocityMargin/2) < (s+d)-(s-d)-4*ρ := by
    convert hbudget using 1; ring
  have hw : 0 ≤ w := (secondBaseDiameter_pos b (by linarith) q).le
  obtain ⟨v,hv,hsep⟩ := D.surviving_cell (by linarith only [initialVelocityMargin_pos])
    (by norm_num) hKU hρ hσ hα T hw (by positivity) hgap hbudget'
  let W := Ioo (v-2*ρ) (v+2*ρ)
  have hWU : W⊆U := hv.trans (Ioo_subset_Icc_self.trans hKU)
  have hμ : 0 < volume W := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by linarith only [hρ])
  refine ⟨hb',m,n,q,s,v,hm,htime,hmN,hn,hnlow,hq,hnup,hqlow,hqup,hρ,hμ,hWU,hsub,D,
    fun τ hτ => ⟨(hD τ hτ).1,(hD τ hτ).2.1,(hD τ hτ).2.2.1⟩,?_⟩
  intro τ hτ k hk hkT
  have hs' := hsep τ hτ k hk hkT
  rw [(hD τ (hWU hτ)).1] at hs'
  exact hs'

#print axioms fourthSelfHorizon_le_power
#print axioms fourthMixedCellRadius_lower
#print axioms fifthSelf_exclusion_budgets
#print axioms concrete_fifth_self_separation

end
end AutonomousStrange.BaseProjective
