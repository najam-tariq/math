import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveUniformScaleTransition
import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveUniformReturnBudget

namespace AutonomousStrange.BaseProjective

open Set MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

def sixthStartConstant (L : ℕ) : ℝ :=
  min (min (fifthCellConstant L/32) (fifthCellConstant L*initialVelocityMargin/16384))
    (min (1/8) (min (1/(4*Real.pi)) (1/(2*Real.pi))))

theorem sixthStartConstant_pos {L : ℕ} (hL : 0 < L) : 0 < sixthStartConstant L := by
  have hc := fifthCellConstant_pos hL
  have hη := initialVelocityMargin_pos
  unfold sixthStartConstant
  exact lt_min (lt_min (by positivity) (by positivity))
    (lt_min (by norm_num) (lt_min (by positivity) (by positivity)))

/-- The fifth mixed cell includes all four previous margins and
still has a lower radius bound in terms of earlier return times. -/
theorem fifthMixedCellRadius_lower (b : ℝ) (hb : 24 ≤ b) (M m n : ℕ) {L : ℕ} (hL : 0 < L) :
    sixthStartConstant L/b^(m+n+8*M+1) ≤ fifthMixedCellRadius b M m n L := by
  have hb₀ : 0 < b := by linarith
  have hb₁ : 1 ≤ b := by linarith
  have hη := initialVelocityMargin_pos
  let F := fourthSelfHorizon b M
  let T := fifthSelfHorizon b M
  let d := fourthMixedCellRadius b M m L
  let c := fifthCellConstant L
  let C := sixthStartConstant L
  let E := b^(m+4*M+1)
  let P := b^(m+n+8*M+1)
  have hC := (sixthStartConstant_pos hL).le
  have hC₀ : C ≤ c/32 := (min_le_left _ _).trans (min_le_left _ _)
  have hC₁ : C ≤ c*initialVelocityMargin/16384 := (min_le_left _ _).trans (min_le_right _ _)
  have hC₂ : C ≤ 1/8 := (min_le_right _ _).trans (min_le_left _ _)
  have hC₃ : C ≤ 1/(4*Real.pi) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hC₄ : C ≤ 1/(2*Real.pi) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hT : 0 < (T:ℝ) := by
    have hN := (pow_pos (by decide : (0:ℕ)<4) M).trans_le (firstNextReturnHorizon_bounds b hb M).1
    have ht : 0 < T := by unfold T fifthSelfHorizon fourthSelfHorizon thirdSelfHorizon; positivity
    exact_mod_cast ht
  have hTle : (T:ℝ) ≤ b^(4*M) := by
    change ((F^2:ℕ):ℝ) ≤ _
    rw [Nat.cast_pow]
    calc
      _ ≤ (b^(2*M))^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (fourthSelfHorizon_le_power b hb M) 2
      _ = _ := by rw [←pow_mul]; congr 1; omega
  have hE : 0 < E := by dsimp [E]; positivity
  have hEP : E≤P := pow_le_pow_right₀ hb₁ (by omega)
  have hTP : E*(T:ℝ)≤P := calc
    _ ≤ E*b^(4*M) := mul_le_mul_of_nonneg_left hTle hE.le
    _ = b^(m+8*M+1) := by dsimp only [E]; rw [←pow_add]; congr 1; omega
    _ ≤ _ := pow_le_pow_right₀ hb₁ (by omega)
  have hd : c/E≤d := fourthMixedCellRadius_lower b hb M m hL
  have hd₀ : C/P ≤ d/32 := calc
    _ ≤ C/E := div_le_div_of_nonneg_left hC hE hEP
    _ ≤ (c/32)/E := div_le_div_of_nonneg_right hC₀ hE.le
    _ = (c/E)/32 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hd (by norm_num)
  have hd₁ : C/P ≤ (d*initialVelocityMargin/(8192*(T:ℝ)))/2 := by
    calc
      _ ≤ C/(E*(T:ℝ)) := div_le_div_of_nonneg_left hC (mul_pos hE hT) hTP
      _ ≤ (c*initialVelocityMargin/16384)/(E*(T:ℝ)) :=
        div_le_div_of_nonneg_right hC₁ (by positivity)
      _ = ((c/E)*initialVelocityMargin/(8192*(T:ℝ)))/2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hd hη.le) (by positivity)) (by norm_num)
  have hcb : C/P ≤ 1/(8*b) := by
    have h := pow_le_pow_right₀ hb₁ (show 1 ≤ m+n+8*M+1 by omega)
    rw [pow_one] at h
    exact (div_le_div_of_nonneg_left hC hb₀ h).trans
      ((div_le_div_of_nonneg_right hC₂ hb₀.le).trans_eq (by ring))
  have hcw₁ : C/P ≤ firstHigherWidth b M/16 := by
    have h := pow_le_pow_right₀ hb₁ (show 2*M ≤ m+n+8*M+1 by omega)
    calc
      _ ≤ C/b^(2*M) := div_le_div_of_nonneg_left hC (by positivity) h
      _ ≤ (1/(4*Real.pi))/b^(2*M) := div_le_div_of_nonneg_right hC₃ (by positivity)
      _ = ((4/Real.pi)*((b⁻¹)^2)^M)/16 := by rw [←pow_mul,inv_pow]; ring
      _ ≤ _ := by
        unfold firstHigherWidth
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (by positivity)) (by positivity)) (by norm_num)
  have hcw (s : ℕ) (hs : s/2 ≤ m+n+8*M+1) : C/P ≤ secondBaseDiameter b s/16 := by
    have h := pow_le_pow_right₀ hb₁ hs
    calc
      _ ≤ C/b^(s/2) := div_le_div_of_nonneg_left hC (by positivity) h
      _ ≤ (1/(2*Real.pi))/b^(s/2) := div_le_div_of_nonneg_right hC₄ (by positivity)
      _ = _ := by unfold secondBaseDiameter; rw [inv_pow]; ring
  change C/P ≤ min (min (d/16) (d*initialVelocityMargin/(8192*(T:ℝ)))/2) _
  rw [← min_div_div_right (by norm_num : (0:ℝ)≤2)]
  exact le_min (le_min (hd₀.trans_eq (by ring)) hd₁)
    (le_min hcb (le_min hcw₁ (le_min (hcw m (by omega)) (hcw n (by omega)))))

set_option maxRecDepth 4096 in
/-- The already verified fifth family supplies a concrete initial
state of the square schedule, including the radius and the budget
for all four earlier return windows. -/
theorem concrete_squareSchedule_start (σ : ℝ) (hσ : 0 < σ)
    (M L : ℕ) (hM : 0 < M) (hL : 512*(M+2) ≤ L+1) :
    ∃ B : ℝ, 256 ≤ B ∧ ∀ b ≥ B, ∀ α : ℝ, (α:UnitAddCircle)∈BaseDiophantine.good σ →
      ∃ (hb : 24 ≤ b) (m n q r : ℕ) (v : ℝ),
        let A := fourthSelfHorizon b M
        let d := fifthMixedCellRadius b M m n L
        let c := sixthStartConstant L
        let U := Ioo (v-2*d) (v+2*d)
        let a := scaleAnisotropy b (by linarith)
        M < m ∧ m < n ∧ n < q ∧ q < r ∧
        40*(M+2) ≤ m ∧ 40*(M+m+4) ≤ n ∧ 80*(M+m+n+6) ≤ q ∧
        1024*q ≤ fourthSelfHorizon b M ∧ m ≤ firstNextReturnHorizon b M ∧
        65536 ≤ A ∧ 8*M ≤ A ∧ (A:ℝ) ≤ b^(2*M) ∧
        128*A ≤ r ∧ squareHorizon A 1/(4*scaleGapMultiplier 0) ≤ r ∧
        2*scaleGapMultiplier 0*r ≤ squareHorizon A 1 ∧
        M+m+n+q+4 ≤ A ∧
        (((M+2:ℕ):ℝ)/((L+1:ℕ):ℝ) + ((m+2:ℕ):ℝ)/((1024*m+1:ℕ):ℝ) +
          ((n+2:ℕ):ℝ)/((1024*n+1:ℕ):ℝ) + ((q+2:ℕ):ℝ)/((1024*q+1:ℕ):ℝ)) ≤ 1/40 ∧
        0 < c ∧ c*(b⁻¹)^(2*A)≤d ∧ 0 < volume U ∧ U⊆Ioo (1/8) (3/8) ∧
        ∃ D : MovingArcs U (secondBaseDiameter b r) (initialVelocityMargin/2) 2,
          ∀ τ∈U,
            let p : Parameter := (α,a,τ)
            D.region τ=fifthHigherCritical b p M m n q r ∧
            FifthOverlapOrbitControl b p M m n q r L (2*512*m) (2*512*n) (2*512*q) ∧
            thirdRegionSelfSeparation b p M m n (fourthSelfHorizon b M) ∧
            (∀ k : ℕ, 0 < k → k ≤ squareHorizon A 1 →
              ∀ x∈fourthHigherCritical b p M m n q, ∀ y∈fourthHigherCritical b p M m n q,
                10*secondBaseDiameter b q < dist y (x+(k:ℤ) • (α:UnitAddCircle))) := by
  obtain ⟨B,hB,h⟩ := concrete_fifthMovingArcs_on_cell σ hσ M L 512 512 512 512
    hM (by omega) (by decide) (by decide) (by decide) (by decide)
  refine ⟨max B 256,le_max_right _ _,?_⟩
  intro b hb α hα
  have h256 : 256 ≤ b := (le_max_right _ _).trans hb
  have hb₀ : 0 < b := by linarith
  have hb₁ : 1 ≤ b := by linarith
  obtain ⟨hb',m,n,q,r,v,hm,htime,hmN,hn,hnlow,hnup,hq,hqlow,hqup,hr,hd,hμ,hsub,D,hD⟩ :=
    h b ((le_max_left _ _).trans hb) α hα
  let N := firstNextReturnHorizon b M
  let A := fourthSelfHorizon b M
  let d := fifthMixedCellRadius b M m n L
  let c := sixthStartConstant L
  have hsqrt : (16:ℝ) ≤ Real.sqrt b := (Real.le_sqrt (by norm_num) hb₀.le).mpr
    (by simpa only [show (16:ℝ)^2=256 by norm_num] using h256)
  have hFloor : 16 ≤ ⌊Real.sqrt b⌋₊ := Nat.le_floor (by exact_mod_cast hsqrt)
  have hN : 16 ≤ N := hFloor.trans (by
    unfold N firstNextReturnHorizon
    simpa only [pow_one] using (pow_le_pow_right₀ (by omega : 1 ≤ ⌊Real.sqrt b⌋₊) hM :
      (⌊Real.sqrt b⌋₊:ℕ)^1 ≤ (⌊Real.sqrt b⌋₊:ℕ)^M))
  have hTime₃ : 40*(M+m+4) ≤ n := by
    have hM₁ : M+1 ≤ (4:ℕ)^M := Nat.lt_pow_self (by decide : 1 < (4:ℕ))
    have hM₄ : M+4 ≤ (4:ℕ)^(M+1) := by
      rw [pow_succ]
      have hm := Nat.mul_le_mul_right 4 hM₁
      omega
    have hpow : (4:ℕ)^(M+1) ≤ 16^M := by
      rw [show (16:ℕ)=4^2 by decide,←pow_mul]
      exact pow_le_pow_right₀ (by decide) (by omega)
    have hN₄ : (16:ℕ)^M ≤ N := by
      unfold N firstNextReturnHorizon
      exact Nat.pow_le_pow_left hFloor _
    have hM_N := hM₄.trans (hpow.trans hN₄)
    omega
  have hTime₄ : 80*(M+m+n+6) ≤ q := by
    have hq' : 128*(1024*n) ≤ q := (Nat.mul_le_mul_left _ hnup).trans hqlow
    omega
  have hA4 : A=N^4 := by unfold A fourthSelfHorizon thirdSelfHorizon N; rw [←pow_mul]
  have hA : 65536 ≤ A := by
    rw [hA4,show (65536:ℕ)=16^4 by decide]
    exact Nat.pow_le_pow_left hN _
  have hMN : M+1 ≤ N :=
    (Nat.lt_pow_self (show 1 < (4:ℕ) by decide)).trans_le (firstNextReturnHorizon_bounds b hb' M).1
  have hAN : 8*N ≤ A := by
    rw [hA4,show N^4=N^3*N by ring]
    exact Nat.mul_le_mul_right _ ((by decide : (8:ℕ)≤16^3).trans (Nat.pow_le_pow_left hN _))
  have hOld : M+m+n+q+4 ≤ A := by
    change 1024*q≤A at hqup
    omega
  have hLower : c*(b⁻¹)^(2*A)≤d := by
    have hc := sixthStartConstant_pos (show 0 < L by omega)
    have hp : m+n+8*M+1 ≤ 2*A := by
      change 1024*q≤A at hqup
      omega
    calc
      _ ≤ c*(b⁻¹)^(m+n+8*M+1) := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hb₁) hp) hc.le
      _ = c/b^(m+n+8*M+1) := by rw [inv_pow,div_eq_mul_inv]
      _ ≤ _ := fifthMixedCellRadius_lower b hb' M m n (by omega)
  have hOldRatio : (((M+2:ℕ):ℝ)/((L+1:ℕ):ℝ) + ((m+2:ℕ):ℝ)/((1024*m+1:ℕ):ℝ) +
          ((n+2:ℕ):ℝ)/((1024*n+1:ℕ):ℝ) + ((q+2:ℕ):ℝ)/((1024*q+1:ℕ):ℝ)) ≤ 1/40 := by
    have hFirst : ((M+2:ℕ):ℝ)/((L+1:ℕ):ℝ) ≤ 1/512 := by
      apply (div_le_div_iff₀ (by exact_mod_cast (Nat.succ_pos L)) (by norm_num : (0:ℝ)<512)).mpr
      rw [one_mul,mul_comm]
      exact_mod_cast hL
    have hm' := scaleGap_ratio_bound 0 m (1024*m) (by omega) (by unfold scaleGapMultiplier; omega)
    have hn' := scaleGap_ratio_bound 0 n (1024*n) (by omega) (by unfold scaleGapMultiplier; omega)
    have hq' := scaleGap_ratio_bound 0 q (1024*q) (by omega) (by unfold scaleGapMultiplier; omega)
    norm_num at hm' hn' hq'
    push_cast at hFirst ⊢
    linarith only [hFirst,hm',hn',hq']
  refine ⟨hb',m,n,q,r,v,hm,hn,hq,hr.1,htime,hTime₃,hTime₄,hqup,hmN,hA,by omega,fourthSelfHorizon_le_power b hb' M,
    hr.2.1,?_,?_,hOld,hOldRatio,sixthStartConstant_pos (by omega),hLower,hμ,hsub,D,?_⟩
  · exact hr.2.2.1
  · exact hr.2.2.2
  · intro τ hτ
    obtain ⟨hReg,hc,hs,ht,_⟩ := hD τ hτ
    refine ⟨hReg,hc,hs,?_⟩
    intro k hk hkA x hx y hy
    have hA1 : squareHorizon A 1 = fifthSelfHorizon b M := rfl
    exact ht k hk (hA1 ▸ hkA) x hx y hy

#print axioms fifthMixedCellRadius_lower
#print axioms concrete_squareSchedule_start

end
end AutonomousStrange.BaseProjective
