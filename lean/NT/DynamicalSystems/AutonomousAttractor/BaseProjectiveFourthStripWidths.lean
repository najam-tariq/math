import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveFourthOrbitCertificate

namespace AutonomousStrange.BaseProjective

open Set MeasureTheory SeparatedExcursions
open scoped BigOperators
noncomputable section

/-- One upper bound for either seed with all three mark families. -/
def fourthSeedBadBudget (q M m n L H Q : ℕ) : ℕ :=
  ∑ a, (q/(fourthLegHorizon L H Q a+1)+1)*(fourthLegSize M m n a+2)

/-- Both trajectories together use at most one tenth of the steps
when the three whole recovery tails fit the remaining budget. -/
theorem fourthStrip_joint_budget (q M m n L H Q : ℕ)
    (hL : 80*(M+2) ≤ L+1) (hH : 80*(m+2) ≤ H+1) (hQ : 80*(n+2) ≤ Q+1)
    (hq : 80*(M+m+n+6) ≤ q) : 10*(2*fourthSeedBadBudget q M m n L H Q) ≤ q := by
  have hterm (D s : ℕ) (hs : 80*(s+2) ≤ D+1) : 80*(q/(D+1)*(s+2)) ≤ q := by
    rw [show 80*(q/(D+1)*(s+2))=q/(D+1)*(80*(s+2)) by ring]
    exact (Nat.mul_le_mul_left _ hs).trans (Nat.div_mul_le_self _ _)
  have hA := hterm L M hL
  have hB := hterm H m hH
  have hC := hterm Q n hQ
  let B := (q/(L+1)+1)*(M+2)+(q/(H+1)+1)*(m+2)+(q/(Q+1)+1)*(n+2)
  have hBudget : fourthSeedBadBudget q M m n L H Q=B := by
    unfold fourthSeedBadBudget
    rw [Fin.sum_univ_three]
    rfl
  have hExact : 80*B=80*(q/(L+1)*(M+2))+80*(q/(H+1)*(m+2))+
       80*(q/(Q+1)*(n+2))+80*(M+m+n+6) := by unfold B; ring
  have hBound : 80*B≤4*q := by
    rw [hExact]
    exact (add_le_add (add_le_add (add_le_add hA hB) hC) hq).trans_eq (by ring)
  rw [hBudget]
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
  rw [show 4*(10*(2*B))=80*B by ring]
  exact hBound

theorem fourthSeed_badBound (b : ℝ) (p : Parameter) {M m n q L H Q : ℕ}
    (hc : FourthOverlapOrbitControl b p M m n q L H Q) (inverse : Bool) {z : Torus}
    (hz : z∈(if inverse then criticalBackwardSeed b p (thirdHigherCritical b p M m n) q
      else criticalForwardSeed b p (thirdHigherCritical b p M m n) q)) :
    excursionBadCount (thirdLegEnd q inverse) (itineraryGood b p z inverse) ≤
      fourthSeedBadBudget q M m n L H Q := by
  have ht : thirdLegEnd q inverse≤q := by cases inverse <;> simp [thirdLegEnd]
  refine (hc.leg inverse z hz).2.2.2.1.trans ?_
  apply Finset.sum_le_sum
  intro a _
  apply Nat.mul_le_mul
  · exact Nat.add_le_add_right (Nat.div_le_div_right ht) 1
  · unfold excursionRecovery
    cases inverse <;> simp [itineraryOffset]

theorem fourthStrips_exponential_fiber_width (b α τ : ℝ) (hb : 24 ≤ b)
    {M m n q L H Q : ℕ} (hL : 80*(M+2) ≤ L+1) (hH : 80*(m+2) ≤ H+1)
    (hQ : 80*(n+2) ≤ Q+1) (hq : 80*(M+m+n+6) ≤ q) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    let J := thirdHigherCritical b p M m n
    FourthOverlapOrbitControl b p M m n q L H Q →
    stripFiberWidthLE (criticalForwardStrip b p J q) ((b⁻¹)^(q/2)/2) ∧
    stripFiberWidthLE (criticalBackwardStrip b p J q) ((b⁻¹)^(q/2)/2) := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  let J := thirdHigherCritical b p M m n
  intro hc
  apply criticalStrips_exponential_fiber_width b α τ hb J (by omega)
    (fourthStrip_joint_budget q M m n L H Q hL hH hQ hq)
  · intro z hz
    exact fourthSeed_badBound b p hc false hz
  · intro z hz
    exact fourthSeed_badBound b p hc true hz

/-- The concrete fourth time also pays for the fourth strip width
budget; no width assumption is placed on either seed trajectory. -/
theorem concrete_fourthStrips_width_with_separation (σ : ℝ) (hσ : 0 < σ)
    (M L K₁ K₂ K₃ : ℕ) (hM : 0 < M) (hL : 80*(M+2) ≤ L+1)
    (hK₁ : 64 ≤ K₁) (hK₂ : 64 ≤ K₂) (hK₃ : 0 < K₃) :
    ∃ B : ℝ, 24 ≤ B ∧ ∀ b ≥ B, ∀ α : ℝ, (α:UnitAddCircle)∈BaseDiophantine.good σ →
      ∃ (hb : 24 ≤ b) (m n q : ℕ) (s : ℝ),
        let e := fourthMixedCellRadius b M m L
        let V := Ioo (s-2*e) (s+2*e)
        M < m ∧ 40*(M+2) ≤ m ∧ m ≤ firstNextReturnHorizon b M ∧ m < n ∧
        80*firstNextReturnHorizon b M ≤ n ∧ n < q ∧
        2*K₂*n ≤ thirdSelfHorizon b M ∧ 128*thirdSelfHorizon b M ≤ q ∧
        2*K₃*q ≤ fourthSelfHorizon b M ∧ 0 < e ∧
        120*(m+2) ≤ 2*K₁*m+1 ∧ 120*(n+2) ≤ 2*K₂*n+1 ∧
        IsOpen V ∧ 0 < volume V ∧ V⊆Ioo (1/8) (3/8) ∧
        ∀ τ∈V,
          let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
          let J := thirdHigherCritical b p M m n
          FourthOverlapOrbitControl b p M m n q L (2*K₁*m) (2*K₂*n) ∧
          thirdRegionSelfSeparation b p M m n (fourthSelfHorizon b M) ∧
          stripFiberWidthLE (criticalForwardStrip b p J q) ((b⁻¹)^(q/2)/2) ∧
          stripFiberWidthLE (criticalBackwardStrip b p J q) ((b⁻¹)^(q/2)/2) := by
  obtain ⟨B,hB,h⟩ := concrete_fourthOverlap_orbit_control_with_separation σ hσ M L K₁ K₂ K₃ hM hL hK₁ hK₂ hK₃
  refine ⟨B,hB,?_⟩
  intro b hb α hα
  obtain ⟨hb',m,n,q,s,hm,htime,hmN,hn,hnlow,hnup,hq,hqlow,hqup,hH,hQ,he,hVo,hVμ,hVsub,hc⟩ := h b hb α hα
  have hmult : 128*n ≤ 2*K₂*n := Nat.mul_le_mul_right _ (by omega)
  have hnq : 128*(128*n) ≤ q := (Nat.mul_le_mul_left _ (hmult.trans hnup)).trans hqlow
  have hBudget : 80*(M+m+n+6) ≤ q := by omega
  have hH' : 80*(m+2) ≤ 2*K₁*m+1 := by omega
  have hQ' : 80*(n+2) ≤ 2*K₂*n+1 := by omega
  exact ⟨hb',m,n,q,s,hm,htime,hmN,hn,hnlow,hq,hnup,hqlow,hqup,he,hH,hQ,hVo,hVμ,hVsub,
    fun τ hτ => ⟨(hc τ hτ).1,(hc τ hτ).2,fourthStrips_exponential_fiber_width b α τ hb' hL hH' hQ' hBudget (hc τ hτ).1⟩⟩

theorem concrete_fourthStrips_width (σ : ℝ) (hσ : 0 < σ)
    (M L K₁ K₂ K₃ : ℕ) (hM : 0 < M) (hL : 80*(M+2) ≤ L+1)
    (hK₁ : 64 ≤ K₁) (hK₂ : 64 ≤ K₂) (hK₃ : 0 < K₃) :
    ∃ B : ℝ, 24 ≤ B ∧ ∀ b ≥ B, ∀ α : ℝ, (α:UnitAddCircle)∈BaseDiophantine.good σ →
      ∃ (hb : 24 ≤ b) (m n q : ℕ) (s : ℝ),
        let e := fourthMixedCellRadius b M m L
        let V := Ioo (s-2*e) (s+2*e)
        M < m ∧ m < n ∧ n < q ∧
        120*(m+2) ≤ 2*K₁*m+1 ∧ 120*(n+2) ≤ 2*K₂*n+1 ∧
        IsOpen V ∧ 0 < volume V ∧ V⊆Ioo (1/8) (3/8) ∧
        ∀ τ∈V,
          let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
          let J := thirdHigherCritical b p M m n
          FourthOverlapOrbitControl b p M m n q L (2*K₁*m) (2*K₂*n) ∧
          stripFiberWidthLE (criticalForwardStrip b p J q) ((b⁻¹)^(q/2)/2) ∧
          stripFiberWidthLE (criticalBackwardStrip b p J q) ((b⁻¹)^(q/2)/2) := by
  obtain ⟨B,hB,h⟩ := concrete_fourthStrips_width_with_separation σ hσ M L K₁ K₂ K₃
    hM hL hK₁ hK₂ hK₃
  refine ⟨B,hB,?_⟩
  intro b hb α hα
  obtain ⟨hb',m,n,q,s,hm,_,_,hn,_,hq,_,_,_,_,hH,hQ,hVo,hVμ,hVsub,hc⟩ := h b hb α hα
  exact ⟨hb',m,n,q,s,hm,hn,hq,hH,hQ,hVo,hVμ,hVsub,fun τ hτ => ⟨(hc τ hτ).1,(hc τ hτ).2.2⟩⟩

#print axioms fourthStrip_joint_budget
#print axioms fourthSeed_badBound
#print axioms fourthStrips_exponential_fiber_width
#print axioms concrete_fourthStrips_width
#print axioms concrete_fourthStrips_width_with_separation

end
end AutonomousStrange.BaseProjective
