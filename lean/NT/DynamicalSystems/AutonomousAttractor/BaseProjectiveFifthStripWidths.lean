import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveFifthOrbitCertificate
import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveTerminalSeedEstimates

namespace AutonomousStrange.BaseProjective

open Set MeasureTheory SeparatedExcursions
open scoped BigOperators
noncomputable section

def fifthSeedBadBudget (r M m n q L H Q P : ℕ) : ℕ :=
  ∑ a, (r/(fifthLegHorizon L H Q P a+1)+1)*(fifthLegSize M m n q a+2)

/-- The initial family contributes at most 3r to the scaled
variable cost, and the other three contribute at most 2r each.
The four whole recovery tails fit in the remaining 3r. -/
theorem fifthStrip_joint_budget (r M m n q L H Q P : ℕ)
    (hL : 80*(M+2) ≤ L+1) (hH : 120*(m+2) ≤ H+1)
    (hQ : 120*(n+2) ≤ Q+1) (hP : 120*(q+2) ≤ P+1)
    (hr : 80*(M+m+n+q+8) ≤ r) : 10*(2*fifthSeedBadBudget r M m n q L H Q P) ≤ r := by
  have hterm (c D s : ℕ) (hs : c*(s+2) ≤ D+1) : c*(r/(D+1)*(s+2)) ≤ r := by
    rw [show c*(r/(D+1)*(s+2))=r/(D+1)*(c*(s+2)) by ring]
    exact (Nat.mul_le_mul_left _ hs).trans (Nat.div_mul_le_self _ _)
  have hA' := hterm 80 L M hL
  have hB' := hterm 120 H m hH
  have hC' := hterm 120 Q n hQ
  have hD' := hterm 120 P q hP
  have hA : 240*(r/(L+1)*(M+2)) ≤ 3*r := by
    simpa only [show (240:ℕ)=3*80 from rfl,mul_assoc] using Nat.mul_le_mul_left 3 hA'
  have hB : 240*(r/(H+1)*(m+2)) ≤ 2*r := by
    simpa only [show (240:ℕ)=2*120 from rfl,mul_assoc] using Nat.mul_le_mul_left 2 hB'
  have hC : 240*(r/(Q+1)*(n+2)) ≤ 2*r := by
    simpa only [show (240:ℕ)=2*120 from rfl,mul_assoc] using Nat.mul_le_mul_left 2 hC'
  have hD : 240*(r/(P+1)*(q+2)) ≤ 2*r := by
    simpa only [show (240:ℕ)=2*120 from rfl,mul_assoc] using Nat.mul_le_mul_left 2 hD'
  have htail : 240*(M+m+n+q+8) ≤ 3*r := by
    simpa only [show (240:ℕ)=3*80 from rfl,mul_assoc] using Nat.mul_le_mul_left 3 hr
  let B := (r/(L+1)+1)*(M+2)+(r/(H+1)+1)*(m+2)+(r/(Q+1)+1)*(n+2)+(r/(P+1)+1)*(q+2)
  have hBudget : fifthSeedBadBudget r M m n q L H Q P=B := by
    unfold fifthSeedBadBudget
    rw [Fin.sum_univ_four]
    rfl
  have hExact : 240*B=240*(r/(L+1)*(M+2))+240*(r/(H+1)*(m+2))+
       240*(r/(Q+1)*(n+2))+240*(r/(P+1)*(q+2))+240*(M+m+n+q+8) := by unfold B; ring
  have hBound : 240*B≤12*r := by
    rw [hExact]
    exact (add_le_add (add_le_add (add_le_add (add_le_add hA hB) hC) hD) htail).trans_eq (by ring)
  rw [hBudget]
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 12)
  rw [show 12*(10*(2*B))=240*B by ring]
  exact hBound

theorem fifthStrips_exponential_fiber_width (b α τ : ℝ) (hb : 24 ≤ b)
    {M m n q r L H Q P : ℕ} (hL : 80*(M+2) ≤ L+1) (hH : 120*(m+2) ≤ H+1)
    (hQ : 120*(n+2) ≤ Q+1) (hP : 120*(q+2) ≤ P+1) (hr : 80*(M+m+n+q+8) ≤ r) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    let J := fourthHigherCritical b p M m n q
    FifthOverlapOrbitControl b p M m n q r L H Q P →
    stripFiberWidthLE (criticalForwardStrip b p J r) ((b⁻¹)^(r/2)/2) ∧
    stripFiberWidthLE (criticalBackwardStrip b p J r) ((b⁻¹)^(r/2)/2) := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  let J := fourthHigherCritical b p M m n q
  intro hc
  apply criticalStrips_exponential_fiber_width b α τ hb J (by omega)
    (fifthStrip_joint_budget r M m n q L H Q P hL hH hQ hP hr)
  · intro z hz
    exact (hc.leg false z hz).badCount_le_uniform
  · intro z hz
    exact (hc.leg true z hz).badCount_le_uniform

/-- The concrete fifth return pays for the fifth strip widths,
with no additional assumption on either actual trajectory. -/
theorem concrete_fifthStrips_width (σ : ℝ) (hσ : 0 < σ)
    (M L K₁ K₂ K₃ K₄ : ℕ) (hM : 0 < M) (hL : 80*(M+2) ≤ L+1)
    (hK₁ : 64 ≤ K₁) (hK₂ : 64 ≤ K₂) (hK₃ : 64 ≤ K₃) (hK₄ : 0 < K₄) :
    ∃ B : ℝ, 24 ≤ B ∧ ∀ b ≥ B, ∀ α : ℝ, (α:UnitAddCircle)∈BaseDiophantine.good σ →
      ∃ (hb : 24 ≤ b) (m n q r : ℕ) (v : ℝ),
        let e := fifthMixedCellRadius b M m n L
        let V := Ioo (v-2*e) (v+2*e)
        M < m ∧ m < n ∧ n < q ∧ q < r ∧
        120*(m+2) ≤ 2*K₁*m+1 ∧ 120*(n+2) ≤ 2*K₂*n+1 ∧
        120*(q+2) ≤ 2*K₃*q+1 ∧
        IsOpen V ∧ 0 < volume V ∧ V⊆Ioo (1/8) (3/8) ∧
        ∀ τ∈V,
          let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
          let J := fourthHigherCritical b p M m n q
          FifthOverlapOrbitControl b p M m n q r L (2*K₁*m) (2*K₂*n) (2*K₃*q) ∧
          stripFiberWidthLE (criticalForwardStrip b p J r) ((b⁻¹)^(r/2)/2) ∧
          stripFiberWidthLE (criticalBackwardStrip b p J r) ((b⁻¹)^(r/2)/2) := by
  obtain ⟨B,hB,h⟩ := concrete_fifthOverlap_orbit_control σ hσ M L K₁ K₂ K₃ K₄ hM hL hK₁ hK₂ hK₃ hK₄
  refine ⟨B,hB,?_⟩
  intro b hb α hα
  obtain ⟨hb',m,n,q,r,v,hm,hn,hq,hr,hqu,hrlow,hH,hQ,hP,hVo,hVμ,hsub,hc⟩ := h b hb α hα
  have hmul : 128*q ≤ 2*K₃*q := Nat.mul_le_mul_right _ (by omega)
  have hqr : 128*(128*q) ≤ r := (Nat.mul_le_mul_left _ (hmul.trans hqu)).trans hrlow
  have hBudget : 80*(M+m+n+q+8) ≤ r := by omega
  exact ⟨hb',m,n,q,r,v,hm,hn,hq,hr,hH,hQ,hP,hVo,hVμ,hsub,fun τ hτ =>
    ⟨hc τ hτ,fifthStrips_exponential_fiber_width b α τ hb' hL hH hQ hP hBudget (hc τ hτ)⟩⟩

#print axioms fifthStrip_joint_budget
#print axioms fifthStrips_exponential_fiber_width
#print axioms concrete_fifthStrips_width

end
end AutonomousStrange.BaseProjective
