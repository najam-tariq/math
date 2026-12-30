import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveSecondStripSeedOrbits
import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveCriticalStripWidths

namespace AutonomousStrange.BaseProjective

open Set Function SeparatedExcursions
noncomputable section

/-- If the recurrence spacing and the leg itself are at least forty
times the maximum recovery time, a tenth of all steps covers the
union of the two excursion sets. -/
theorem secondStrip_joint_budget (m L Q : ℕ) (hL : 40*Q ≤ L+1) (hm : 40*Q ≤ m) :
    10*(2*((m/(L+1)+1)*Q)) ≤ m := by
  have h := (Nat.mul_le_mul_left (m/(L+1)) hL).trans (Nat.div_mul_le_self m (L+1))
  have h' : 40*((m/(L+1))*Q) ≤ m := by
    calc
      _ = (m/(L+1))*(40*Q) := by ring
      _ ≤ _ := h
  have h₂ : 10*(2*((m/(L+1)+1)*Q)) =
      20*((m/(L+1))*Q)+20*Q := by ring
  rw [h₂]
  omega

/-- The second-seed excursion bounds meet the reusable strip budget. -/
theorem secondStrips_exponential_fiber_width (b α τ : ℝ) (hb : 24 ≤ b)
    {M m L : ℕ} (hL : 40*(M+2) ≤ L+1) (hm : 40*(M+2) ≤ m) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    SecondOverlapOrbitControl b p M m L →
    stripFiberWidthLE (criticalForwardStrip b p (firstHigherCritical b p M) m) ((b⁻¹)^(m/2)/2) ∧
    stripFiberWidthLE (criticalBackwardStrip b p (firstHigherCritical b p M) m) ((b⁻¹)^(m/2)/2) := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  intro hc
  apply criticalStrips_exponential_fiber_width b α τ hb (firstHigherCritical b p M)
    (by omega) (secondStrip_joint_budget m L (M+2) hL hm)
  · intro z hz
    exact (hc.forward z hz).2.trans
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1))
  · intro z hz
    exact (hc.backward z hz).2.trans (Nat.mul_le_mul_left _ (by omega))

/-- The concrete surviving parameter set can meet the needed leg
length as well, since the selected second return time grows with b. -/
theorem concrete_secondStrips_width (σ : ℝ) (hσ : 0 < σ)
    (M L K : ℕ) (hM : 0 < M) (hL : 40*(M+2) ≤ L+1) (hK : 0 < K) :
    ∃ B : ℝ, 24 ≤ B ∧ ∀ b ≥ B, ∀ α : ℝ, (α:UnitAddCircle)∈BaseDiophantine.good σ →
      ∃ (hb : 24 ≤ b) (m : ℕ) (V : Set ℝ), M < m ∧ 40*(M+2) ≤ m ∧ IsOpen V ∧
        0 < MeasureTheory.volume V ∧ V⊆Ioo (1/8) (3/8) ∧
        ∀ τ∈V,
          let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
          SecondOverlapOrbitControl b p M m L ∧
          stripFiberWidthLE (criticalForwardStrip b p (firstHigherCritical b p M) m) ((b⁻¹)^(m/2)/2) ∧
          stripFiberWidthLE (criticalBackwardStrip b p (firstHigherCritical b p M) m) ((b⁻¹)^(m/2)/2) := by
  have hL' : 10*M+4 ≤ L := by omega
  obtain ⟨A,hA,h⟩ := concrete_secondOverlap_orbit_control σ hσ M L K hM hL' hK
  let Q : ℕ := 40*(M+2)*(4*K)
  let B := max A ((Q:ℝ)^2)
  refine ⟨B,hA.trans (le_max_left _ _),?_⟩
  intro b hb α hα
  have hbA : A ≤ b := (le_max_left _ _).trans hb
  have hb₀ : 0 ≤ b := by linarith only [hA.trans hbA]
  have hQ : (Q:ℝ)^2 ≤ b := (le_max_right _ _).trans hb
  have hQ' : Q ≤ ⌊Real.sqrt b⌋₊ := Nat.le_floor ((Real.le_sqrt (by positivity) hb₀).mpr hQ)
  have hFloor : 1 ≤ ⌊Real.sqrt b⌋₊ := by
    have hQ₀ : 0 < Q := by unfold Q; positivity
    exact hQ₀.trans_le hQ'
  have hQN : Q ≤ firstNextReturnHorizon b M := hQ'.trans (by
    unfold firstNextReturnHorizon
    simpa only [pow_one] using (pow_le_pow_right₀ hFloor hM :
      (⌊Real.sqrt b⌋₊:ℕ)^1 ≤ (⌊Real.sqrt b⌋₊:ℕ)^M))
  have hNeed : 40*(M+2) ≤ firstNextReturnHorizon b M/(4*K) :=
    (Nat.le_div_iff_mul_le (by positivity : 0<4*K)).mpr hQN
  obtain ⟨hb',m,V,hm,hm',hO,hV,hsub,hctrl⟩ := h b hbA α hα
  refine ⟨hb',m,V,hm,hNeed.trans hm',hO,hV,hsub,?_⟩
  intro τ hτ
  exact ⟨hctrl τ hτ,secondStrips_exponential_fiber_width b α τ hb' hL
    (hNeed.trans hm') (hctrl τ hτ)⟩

#print axioms secondStrip_joint_budget
#print axioms secondStrips_exponential_fiber_width
#print axioms concrete_secondStrips_width

end
end AutonomousStrange.BaseProjective
